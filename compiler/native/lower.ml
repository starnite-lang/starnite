(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* From the tree of the C that cgen writes to the backend's intermediate form (section 11.7).

   Every local gets a stack slot here, and reads and writes go through it; Ssa then turns the
   slots whose address is never taken into registers. A struct is read and written a scalar leaf
   at a time wherever it is small enough, so that the same pass can take structs apart too.
   Calls follow the System V rules for x86-64, since the runtime is still compiled by a C
   compiler: Abi has the rules, this file applies them. *)

open Cast
module I = Ir

exception Error of string * int
exception Not_const

let err line fmt = Printf.ksprintf (fun m -> raise (Error (m, line))) fmt

type layout = { size : int; align : int; members : (string option * ty * int) list }

(* a piece of static data *)
type datum = {
  d_name : string;
  d_bytes : Bytes.t;                        (* its bytes; empty when all zero *)
  d_size : int;
  d_align : int;
  d_relocs : (int * string * int) list;     (* offset, symbol, addend: a 64-bit address *)
  d_ro : bool;                              (* never written: a string literal *)
  d_const : bool;                           (* declared const: what it holds is known for good *)
}

type genv = {
  structs : (string, sdef) Hashtbl.t;
  layouts : (string, layout) Hashtbl.t;
  enums : (string, int64) Hashtbl.t;
  fdecls : (string, Cast.func) Hashtbl.t;
  fattrs : (string, attr list) Hashtbl.t;
  vdecls : (string, decl) Hashtbl.t;
  funcs : (string, I.func) Hashtbl.t;
  mutable forder : I.func list;
  mutable data : datum list;
  strs : (string, string) Hashtbl.t;
  emitted : (string, unit) Hashtbl.t;
  mutable fwork : string list;
  fseen : (string, unit) Hashtbl.t;
  mutable nstr : int;
}

let align_up n a = (n + a - 1) / a * a

(* ---- sizes, layouts, constants ---- *)

let rec sizeof g = function
  | TVoid | TFunc _ -> 1
  | TInt (n, _) -> n
  | TFloat -> 4
  | TVec -> 16
  | TDouble | TPtr _ -> 8
  | TArray (t, Some e) -> Int64.to_int (const_int g e) * sizeof g t
  | TArray (_, None) -> 0
  | TStruct k | TUnion k -> (layout g k).size

and alignof g = function
  | TVoid | TFunc _ -> 1
  | TInt (n, _) -> n
  | TFloat -> 4
  | TVec -> 16
  | TDouble | TPtr _ -> 8
  | TArray (t, _) -> alignof g t
  | TStruct k | TUnion k -> (layout g k).align

and layout g k =
  match Hashtbl.find_opt g.layouts k with
  | Some l -> l
  | None ->
      let d = match Hashtbl.find_opt g.structs k with Some d -> d | None -> err 0 "unknown struct %s" k in
      let fields = match d.fields with Some f -> f | None -> err 0 "struct %s is used before it is defined" k in
      let off = ref 0 and align = ref 1 and size = ref 0 in
      let members =
        List.map (fun (fl : field) ->
            let a = max (alignof g fl.fty) (match fl.falign with Some a -> a | None -> 1) in
            align := max !align a;
            let at = if d.is_union then 0 else align_up !off a in
            let sz = sizeof g fl.fty in
            if d.is_union then size := max !size sz else (off := at + sz; size := !off);
            (fl.fname, fl.fty, at)) fields in
      let l = { size = align_up !size !align; align = !align; members } in
      Hashtbl.replace g.layouts k l;
      l

and find_field g k name : (ty * int) option =
  let l = layout g k in
  let rec go = function
    | [] -> None
    | (Some n, t, off) :: _ when n = name -> Some (t, off)
    | (None, (TStruct k2 | TUnion k2), off) :: rest -> (
        match find_field g k2 name with Some (t, o) -> Some (t, off + o) | None -> go rest)
    | _ :: rest -> go rest in
  go l.members

and const_int g (e : expr) : int64 =
  match e.e with
  | EInt (v, _, _) -> v
  | ESizeofT t -> Int64.of_int (sizeof g t)
  | EAlignofT t -> Int64.of_int (alignof g t)
  | EOffsetof (t, m) -> Int64.of_int (offset_of g t m e.line)
  | ECast (TInt (n, s), x) ->
      let v = const_int g x in
      let ty = match n with 1 -> I.I8 | 2 -> I.I16 | 4 -> I.I32 | _ -> I.I64 in
      if s then Fold.norm ty v else Fold.zext ty v
  | ECast (TPtr _, x) -> const_int g x
  | EUn (Neg, x) -> Int64.neg (const_int g x)
  | EUn (BNot, x) -> Int64.lognot (const_int g x)
  | EUn (LNot, x) -> if const_int g x = 0L then 1L else 0L
  | EUn (Plus, x) -> const_int g x
  | EBin (op, a, b) -> (
      let x = const_int g a and y = const_int g b in
      let bool c = if c then 1L else 0L in
      match op with
      | Add -> Int64.add x y | Sub -> Int64.sub x y | Mul -> Int64.mul x y
      | Div -> if y = 0L then raise Not_const else Int64.div x y
      | Mod -> if y = 0L then raise Not_const else Int64.rem x y
      | Shl -> Int64.shift_left x (Int64.to_int y) | Shr -> Int64.shift_right x (Int64.to_int y)
      | Lt -> bool (x < y) | Gt -> bool (x > y) | Le -> bool (x <= y) | Ge -> bool (x >= y)
      | Eq -> bool (x = y) | Ne -> bool (x <> y)
      | BAnd -> Int64.logand x y | BOr -> Int64.logor x y | BXor -> Int64.logxor x y
      | LAnd -> bool (x <> 0L && y <> 0L) | LOr -> bool (x <> 0L || y <> 0L))
  | ECond (c, a, b) -> if const_int g c <> 0L then const_int g a else const_int g b
  | EId n -> (match Hashtbl.find_opt g.enums n with Some v -> v | None -> raise Not_const)
  | _ -> raise Not_const

and offset_of g t m line =
  List.fold_left (fun (t, off) name ->
      match t with
      | TStruct k | TUnion k -> (
          match find_field g k name with Some (ft, o) -> (ft, off + o) | None -> err line "no member %s" name)
      | _ -> err line "offsetof of a type that is not a struct") (t, 0) (String.split_on_char '.' m)
  |> snd

let is_agg = function TStruct _ | TUnion _ -> true | _ -> false
let is_float = function TFloat | TDouble -> true | _ -> false
let is_intlike = function TInt _ | TPtr _ -> true | _ -> false
let decay = function TArray (t, _) -> TPtr t | TFunc _ as f -> TPtr f | t -> t

let reg_ty line = function
  | TInt (8, _) | TPtr _ | TArray _ | TFunc _ -> I.I64
  | TInt _ -> I.I32
  | TFloat -> I.F32
  | TDouble -> I.F64
  | TVec -> I.V128
  | _ -> err line "a struct or void where a value is needed"

let mem_ty line = function
  | TInt (1, _) -> I.I8
  | TInt (2, _) -> I.I16
  | TInt (4, _) -> I.I32
  | TInt _ | TPtr _ -> I.I64
  | TFloat -> I.F32
  | TDouble -> I.F64
  | TVec -> I.V128
  | _ -> err line "a struct or void where a scalar is stored"

(* the widest integers that cover n bytes from off *)
let chunks off n =
  let rec go off n acc =
    if n >= 8 then go (off + 8) (n - 8) ((off, I.I64) :: acc)
    else if n >= 4 then go (off + 4) (n - 4) ((off, I.I32) :: acc)
    else if n >= 2 then go (off + 2) (n - 2) ((off, I.I16) :: acc)
    else if n = 1 then (off, I.I8) :: acc
    else acc in
  List.rev (go off n [])

(* The scalars a value of the type is made of, with their offsets: what a copy of it copies. A
   union of one member is that member; any other union is copied as the integers that cover it. *)
let rec leaves g t base acc =
  match t with
  | TInt _ | TPtr _ | TFloat | TDouble | TVec -> (base, mem_ty 0 t) :: acc
  | TArray (et, Some e) ->
      let n = Int64.to_int (const_int g e) and sz = sizeof g et in
      let acc = ref acc in
      for i = 0 to n - 1 do acc := leaves g et (base + i * sz) !acc done;
      !acc
  | TStruct k -> List.fold_left (fun acc (_, ft, off) -> leaves g ft (base + off) acc) acc (layout g k).members
  | TUnion k -> (
      let l = layout g k in
      match l.members with
      | [ (_, ft, off) ] -> leaves g ft (base + off) acc
      | _ -> List.rev_append (chunks base l.size) acc)
  | TArray (_, None) | TVoid | TFunc _ -> acc

let max_leaf_bytes = 128

(* None for a value too large to be copied a scalar at a time *)
let leaves_opt g t : (int * I.ty) list option =
  if sizeof g t > max_leaf_bytes then None else Some (List.rev (leaves g t 0 []))

(* ---- how values travel in calls (System V, x86-64) ---- *)

type cls = CInt | CSse
type pass = PScalar | PRegs of (cls * int) list | PMem     (* PRegs: the class and the bytes of each eightbyte *)

let classify g t : pass =
  match t with
  | TStruct _ | TUnion _ ->
      let size = sizeof g t in
      if size > 16 || size = 0 then PMem
      else begin
        let c = [| None; None |] in
        let rec walk t base =
          match t with
          | TInt _ | TPtr _ -> c.(base / 8) <- Some CInt
          | TFloat | TDouble -> if c.(base / 8) = None then c.(base / 8) <- Some CSse
          | TArray (et, Some e) ->
              let n = Int64.to_int (const_int g e) and sz = sizeof g et in
              for i = 0 to n - 1 do walk et (base + i * sz) done
          | TStruct k | TUnion k -> List.iter (fun (_, ft, off) -> walk ft (base + off)) (layout g k).members
          | _ -> () in
        walk t 0;
        let piece i = ((match c.(i) with Some x -> x | None -> CInt), min 8 (size - 8 * i)) in
        PRegs (if size > 8 then [ piece 0; piece 1 ] else [ piece 0 ])
      end
  | _ -> PScalar

let piece_ty = function CInt, _ -> I.I64 | CSse, 4 -> I.F32 | CSse, _ -> I.F64

(* ---- the function being lowered ---- *)

type local = { laddr : I.operand; lty : ty }

type ctx = {
  g : genv;
  f : I.func;
  mutable cur : I.block;
  mutable fin : bool;                         (* the current block has its terminator *)
  mutable locals : (string * local) list;
  labels : (string, I.block) Hashtbl.t;
  mutable breaks : int list;
  mutable continues : int list;
  mutable cases : ((int64 * int) list ref * int option ref) list;
  ret_ty : ty;
  mutable sret : I.operand option;
}

type res = RVal of I.operand | RMem of I.operand * int

let add_instr ctx (i : I.instr) = ctx.cur.body <- i :: ctx.cur.body

let emit ctx ty (op : I.op) : I.operand =
  match Fold.op ty op with
  | Some c -> c
  | None -> (
      match op with
      | I.Bin ((I.Add | I.Sub | I.Or | I.Xor | I.Shl | I.LShr | I.AShr), x, I.C 0L) -> x
      | I.Bin (I.Add, I.C 0L, x) -> x
      | I.Bin (I.Mul, x, I.C 1L) | I.Bin (I.Mul, I.C 1L, x) -> x
      | I.Bin (I.Add, I.A (s, o), I.C k) -> I.A (s, o + Int64.to_int k)
      | I.Bin (I.Add, I.G (s, o), I.C k) -> I.G (s, o + Int64.to_int k)
      | _ ->
          let d = I.fresh ctx.f ty in
          add_instr ctx { I.op; dst = d; dst2 = -1; ty };
          I.V d)

let emit_void ctx (op : I.op) = add_instr ctx { I.op; dst = -1; dst2 = -1; ty = I.I64 }

let start ctx b = ctx.cur <- b; ctx.fin <- false
let terminate ctx t = if not ctx.fin then begin ctx.cur.term <- t; ctx.fin <- true end
let jump ctx (b : I.block) = terminate ctx (I.Jmp b.bid)
let fresh_block ctx = I.new_block ctx.f
(* after a jump away: what follows is reached only through a label *)
let dead_end ctx = start ctx (fresh_block ctx)

let norm_addr (a, off) = match a with I.A (s, o) -> (I.A (s, 0), o + off) | I.G (s, o) -> (I.G (s, 0), o + off) | _ -> (a, off)

let add_off ctx (a, off) : I.operand =
  if off = 0 then a
  else
    match a with
    | I.A (s, o) -> I.A (s, o + off)
    | I.G (s, o) -> I.G (s, o + off)
    | I.C k -> I.C (Int64.add k (Int64.of_int off))
    | _ -> emit ctx I.I64 (I.Bin (I.Add, a, I.C (Int64.of_int off)))

let load_raw ctx mt addr = let a, off = norm_addr addr in emit ctx mt (I.Load (a, off))
let store_raw ctx mt addr v = let a, off = norm_addr addr in emit_void ctx (I.Store (mt, a, off, v))

(* a scalar read into its register form: small integers widened to 32 bits *)
let load ctx line ty addr : I.operand =
  let mt = mem_ty line ty in
  let v = load_raw ctx mt addr in
  match ty with
  | TInt ((1 | 2), s) -> emit ctx I.I32 (I.Conv ((if s then I.Sext else I.Zext), mt, v))
  | _ -> v

let store ctx line ty addr v = store_raw ctx (mem_ty line ty) addr v

let int_info = function TInt (n, s) -> (n, s) | TPtr _ -> (8, false) | _ -> (0, false)

let rec convert ctx line (v : I.operand) (from : ty) (to_ : ty) : I.operand =
  let from = decay from in
  match from, to_ with
  | _, TVoid -> v
  | (TInt _ | TPtr _), (TInt _ | TPtr _) ->
      let fs, fsg = int_info from and ts, tsg = int_info to_ in
      if ts = 8 then (if fs = 8 then v else emit ctx I.I64 (I.Conv ((if fsg then I.Sext else I.Zext), I.I32, v)))
      else begin
        let v32 = if fs = 8 then emit ctx I.I32 (I.Conv (I.Trunc, I.I64, v)) else v in
        if ts = 4 then v32
        else if fs < 8 && ((fs < ts && (fsg = tsg || not fsg)) || (fs = ts && fsg = tsg)) then v32
        else if tsg then begin
          let mt = if ts = 1 then I.I8 else I.I16 in
          let t = emit ctx mt (I.Conv (I.Trunc, I.I32, v32)) in
          emit ctx I.I32 (I.Conv (I.Sext, mt, t))
        end else emit ctx I.I32 (I.Bin (I.And, v32, I.C (if ts = 1 then 0xFFL else 0xFFFFL)))
      end
  | (TInt _ | TPtr _), (TFloat | TDouble) ->
      let fs, fsg = int_info from in
      let ft = if fs = 8 then I.I64 else I.I32 in
      emit ctx (reg_ty line to_) (I.Conv ((if fsg || fs < 4 then I.SiToF else I.UiToF), ft, v))
  | (TFloat | TDouble), (TInt _ | TPtr _) ->
      let ts, tsg = int_info to_ in
      let ft = reg_ty line from in
      if ts = 8 then emit ctx I.I64 (I.Conv ((if tsg then I.FToSi else I.FToUi), ft, v))
      else if ts = 4 && not tsg then emit ctx I.I32 (I.Conv (I.Trunc, I.I64, emit ctx I.I64 (I.Conv (I.FToSi, ft, v))))
      else convert ctx line (emit ctx I.I32 (I.Conv (I.FToSi, ft, v))) (TInt (4, true)) to_
  | TFloat, TDouble -> emit ctx I.F64 (I.Conv (I.FExt, I.F32, v))
  | TDouble, TFloat -> emit ctx I.F32 (I.Conv (I.FTrunc, I.F64, v))
  | TFloat, TFloat | TDouble, TDouble | TVec, TVec -> v
  | _ -> err line "a conversion between types that cannot be converted"

let promote = function TInt (n, _) when n < 4 -> TInt (4, true) | t -> t

let arith_common line a b =
  match a, b with
  | TDouble, _ | _, TDouble -> TDouble
  | TFloat, _ | _, TFloat -> TFloat
  | _ -> (
      match promote a, promote b with
      | (TInt (sa, ga) as a), (TInt (sb, gb) as b) -> if sa = sb then TInt (sa, ga && gb) else if sa > sb then a else b
      | _ -> err line "arithmetic on a value that is not a number")

(* ---- symbols a function names ---- *)

let need_func g name =
  if not (Hashtbl.mem g.fseen name) then begin
    Hashtbl.replace g.fseen name ();
    g.fwork <- name :: g.fwork
  end

let str_sym g (s : string) : string =
  match Hashtbl.find_opt g.strs s with
  | Some n -> n
  | None ->
      g.nstr <- g.nstr + 1;
      let n = Printf.sprintf ".Lstr%d" g.nstr in
      Hashtbl.replace g.strs s n;
      g.data <- { d_name = n; d_bytes = Bytes.of_string (s ^ "\000"); d_size = String.length s + 1; d_align = 1; d_relocs = []; d_ro = true; d_const = true } :: g.data;
      n

let int_expr n = { e = EInt (Int64.of_int n, false, true); line = 0 }

(* an array written without its length takes it from its initializer *)
let complete_array g (ty : ty) (init : init option) : ty =
  match ty, init with
  | TArray (et, None), Some (IList items) ->
      let pos = ref 0 and len = ref 0 in
      List.iter (fun (des, _) ->
          (match des with [ DIndex i ] -> (try pos := Int64.to_int (const_int g i) with Not_const -> ()) | _ -> ());
          incr pos;
          len := max !len !pos) items;
      TArray (et, Some (int_expr !len))
  | TArray ((TInt (1, _) as et), None), Some (IExpr { e = EStr s }) -> TArray (et, Some (int_expr (String.length s + 1)))
  | _ -> ty

(* ---- static data ---- *)

let rec const_float g (e : expr) : float =
  match e.e with
  | EFloat (x, _) -> x
  | EInt (v, _, _) -> Int64.to_float v
  | EUn (Neg, x) -> -.const_float g x
  | ECast (_, x) -> const_float g x
  | _ -> raise Not_const

let rec need_global g name =
  if not (Hashtbl.mem g.emitted name) then begin
    Hashtbl.replace g.emitted name ();
    match Hashtbl.find_opt g.vdecls name with
    | Some d when not (d.dstorage = SExtern && d.dinit = None) ->
        let d = { d with dty = complete_array g d.dty d.dinit } in
        let size = sizeof g d.dty in
        let align = max (alignof g d.dty) (match d.dalign with Some a -> a | None -> 1) in
        let align = if size >= 16 then max align 16 else align in
        (match d.dinit with
         | None -> g.data <- { d_name = name; d_bytes = Bytes.empty; d_size = size; d_align = align; d_relocs = []; d_ro = false; d_const = false } :: g.data
         | Some init ->
             let buf = Bytes.make size '\000' and relocs = ref [] in
             ginit g buf relocs 0 d.dty init d.dline;
             g.data <- { d_name = name; d_bytes = buf; d_size = size; d_align = align; d_relocs = !relocs; d_ro = false; d_const = d.dconst } :: g.data)
    | _ -> ()   (* defined elsewhere *)
  end

(* the address a constant expression stands for: a symbol and an offset *)
and const_addr g (e : expr) : (string * int) option =
  match e.e with
  | EStr s -> Some (str_sym g s, 0)
  | ECast (_, x) -> const_addr g x
  | EUn (Addr, x) -> (match const_lv g x with Some (s, o, _) -> Some (s, o) | None -> None)
  | EId n when Hashtbl.mem g.fdecls n -> need_func g n; Some (n, 0)
  | EId _ | EMember _ | EIndex _ -> (
      match const_lv g e with
      | Some (s, o, (TArray _ | TFunc _)) -> Some (s, o)
      | _ -> None)
  | EBin (Add, p, k) -> (
      match const_addr g p with
      | Some (s, o) -> (try Some (s, o + Int64.to_int (const_int g k)) with Not_const -> None)
      | None -> None)
  | _ -> None

and const_lv g (e : expr) : (string * int * ty) option =
  match e.e with
  | EId n when Hashtbl.mem g.vdecls n -> need_global g n; Some (n, 0, (Hashtbl.find g.vdecls n).dty)
  | EId n when Hashtbl.mem g.fdecls n ->
      need_func g n;
      let fd = Hashtbl.find g.fdecls n in
      Some (n, 0, TFunc (fd.fn_ret, List.map snd fd.fn_params, fd.fn_variadic))
  | EMember (x, fl) -> (
      match const_lv g x with
      | Some (s, o, (TStruct k | TUnion k)) -> (
          match find_field g k fl with Some (ft, fo) -> Some (s, o + fo, ft) | None -> None)
      | _ -> None)
  | EIndex (x, i) -> (
      match const_lv g x with
      | Some (s, o, TArray (et, _)) -> (try Some (s, o + Int64.to_int (const_int g i) * sizeof g et, et) with Not_const -> None)
      | _ -> None)
  | _ -> None

and ginit g buf relocs off ty (init : init) line =
  match ty, init with
  | (TStruct k | TUnion k), IList items ->
      let members = (layout g k).members in
      let pos = ref 0 in
      List.iter (fun (des, it) ->
          match des with
          | [] ->
              (match List.nth_opt members !pos with
               | Some (_, ft, fo) -> ginit g buf relocs (off + fo) ft it line
               | None -> err line "too many initializers");
              incr pos
          | DField name :: rest ->
              let ft, fo = match find_field g k name with Some x -> x | None -> err line "no member %s" name in
              (* where a later positional initializer goes on *)
              List.iteri (fun i (n, _, _) -> if n = Some name then pos := i + 1) members;
              gdesignated g buf relocs (off + fo) ft rest it line
          | DIndex _ :: _ -> err line "an index designator in a struct") items
  | TArray (et, _), IList items ->
      let sz = sizeof g et in
      let pos = ref 0 in
      List.iter (fun (des, it) ->
          (match des with
           | [] -> ()
           | [ DIndex i ] -> pos := Int64.to_int (const_int g i)
           | _ -> err line "a designator this backend does not read");
          ginit g buf relocs (off + !pos * sz) et it line;
          incr pos) items
  | TArray (TInt (1, _), _), IExpr { e = EStr s } -> Bytes.blit_string s 0 buf off (min (String.length s) (Bytes.length buf - off))
  | _, IList [ ([], it) ] -> ginit g buf relocs off ty it line
  | (TFloat | TDouble), IExpr e ->
      let x = try const_float g e with Not_const -> err line "a static initializer that is not a constant" in
      if ty = TFloat then Bytes.set_int32_le buf off (Int32.bits_of_float x) else Bytes.set_int64_le buf off (Int64.bits_of_float x)
  | (TInt _ | TPtr _), IExpr e -> (
      match (try Some (const_int g e) with Not_const -> None) with
      | Some v -> (
          match sizeof g ty with
          | 1 -> Bytes.set_uint8 buf off (Int64.to_int v land 0xFF)
          | 2 -> Bytes.set_uint16_le buf off (Int64.to_int v land 0xFFFF)
          | 4 -> Bytes.set_int32_le buf off (Int64.to_int32 v)
          | _ -> Bytes.set_int64_le buf off v)
      | None -> (
          match const_addr g e with
          | Some (sym, add) when sizeof g ty = 8 -> relocs := (off, sym, add) :: !relocs
          | _ -> err line "a static initializer that is not a constant"))
  | _ -> err line "a static initializer of a form this backend does not read"

and gdesignated g buf relocs off ty des it line =
  match des, ty with
  | [], _ -> ginit g buf relocs off ty it line
  | DField name :: rest, (TStruct k | TUnion k) ->
      let ft, fo = match find_field g k name with Some x -> x | None -> err line "no member %s" name in
      gdesignated g buf relocs (off + fo) ft rest it line
  | DIndex i :: rest, TArray (et, _) -> gdesignated g buf relocs (off + Int64.to_int (const_int g i) * sizeof g et) et rest it line
  | _ -> err line "a designator that does not fit its type"

(* ---- expressions ---- *)

let lookup_local ctx name = List.assoc_opt name ctx.locals

let new_tmp ctx ty = I.A (I.new_slot ctx.f (max 1 (sizeof ctx.g ty)) (alignof ctx.g ty), 0)

let zero_of mt = if I.is_float mt then I.F 0.0 else I.C 0L

let copy_agg ctx ty (dst : I.operand * int) (src : I.operand * int) =
  if dst <> src then
    match leaves_opt ctx.g ty with
    | Some ls ->
        List.iter (fun (off, mt) ->
            let v = load_raw ctx mt (fst src, snd src + off) in
            store_raw ctx mt (fst dst, snd dst + off) v) ls
    | None -> emit_void ctx (I.Memcpy (add_off ctx dst, add_off ctx src, sizeof ctx.g ty))

let call_instr ctx (c : I.call) : I.operand list =
  let dsts = List.map (fun t -> I.fresh ctx.f t) c.rets in
  let d1, d2 = match dsts with [] -> (-1, -1) | [ a ] -> (a, -1) | a :: b :: _ -> (a, b) in
  add_instr ctx { I.op = I.Call c; dst = d1; dst2 = d2; ty = (match c.rets with t :: _ -> t | [] -> I.I64) };
  List.map (fun d -> I.V d) dsts

let zero_agg ctx ty (dst : I.operand * int) =
  match leaves_opt ctx.g ty with
  | Some ls -> List.iter (fun (off, mt) -> store_raw ctx mt (fst dst, snd dst + off) (zero_of mt)) ls
  | None ->
      need_func ctx.g "memset";
      ignore (call_instr ctx { I.callee = I.Direct "memset"; args = [ I.AVal (I.I64, add_off ctx dst); I.AVal (I.I32, I.C 0L); I.AVal (I.I64, I.C (Int64.of_int (sizeof ctx.g ty))) ];
                               rets = [ I.I64 ]; variadic = false; noreturn = false })

(* one eightbyte of a struct, read as the register it travels in *)
let load_piece ctx (addr : I.operand * int) (ls : (int * I.ty) list) i ((cls, bytes) as p) : I.operand =
  let lo = 8 * i in
  let mine = List.filter (fun (off, _) -> off >= lo && off < lo + 8) ls in
  let at off = (fst addr, snd addr + off) in
  match cls, mine with
  | CSse, [ (off, I.F64) ] when off = lo -> load_raw ctx I.F64 (at off)
  | CSse, [ (off, I.F32) ] when off = lo && bytes = 4 -> load_raw ctx I.F32 (at off)
  | CInt, [ (off, I.I64) ] when off = lo -> load_raw ctx I.I64 (at off)
  | _ ->
      let word =
        List.fold_left (fun acc (off, mt) ->
            let v = load_raw ctx mt (at off) in
            let v = match mt with
              | I.F64 -> emit ctx I.I64 (I.Conv (I.Bits, I.F64, v))
              | I.F32 -> emit ctx I.I64 (I.Conv (I.Zext, I.I32, emit ctx I.I32 (I.Conv (I.Bits, I.F32, v))))
              | I.I64 -> v
              | _ -> emit ctx I.I64 (I.Conv (I.Zext, mt, v)) in
            let v = emit ctx I.I64 (I.Bin (I.Shl, v, I.C (Int64.of_int (8 * (off - lo))))) in
            match acc with None -> Some v | Some a -> Some (emit ctx I.I64 (I.Bin (I.Or, a, v)))) None mine in
      let word = match word with Some w -> w | None -> I.C 0L in
      if piece_ty p = I.I64 then word
      else if piece_ty p = I.F64 then emit ctx I.F64 (I.Conv (I.Bits, I.I64, word))
      else emit ctx I.F32 (I.Conv (I.Bits, I.I32, emit ctx I.I32 (I.Conv (I.Trunc, I.I64, word))))

let store_piece ctx (addr : I.operand * int) (ls : (int * I.ty) list) i ((cls, bytes) as p) (v : I.operand) =
  let lo = 8 * i in
  let mine = List.filter (fun (off, _) -> off >= lo && off < lo + 8) ls in
  let at off = (fst addr, snd addr + off) in
  match cls, mine with
  | CSse, [ (off, I.F64) ] when off = lo -> store_raw ctx I.F64 (at off) v
  | CSse, [ (off, I.F32) ] when off = lo && bytes = 4 -> store_raw ctx I.F32 (at off) v
  | CInt, [ (off, I.I64) ] when off = lo -> store_raw ctx I.I64 (at off) v
  | _ ->
      let word =
        if piece_ty p = I.I64 then v
        else if piece_ty p = I.F64 then emit ctx I.I64 (I.Conv (I.Bits, I.F64, v))
        else emit ctx I.I64 (I.Conv (I.Zext, I.I32, emit ctx I.I32 (I.Conv (I.Bits, I.F32, v)))) in
      List.iter (fun (off, mt) ->
          let x = emit ctx I.I64 (I.Bin (I.LShr, word, I.C (Int64.of_int (8 * (off - lo))))) in
          let x = match mt with
            | I.I64 -> x
            | I.F64 -> emit ctx I.F64 (I.Conv (I.Bits, I.I64, x))
            | I.F32 -> emit ctx I.F32 (I.Conv (I.Bits, I.I32, emit ctx I.I32 (I.Conv (I.Trunc, I.I64, x))))
            | _ -> emit ctx mt (I.Conv (I.Trunc, I.I64, x)) in
          store_raw ctx mt (at off) x) mine

let leaves_exn ctx ty = match leaves_opt ctx.g ty with Some l -> l | None -> []

let fn_attrs g name = match Hashtbl.find_opt g.fattrs name with Some a -> a | None -> []

let rec gen ctx (e : expr) : res * ty =
  let line = e.line in
  match e.e with
  | EInt (v, u, l) -> (RVal (I.C (if l then v else Fold.norm I.I32 v)), TInt ((if l then 8 else 4), not u))
  | EFloat (x, isf) -> if isf then (RVal (I.F (Fold.single x)), TFloat) else (RVal (I.F x), TDouble)
  | EStr s -> (RMem (I.G (str_sym ctx.g s, 0), 0), TArray (TInt (1, true), Some (int_expr (String.length s + 1))))
  | EId name -> (
      match lookup_local ctx name with
      | Some l -> (RMem (l.laddr, 0), l.lty)
      | None -> (
          match Hashtbl.find_opt ctx.g.enums name with
          | Some v -> (RVal (I.C v), TInt (4, true))
          | None -> (
              match Hashtbl.find_opt ctx.g.vdecls name with
              | Some d -> need_global ctx.g name; (RMem (I.G (name, 0), 0), d.dty)
              | None -> (
                  match Hashtbl.find_opt ctx.g.fdecls name with
                  | Some fd -> need_func ctx.g name; (RMem (I.G (name, 0), 0), TFunc (fd.fn_ret, List.map snd fd.fn_params, fd.fn_variadic))
                  | None -> err line "unknown name %s" name))))
  | ECall (fn, args) -> gen_call ctx line fn args
  | EUn (Neg, x) ->
      let v, t = gen_val ctx x in
      let t' = promote t in
      let v = convert ctx line v t t' in
      if is_float t' then (RVal (emit ctx (reg_ty line t') (I.Un (I.FNeg, v))), t')
      else (RVal (emit ctx (reg_ty line t') (I.Bin (I.Sub, I.C 0L, v))), t')
  | EUn (BNot, x) ->
      let v, t = gen_val ctx x in
      let t' = promote t in
      let v = convert ctx line v t t' in
      (RVal (emit ctx (reg_ty line t') (I.Bin (I.Xor, v, I.C (-1L)))), t')
  | EUn (Plus, x) ->
      let v, t = gen_val ctx x in
      (RVal (convert ctx line v t (promote t)), promote t)
  | EUn (LNot, x) ->
      let v, t = gen_val ctx x in
      if is_float t then (RVal (emit ctx I.I32 (I.Cmp (I.FEq, reg_ty line t, v, I.F 0.0))), TInt (4, true))
      else (RVal (emit ctx I.I32 (I.Cmp (I.Eq, reg_ty line t, v, I.C 0L))), TInt (4, true))
  | EUn (Deref, x) -> (
      let v, t = gen_val ctx x in
      match t with
      | TPtr p -> (RMem (v, 0), p)
      | _ -> err line "the operand of * is not a pointer")
  | EUn (Addr, x) -> (
      match gen ctx x with
      | RMem (a, off), t -> (RVal (add_off ctx (a, off)), TPtr t)
      | RVal _, _ -> err line "the operand of & has no address")
  | EUn (((PreInc | PreDec | PostInc | PostDec) as op), x) -> (
      match gen ctx x with
      | RMem (a, off), t ->
          let old = load ctx line t (a, off) in
          let neg = (op = PreDec || op = PostDec) in
          let nw =
            match t with
            | TPtr p -> emit ctx I.I64 (I.Bin (I.Add, old, I.C (Int64.of_int ((if neg then -1 else 1) * sizeof ctx.g p))))
            | TFloat | TDouble -> emit ctx (reg_ty line t) (I.Bin ((if neg then I.FSub else I.FAdd), old, I.F 1.0))
            | _ ->
                let v = emit ctx (reg_ty line t) (I.Bin (I.Add, old, I.C (if neg then -1L else 1L))) in
                convert ctx line v (promote t) t in
          store ctx line t (a, off) nw;
          (RVal (if op = PreInc || op = PreDec then nw else old), t)
      | _ -> err line "++ or -- of something that cannot be assigned")
  | EBin ((LAnd | LOr), _, _) -> (RVal (cond_value ctx e), TInt (4, true))
  | EBin (op, a, b) ->
      let va = gen_val ctx a in
      let vb = gen_val ctx b in
      let v, t = binop ctx line op va vb in
      (RVal v, t)
  | EAssign (None, l, r) -> (
      match gen ctx l with
      | RMem (a, off), t when is_agg t -> (
          match gen ctx r with
          | RMem (sa, soff), _ -> copy_agg ctx t (a, off) (sa, soff); (RMem (a, off), t)
          | _ -> err line "a struct is assigned something that is not one")
      | RMem (a, off), t ->
          let v, vt = gen_val ctx r in
          let v = convert ctx line v vt t in
          store ctx line t (a, off) v;
          (RVal v, t)
      | _ -> err line "an assignment to something that cannot be assigned")
  | EAssign (Some op, l, r) -> (
      match gen ctx l with
      | RMem (a, off), t ->
          let old = load ctx line t (a, off) in
          let vr = gen_val ctx r in
          let v, vt = binop ctx line op (old, t) vr in
          let v = convert ctx line v vt t in
          store ctx line t (a, off) v;
          (RVal v, t)
      | _ -> err line "an assignment to something that cannot be assigned")
  | ECond (c, a, b) ->
      let tb = fresh_block ctx and fb = fresh_block ctx and join = fresh_block ctx in
      gen_cond ctx c tb fb 0;
      start ctx tb;
      let ra, ta = gen ctx a in
      if is_agg ta then begin
        let tmp = new_tmp ctx ta in
        (match ra with RMem (s, o) -> copy_agg ctx ta (tmp, 0) (s, o) | _ -> ());
        jump ctx join;
        start ctx fb;
        (match gen ctx b with RMem (s, o), _ -> copy_agg ctx ta (tmp, 0) (s, o) | _ -> ());
        jump ctx join;
        start ctx join;
        (RMem (tmp, 0), ta)
      end else if ta = TVoid then begin
        jump ctx join;
        start ctx fb;
        ignore (gen ctx b);
        jump ctx join;
        start ctx join;
        (RVal (I.C 0L), TVoid)
      end else begin
        let va = rval ctx line (ra, ta) and ta = decay ta in
        let a_end = ctx.cur and a_fin = ctx.fin in
        start ctx fb;
        let vb, tb_ = gen_val ctx b in
        let b_end = ctx.cur and b_fin = ctx.fin in
        let is_null (x : expr) = (match x.e with EInt (0L, _, _) -> true | ECast (TPtr TVoid, { e = EInt (0L, _, _) }) -> true | _ -> false) in
        let t =
          match ta, tb_ with
          | TPtr _, TPtr TVoid when not (is_null b) -> ta
          | TPtr TVoid, TPtr _ when not (is_null a) -> tb_
          | TPtr _, _ when is_null b -> ta
          | _, TPtr _ when is_null a -> tb_
          | TPtr _, _ -> ta
          | _, TPtr _ -> tb_
          | _ -> arith_common line ta tb_ in
        let tmp = new_tmp ctx t in
        ctx.cur <- a_end; ctx.fin <- a_fin;
        store ctx line t (tmp, 0) (convert ctx line va ta t);
        jump ctx join;
        ctx.cur <- b_end; ctx.fin <- b_fin;
        store ctx line t (tmp, 0) (convert ctx line vb tb_ t);
        jump ctx join;
        start ctx join;
        (RVal (load ctx line t (tmp, 0)), t)
      end
  | ECast (TVoid, x) -> ignore (gen ctx x); (RVal (I.C 0L), TVoid)
  | ECast (t, x) when is_agg t -> gen ctx x
  | ECast (t, x) ->
      let v, vt = gen_val ctx x in
      (RVal (convert ctx line v vt t), t)
  | ECompound (t, init) ->
      let t = complete_array ctx.g t (Some init) in
      let tmp = new_tmp ctx t in
      init_local ctx line (tmp, 0) t init;
      (RMem (tmp, 0), t)
  | ESizeofT t -> (RVal (I.C (Int64.of_int (sizeof ctx.g t))), TInt (8, false))
  | ESizeofE x -> (RVal (I.C (Int64.of_int (sizeof ctx.g (type_of ctx x)))), TInt (8, false))
  | EAlignofT t -> (RVal (I.C (Int64.of_int (alignof ctx.g t))), TInt (8, false))
  | EOffsetof (t, m) -> (RVal (I.C (Int64.of_int (offset_of ctx.g t m line))), TInt (8, false))
  | EMember (x, fl) -> (
      match gen ctx x with
      | RMem (a, off), (TStruct k | TUnion k) -> (
          match find_field ctx.g k fl with
          | Some (ft, fo) -> (RMem (a, off + fo), ft)
          | None -> err line "no member %s" fl)
      | _ -> err line "a member of something that is not a struct")
  | EArrow (x, fl) -> (
      match gen_val ctx x with
      | v, TPtr (TStruct k | TUnion k) -> (
          match find_field ctx.g k fl with
          | Some (ft, fo) -> (RMem (v, fo), ft)
          | None -> err line "no member %s" fl)
      | _ -> err line "-> on something that is not a pointer to a struct")
  | EIndex (a, i) -> (
      let pv, pt = gen_val ctx a in
      let iv, it = gen_val ctx i in
      match pt with
      | TPtr et ->
          let sz = sizeof ctx.g et in
          (match convert ctx line iv it (TInt (8, true)) with
           | I.C k -> (RMem (pv, Int64.to_int k * sz), et)
           | i64 ->
               let scaled = emit ctx I.I64 (I.Bin (I.Mul, i64, I.C (Int64.of_int sz))) in
               (RMem (emit ctx I.I64 (I.Bin (I.Add, pv, scaled)), 0), et))
      | _ -> err line "an index into something that is not an array or pointer")
  | EComma (a, b) -> ignore (gen ctx a); gen ctx b

and rval ctx line ((r, ty) : res * ty) : I.operand =
  match r, ty with
  | RVal v, _ -> v
  | RMem (a, off), (TArray _ | TFunc _) -> add_off ctx (a, off)
  | RMem _, (TStruct _ | TUnion _) -> err line "a struct where a scalar is needed"
  | RMem (a, off), _ -> load ctx line ty (a, off)

and gen_val ctx (e : expr) : I.operand * ty =
  let r, t = gen ctx e in
  (rval ctx e.line (r, t), decay t)

(* the type of an expression that is not evaluated: its code goes to a block nothing reaches *)
and type_of ctx (e : expr) : ty =
  let cur = ctx.cur and fin = ctx.fin in
  start ctx (fresh_block ctx);
  let _, t = gen ctx e in
  ctx.cur <- cur; ctx.fin <- fin;
  t

and cond_value ctx (e : expr) : I.operand =
  let tb = fresh_block ctx and fb = fresh_block ctx and join = fresh_block ctx in
  let tmp = new_tmp ctx (TInt (4, true)) in
  gen_cond ctx e tb fb 0;
  start ctx tb; store_raw ctx I.I32 (tmp, 0) (I.C 1L); jump ctx join;
  start ctx fb; store_raw ctx I.I32 (tmp, 0) (I.C 0L); jump ctx join;
  start ctx join;
  load_raw ctx I.I32 (tmp, 0)

and gen_cond ctx (e : expr) (t : I.block) (f : I.block) hint =
  match e.e with
  | EUn (LNot, x) -> gen_cond ctx x f t (-hint)
  | EBin (LAnd, a, b) ->
      let mid = fresh_block ctx in
      gen_cond ctx a mid f (if hint > 0 then 1 else 0);
      start ctx mid;
      gen_cond ctx b t f hint
  | EBin (LOr, a, b) ->
      let mid = fresh_block ctx in
      gen_cond ctx a t mid (if hint < 0 then -1 else 0);
      start ctx mid;
      gen_cond ctx b t f hint
  | ECall ({ e = EId "__builtin_expect" }, [ x; k ]) ->
      let likely = (try const_int ctx.g k <> 0L with Not_const -> true) in
      gen_cond ctx x t f (if likely then 1 else -1)
  | _ -> (
      let v, ty = gen_val ctx e in
      let v = if is_float ty then emit ctx I.I32 (I.Cmp (I.FNe, reg_ty e.line ty, v, I.F 0.0)) else v in
      match v with
      | I.C k -> terminate ctx (I.Jmp (if k <> 0L then t.bid else f.bid))
      | I.A _ | I.G _ -> terminate ctx (I.Jmp t.bid)
      | _ -> terminate ctx (I.Br (v, t.bid, f.bid, hint)))

and binop ctx line op ((va, ta) : I.operand * ty) ((vb, tb) : I.operand * ty) : I.operand * ty =
  let ta = decay ta and tb = decay tb in
  let int_t = TInt (4, true) in
  match op, ta, tb with
  | Add, TPtr p, (TInt _ as it) | Add, (TInt _ as it), TPtr p ->
      let pv, iv = if (match ta with TPtr _ -> true | _ -> false) then (va, vb) else (vb, va) in
      let i64 = convert ctx line iv it (TInt (8, true)) in
      let scaled = emit ctx I.I64 (I.Bin (I.Mul, i64, I.C (Int64.of_int (sizeof ctx.g p)))) in
      (emit ctx I.I64 (I.Bin (I.Add, pv, scaled)), TPtr p)
  | Sub, TPtr p, TInt _ ->
      let i64 = convert ctx line vb tb (TInt (8, true)) in
      let scaled = emit ctx I.I64 (I.Bin (I.Mul, i64, I.C (Int64.of_int (sizeof ctx.g p)))) in
      (emit ctx I.I64 (I.Bin (I.Sub, va, scaled)), TPtr p)
  | Sub, TPtr p, TPtr _ ->
      let d = emit ctx I.I64 (I.Bin (I.Sub, va, vb)) in
      let sz = sizeof ctx.g p in
      ((if sz = 1 then d else emit ctx I.I64 (I.Bin (I.SDiv, d, I.C (Int64.of_int sz)))), TInt (8, true))
  | (Lt | Gt | Le | Ge | Eq | Ne), _, _ when (match ta, tb with TPtr _, _ | _, TPtr _ -> true | _ -> false) ->
      let a = convert ctx line va ta (TInt (8, false)) and b = convert ctx line vb tb (TInt (8, false)) in
      let c = match op with Lt -> I.Ult | Gt -> I.Ugt | Le -> I.Ule | Ge -> I.Uge | Eq -> I.Eq | _ -> I.Ne in
      (emit ctx I.I32 (I.Cmp (c, I.I64, a, b)), int_t)
  | (Lt | Gt | Le | Ge | Eq | Ne), _, _ ->
      let t = arith_common line ta tb in
      let a = convert ctx line va ta t and b = convert ctx line vb tb t in
      let c =
        if is_float t then (match op with Lt -> I.FLt | Gt -> I.FGt | Le -> I.FLe | Ge -> I.FGe | Eq -> I.FEq | _ -> I.FNe)
        else
          let signed = (match t with TInt (_, s) -> s | _ -> false) in
          match op with
          | Lt -> if signed then I.Slt else I.Ult
          | Gt -> if signed then I.Sgt else I.Ugt
          | Le -> if signed then I.Sle else I.Ule
          | Ge -> if signed then I.Sge else I.Uge
          | Eq -> I.Eq
          | _ -> I.Ne in
      (emit ctx I.I32 (I.Cmp (c, reg_ty line t, a, b)), int_t)
  | (Shl | Shr), _, _ ->
      let t = promote ta in
      let a = convert ctx line va ta t in
      let b = convert ctx line vb tb (match t with TInt (8, _) -> TInt (8, false) | _ -> TInt (4, false)) in
      let signed = (match t with TInt (_, s) -> s | _ -> false) in
      (emit ctx (reg_ty line t) (I.Bin ((if op = Shl then I.Shl else if signed then I.AShr else I.LShr), a, b)), t)
  | (LAnd | LOr), _, _ -> err line "a logical operator in an assignment"
  | _ ->
      let t = arith_common line ta tb in
      let a = convert ctx line va ta t and b = convert ctx line vb tb t in
      let signed = (match t with TInt (_, s) -> s | _ -> false) in
      let o =
        if is_float t then (match op with Add -> I.FAdd | Sub -> I.FSub | Mul -> I.FMul | Div -> I.FDiv | _ -> err line "an integer operator on a float")
        else
          match op with
          | Add -> I.Add | Sub -> I.Sub | Mul -> I.Mul
          | Div -> if signed then I.SDiv else I.UDiv
          | Mod -> if signed then I.SRem else I.URem
          | BAnd -> I.And | BOr -> I.Or | BXor -> I.Xor
          | _ -> err line "an operator this backend does not read" in
      (emit ctx (reg_ty line t) (I.Bin (o, a, b)), t)

(* a value of the type from an expression, as the arguments of a call take it *)
and pass_arg ctx line (pt : ty) (a : expr) : I.arg =
  if is_agg pt then begin
    match gen ctx a with
    | RMem (addr, off), _ -> (
        match classify ctx.g pt with
        | PRegs pieces ->
            let ls = leaves_exn ctx pt in
            I.AGroup (List.mapi (fun i p -> (piece_ty p, load_piece ctx (addr, off) ls i p)) pieces)
        | _ -> I.AByval (add_off ctx (addr, off), sizeof ctx.g pt, max 8 (alignof ctx.g pt)))
    | _ -> err line "a struct parameter is given something that is not a struct"
  end else begin
    let v, vt = gen_val ctx a in
    I.AVal (reg_ty line pt, convert ctx line v vt pt)
  end

and gen_call ctx line (fn : expr) (args : expr list) : res * ty =
  let builtin = match fn.e with EId n when lookup_local ctx n = None -> Some n | _ -> None in
  let const_arg v = match v with I.C k -> Some (Int64.to_int k) | _ -> None in
  match builtin, args with
  | Some "__builtin_expect", [ x; _ ] -> let v, t = gen_val ctx x in (RVal v, t)
  (* the SSE2 the runtime's header uses for its tables and strings *)
  | Some "_mm_loadu_si128", [ p ] -> let v, _ = gen_val ctx p in (RMem (v, 0), TVec)
  | Some "_mm_set1_epi8", [ c ] ->
      let v, t = gen_val ctx c in
      (RVal (emit ctx I.V128 (I.Un (I.VSplat8, convert ctx line v t (TInt (4, true))))), TVec)
  | Some (("_mm_cmpeq_epi8" | "_mm_and_si128") as name), [ x; y ] ->
      let vx, _ = gen_val ctx x in
      let vy, _ = gen_val ctx y in
      (RVal (emit ctx I.V128 (I.Bin ((if name = "_mm_cmpeq_epi8" then I.VCmpEq8 else I.VAnd), vx, vy))), TVec)
  | Some "_mm_movemask_epi8", [ x ] ->
      let vx, _ = gen_val ctx x in
      (RVal (emit ctx I.I32 (I.Un (I.VMask, vx))), TInt (4, true))
  | Some "__builtin_unreachable", [] ->
      terminate ctx I.Unreachable;
      dead_end ctx;
      (RVal (I.C 0L), TVoid)
  | Some (("__builtin_add_overflow" | "__builtin_sub_overflow" | "__builtin_mul_overflow") as name), [ a; b; r ] -> (
      let va, ta = gen_val ctx a in
      let vb, tb = gen_val ctx b in
      let pr, pt = gen_val ctx r in
      match pt with
      | TPtr (TInt (n, s) as t) ->
          let k = if name = "__builtin_add_overflow" then I.OAdd else if name = "__builtin_sub_overflow" then I.OSub else I.OMul in
          if n >= 4 then begin
            let a = convert ctx line va ta t and b = convert ctx line vb tb t in
            let rt = reg_ty line t in
            let d = I.fresh ctx.f rt and d2 = I.fresh ctx.f I.I32 in
            add_instr ctx { I.op = I.Ovf (k, s, a, b); dst = d; dst2 = d2; ty = rt };
            store ctx line t (pr, 0) (I.V d);
            (RVal (I.V d2), TInt (4, true))
          end else begin
            (* a narrow type: worked out wide, where it cannot overflow, and compared with itself narrowed *)
            let wide = TInt (8, true) in
            let a = convert ctx line (convert ctx line va ta t) t wide and b = convert ctx line (convert ctx line vb tb t) t wide in
            let w = emit ctx I.I64 (I.Bin ((match k with I.OAdd -> I.Add | I.OSub -> I.Sub | I.OMul -> I.Mul), a, b)) in
            let narrow = convert ctx line w wide t in
            store ctx line t (pr, 0) narrow;
            let back = convert ctx line narrow t wide in
            (RVal (emit ctx I.I32 (I.Cmp (I.Ne, I.I64, back, w))), TInt (4, true))
          end
      | _ -> err line "the result of an overflow check is not a pointer to an integer")
  | Some "__builtin_clzll", [ x ] ->
      let v, t = gen_val ctx x in
      let v = convert ctx line v t (TInt (8, false)) in
      (RVal (emit ctx I.I32 (I.Conv (I.Trunc, I.I64, emit ctx I.I64 (I.Un (I.Clz, v))))), TInt (4, true))
  | Some "__builtin_ctz", [ x ] ->
      let v, t = gen_val ctx x in
      let v = convert ctx line v t (TInt (4, false)) in
      (RVal (emit ctx I.I32 (I.Un (I.Ctz, v))), TInt (4, true))
  | Some (("__builtin_atomic_fetch_add_u32" | "__builtin_atomic_fetch_sub_u32") as name), [ p; d ] ->
      let pv, _ = gen_val ctx p in
      let dv, dt = gen_val ctx d in
      let dv = convert ctx line dv dt (TInt (4, false)) in
      let dv = if name = "__builtin_atomic_fetch_add_u32" then dv else emit ctx I.I32 (I.Bin (I.Sub, I.C 0L, dv)) in
      let dst = I.fresh ctx.f I.I32 in
      add_instr ctx { I.op = I.AtomicAdd (pv, dv); dst; dst2 = -1; ty = I.I32 };
      (RVal (I.V dst), TInt (4, false))
  | Some "sqrt", [ x ] ->
      let v, t = gen_val ctx x in
      (RVal (emit ctx I.F64 (I.Un (I.FSqrt, convert ctx line v t TDouble))), TDouble)
  | Some "fabs", [ x ] ->
      let v, t = gen_val ctx x in
      (RVal (emit ctx I.F64 (I.Un (I.FAbs, convert ctx line v t TDouble))), TDouble)
  | Some "sqrtf", [ x ] ->
      let v, t = gen_val ctx x in
      (RVal (emit ctx I.F32 (I.Un (I.FSqrt, convert ctx line v t TFloat))), TFloat)
  | Some "memcpy", [ d; s; n ] when (let dv = type_of ctx n in ignore dv; true) -> (
      let dv, dt = gen_val ctx d in
      let sv, _ = gen_val ctx s in
      let nv, nt = gen_val ctx n in
      match const_arg nv with
      | Some k when k >= 0 && k <= 64 ->
          List.iter (fun (off, mt) -> store_raw ctx mt (dv, off) (load_raw ctx mt (sv, off))) (chunks 0 k);
          (RVal dv, dt)
      | _ ->
          need_func ctx.g "memcpy";
          let r = call_instr ctx { I.callee = I.Direct "memcpy"; args = [ I.AVal (I.I64, dv); I.AVal (I.I64, sv); I.AVal (I.I64, convert ctx line nv nt (TInt (8, false))) ];
                                   rets = [ I.I64 ]; variadic = false; noreturn = false } in
          (RVal (List.hd r), TPtr TVoid))
  | _ ->
      (* an ordinary call *)
      let direct, (ret, params, variadic) =
        match builtin with
        | Some n when Hashtbl.mem ctx.g.fdecls n && not (Hashtbl.mem ctx.g.vdecls n) ->
            let fd = Hashtbl.find ctx.g.fdecls n in
            need_func ctx.g n;
            (Some n, (fd.fn_ret, List.map snd fd.fn_params, fd.fn_variadic))
        | _ -> (None, (TVoid, [], false)) in
      let callee, (ret, params, variadic) =
        match direct with
        | Some n -> (I.Direct n, (ret, params, variadic))
        | None -> (
            match gen_val ctx fn with
            | v, TPtr (TFunc (r, ps, va)) -> (I.Indirect v, (r, ps, va))
            | _ -> err line "a call of something that is not a function") in
      let noreturn = (match direct with Some n -> List.mem ANoreturn (fn_attrs ctx.g n) | None -> false) in
      let rec pass ps (xs : expr list) =
        match ps, xs with
        | p :: ps, x :: xs -> let a = pass_arg ctx line p x in a :: pass ps xs
        | [], x :: xs when variadic ->
            let v, vt = gen_val ctx x in
            let a =
              match vt with
              | TFloat -> I.AVal (I.F64, convert ctx line v vt TDouble)
              | TDouble -> I.AVal (I.F64, v)
              | _ -> let t = promote vt in I.AVal (reg_ty line t, convert ctx line v vt t) in
            a :: pass [] xs
        | [], [] -> []
        | _ -> err line "a call with the wrong number of arguments" in
      let finish () = if noreturn then begin terminate ctx I.Unreachable; dead_end ctx end in
      if ret = TVoid then begin
        let args = pass params args in
        ignore (call_instr ctx { I.callee; args; rets = []; variadic; noreturn });
        finish ();
        (RVal (I.C 0L), TVoid)
      end else if is_agg ret then begin
        let tmp = new_tmp ctx ret in
        match classify ctx.g ret with
        | PRegs pieces ->
            let args = pass params args in
            let rs = call_instr ctx { I.callee; args; rets = List.map piece_ty pieces; variadic; noreturn } in
            let ls = leaves_exn ctx ret in
            List.iteri (fun i (p, v) -> store_piece ctx (tmp, 0) ls i p v) (List.combine pieces rs);
            finish ();
            (RMem (tmp, 0), ret)
        | _ ->
            let args = pass params args in
            ignore (call_instr ctx { I.callee; args = I.AVal (I.I64, tmp) :: args; rets = [ I.I64 ]; variadic; noreturn });
            finish ();
            (RMem (tmp, 0), ret)
      end else begin
        let args = pass params args in
        let rs = call_instr ctx { I.callee; args; rets = [ reg_ty line ret ]; variadic; noreturn } in
        finish ();
        (* a narrow result arrives with the rest of its register unspecified *)
        let v = List.hd rs in
        let v = match ret with
          | TInt (1, s) -> emit ctx I.I32 (I.Conv ((if s then I.Sext else I.Zext), I.I8, emit ctx I.I8 (I.Conv (I.Trunc, I.I32, v))))
          | TInt (2, s) -> emit ctx I.I32 (I.Conv ((if s then I.Sext else I.Zext), I.I16, emit ctx I.I16 (I.Conv (I.Trunc, I.I32, v))))
          | _ -> v in
        (RVal v, ret)
      end

(* ---- initializers of locals ---- *)

and init_local ctx line (dst : I.operand * int) (ty : ty) (init : init) =
  match ty, init with
  | _, IExpr { e = ECompound (t, i) } when is_agg ty && t = ty -> init_local ctx line dst ty i
  | (TStruct _ | TUnion _), IExpr e -> (
      match gen ctx e with
      | RMem (s, o), _ -> copy_agg ctx ty dst (s, o)
      | _ -> err line "a struct is initialized with something that is not one")
  | TArray (TInt (1, _), _), IExpr { e = EStr s } ->
      String.iteri (fun i ch -> store_raw ctx I.I8 (fst dst, snd dst + i) (I.C (Int64.of_int (Char.code ch)))) s;
      if String.length s < sizeof ctx.g ty then store_raw ctx I.I8 (fst dst, snd dst + String.length s) (I.C 0L)
  | (TStruct _ | TUnion _ | TArray _), IList items ->
      zero_agg ctx ty dst;
      init_items ctx line dst ty items
  | _, IList [ ([], it) ] -> init_local ctx line dst ty it
  | _, IExpr e ->
      let v, vt = gen_val ctx e in
      store ctx line ty dst (convert ctx line v vt ty)
  | _ -> err line "an initializer of a form this backend does not read"

and init_items ctx line (dst : I.operand * int) ty items =
  match ty with
  | TStruct k | TUnion k ->
      let members = (layout ctx.g k).members in
      let pos = ref 0 in
      List.iter (fun (des, it) ->
          match des with
          | [] ->
              (match List.nth_opt members !pos with
               | Some (_, ft, fo) -> init_member ctx line (fst dst, snd dst + fo) ft it
               | None -> err line "too many initializers");
              incr pos
          | DField name :: rest ->
              let ft, fo = match find_field ctx.g k name with Some x -> x | None -> err line "no member %s" name in
              List.iteri (fun i (n, _, _) -> if n = Some name then pos := i + 1) members;
              init_designated ctx line (fst dst, snd dst + fo) ft rest it
          | DIndex _ :: _ -> err line "an index designator in a struct") items
  | TArray (et, _) ->
      let sz = sizeof ctx.g et in
      let pos = ref 0 in
      List.iter (fun (des, it) ->
          (match des with
           | [] -> ()
           | [ DIndex i ] -> pos := (try Int64.to_int (const_int ctx.g i) with Not_const -> err line "an index designator that is not a constant")
           | _ -> err line "a designator this backend does not read");
          init_member ctx line (fst dst, snd dst + !pos * sz) et it;
          incr pos) items
  | _ -> err line "braces around the initializer of a scalar"

(* a member of something already zeroed *)
and init_member ctx line dst ty (it : init) =
  match ty, it with
  | (TStruct _ | TUnion _ | TArray _), IList items -> init_items ctx line dst ty items
  | _ -> init_local ctx line dst ty it

and init_designated ctx line dst ty des it =
  match des, ty with
  | [], _ -> init_member ctx line dst ty it
  | DField name :: rest, (TStruct k | TUnion k) ->
      let ft, fo = match find_field ctx.g k name with Some x -> x | None -> err line "no member %s" name in
      init_designated ctx line (fst dst, snd dst + fo) ft rest it
  | DIndex i :: rest, TArray (et, _) ->
      let k = (try Int64.to_int (const_int ctx.g i) with Not_const -> err line "an index designator that is not a constant") in
      init_designated ctx line (fst dst, snd dst + k * sizeof ctx.g et) et rest it
  | _ -> err line "a designator that does not fit its type"

(* ---- statements ---- *)

let label_block ctx name =
  match Hashtbl.find_opt ctx.labels name with
  | Some b -> b
  | None -> let b = fresh_block ctx in Hashtbl.replace ctx.labels name b; b

let static_count = ref 0

let rec stmt ctx (s : stmt) =
  let line = s.sline in
  match s.s with
  | SEmpty -> ()
  | SExpr e -> ignore (gen ctx e)
  | SDecl ds -> List.iter (decl ctx) ds
  | SBlock ss ->
      let saved = ctx.locals in
      List.iter (stmt ctx) ss;
      ctx.locals <- saved
  | SIf (c, a, b) ->
      let tb = fresh_block ctx and join = fresh_block ctx in
      let fb = match b with Some _ -> fresh_block ctx | None -> join in
      gen_cond ctx c tb fb 0;
      start ctx tb; stmt ctx a; jump ctx join;
      (match b with Some b -> start ctx fb; stmt ctx b; jump ctx join | None -> ());
      start ctx join
  | SWhile (c, body) ->
      let head = fresh_block ctx and bb = fresh_block ctx and exit = fresh_block ctx in
      jump ctx head;
      start ctx head;
      gen_cond ctx c bb exit 0;
      loop_body ctx bb body ~brk:exit ~cont:head;
      jump ctx head;
      start ctx exit
  | SDo (body, c) ->
      let bb = fresh_block ctx and cb = fresh_block ctx and exit = fresh_block ctx in
      jump ctx bb;
      loop_body ctx bb body ~brk:exit ~cont:cb;
      jump ctx cb;
      start ctx cb;
      gen_cond ctx c bb exit 0;
      start ctx exit
  | SFor (init, c, step, body) ->
      let saved = ctx.locals in
      (match init with Some i -> stmt ctx i | None -> ());
      let head = fresh_block ctx and bb = fresh_block ctx and sb = fresh_block ctx and exit = fresh_block ctx in
      jump ctx head;
      start ctx head;
      (match c with Some c -> gen_cond ctx c bb exit 1 | None -> jump ctx bb);
      loop_body ctx bb body ~brk:exit ~cont:sb;
      jump ctx sb;
      start ctx sb;
      (match step with Some e -> ignore (gen ctx e) | None -> ());
      jump ctx head;
      start ctx exit;
      ctx.locals <- saved
  | SSwitch (e, body) ->
      let v, t = gen_val ctx e in
      let v = convert ctx line v t (promote t) in
      let sw = ctx.cur and sw_fin = ctx.fin in
      let exit = fresh_block ctx in
      let cases = ref [] and default = ref None in
      ctx.cases <- (cases, default) :: ctx.cases;
      ctx.breaks <- exit.bid :: ctx.breaks;
      dead_end ctx;
      stmt ctx body;
      jump ctx exit;
      ctx.cases <- List.tl ctx.cases;
      ctx.breaks <- List.tl ctx.breaks;
      if not sw_fin then sw.term <- I.Switch (v, List.rev !cases, (match !default with Some d -> d | None -> exit.bid));
      start ctx exit
  | SCase (e, body) ->
      let b = fresh_block ctx in
      jump ctx b;
      start ctx b;
      (match ctx.cases with
       | (cases, _) :: _ ->
           let k = (try const_int ctx.g e with Not_const -> err line "a case that is not a constant") in
           cases := (k, b.bid) :: !cases
       | [] -> err line "a case outside a switch");
      stmt ctx body
  | SDefault body ->
      let b = fresh_block ctx in
      jump ctx b;
      start ctx b;
      (match ctx.cases with (_, d) :: _ -> d := Some b.bid | [] -> err line "a default outside a switch");
      stmt ctx body
  | SBreak -> (match ctx.breaks with b :: _ -> terminate ctx (I.Jmp b); dead_end ctx | [] -> err line "a break outside a loop")
  | SContinue -> (match ctx.continues with b :: _ -> terminate ctx (I.Jmp b); dead_end ctx | [] -> err line "a continue outside a loop")
  | SReturn None -> terminate ctx (I.Ret (match ctx.sret with Some p -> [ (I.I64, p) ] | None -> [])); dead_end ctx
  | SReturn (Some e) ->
      (if ctx.ret_ty = TVoid then begin ignore (gen ctx e); terminate ctx (I.Ret []) end
       else if is_agg ctx.ret_ty then begin
         match gen ctx e with
         | RMem (a, off), _ -> (
             match ctx.sret, classify ctx.g ctx.ret_ty with
             | Some p, _ -> copy_agg ctx ctx.ret_ty (p, 0) (a, off); terminate ctx (I.Ret [ (I.I64, p) ])
             | None, PRegs pieces ->
                 let ls = leaves_exn ctx ctx.ret_ty in
                 terminate ctx (I.Ret (List.mapi (fun i p -> (piece_ty p, load_piece ctx (a, off) ls i p)) pieces))
             | _ -> err line "a struct result with nowhere to go")
         | _ -> err line "a struct is returned from something that is not one"
       end else begin
         let v, vt = gen_val ctx e in
         terminate ctx (I.Ret [ (reg_ty line ctx.ret_ty, convert ctx line v vt ctx.ret_ty) ])
       end);
      dead_end ctx
  | SGoto l -> jump ctx (label_block ctx l); dead_end ctx
  | SLabel (l, body) ->
      let b = label_block ctx l in
      jump ctx b;
      start ctx b;
      stmt ctx body

and loop_body ctx bb body ~brk ~cont =
  ctx.breaks <- brk.I.bid :: ctx.breaks;
  ctx.continues <- cont.I.bid :: ctx.continues;
  start ctx bb;
  stmt ctx body;
  ctx.breaks <- List.tl ctx.breaks;
  ctx.continues <- List.tl ctx.continues

and decl ctx (d : decl) =
  match d.dstorage with
  | SExtern -> ()
  | SStatic ->
      (* a static local is a global under a name of its own *)
      incr static_count;
      let name = Printf.sprintf "%s.%s.%d" ctx.f.I.name d.dname !static_count in
      Hashtbl.replace ctx.g.vdecls name d;
      need_global ctx.g name;
      ctx.locals <- (d.dname, { laddr = I.G (name, 0); lty = d.dty }) :: ctx.locals
  | SNone ->
      let d = { d with dty = complete_array ctx.g d.dty d.dinit } in
      let size = sizeof ctx.g d.dty in
      let align = max (alignof ctx.g d.dty) (match d.dalign with Some a -> a | None -> 1) in
      let slot = I.A (I.new_slot ctx.f (max 1 size) align, 0) in
      ctx.locals <- (d.dname, { laddr = slot; lty = d.dty }) :: ctx.locals;
      (match d.dinit with Some init -> init_local ctx d.dline (slot, 0) d.dty init | None -> ())

(* ---- functions ---- *)

let lower_func g (fd : Cast.func) : I.func =
  let body = match fd.fn_body with Some b -> b | None -> err fd.fn_line "%s has no body" fd.fn_name in
  let attrs = fn_attrs g fd.fn_name in
  let ret_pass = if fd.fn_ret = TVoid then None else Some (classify g fd.fn_ret) in
  let rets =
    match ret_pass with
    | None -> []
    | Some PScalar -> [ reg_ty fd.fn_line fd.fn_ret ]
    | Some (PRegs pieces) -> List.map piece_ty pieces
    | Some PMem -> [ I.I64 ] in
  let vty = I.vec I.I64 and slots = I.vec { I.ssize = 0; salign = 1 } in
  let proto = { I.name = fd.fn_name; params = []; rets; variadic = fd.fn_variadic; noinline = List.mem ANoinline attrs;
                always_inline = List.mem AAlwaysInline attrs; inline_hint = List.mem AInline attrs; static = fd.fn_static;
                blocks = [||]; nblocks = 0; vty; slots; max_out = 0 } in
  let entry = I.new_block proto in
  let ctx = { g; f = proto; cur = entry; fin = false; locals = []; labels = Hashtbl.create 16; breaks = []; continues = []; cases = [];
              ret_ty = fd.fn_ret; sret = None } in
  let params = ref [] in
  (match ret_pass with
   | Some PMem ->
       let v = I.fresh proto I.I64 in
       params := [ I.PVal (I.I64, v) ];
       ctx.sret <- Some (I.V v)
   | _ -> ());
  List.iter (fun (name, pt) ->
      let line = fd.fn_line in
      let bind addr = if name <> "" then ctx.locals <- (name, { laddr = addr; lty = pt }) :: ctx.locals in
      if is_agg pt then begin
        match classify g pt with
        | PRegs pieces ->
            let vs = List.map (fun p -> (piece_ty p, I.fresh proto (piece_ty p))) pieces in
            params := I.PGroup vs :: !params;
            let slot = new_tmp ctx pt in
            let ls = leaves_exn ctx pt in
            List.iteri (fun i (p, (_, v)) -> store_piece ctx (slot, 0) ls i p (I.V v)) (List.combine pieces vs);
            bind slot
        | _ ->
            let v = I.fresh proto I.I64 in
            params := I.PByval (v, sizeof g pt, max 8 (alignof g pt)) :: !params;
            (match leaves_opt g pt with
             | Some _ ->
                 let slot = new_tmp ctx pt in
                 copy_agg ctx pt (slot, 0) (I.V v, 0);
                 bind slot
             | None -> bind (I.V v))
      end else begin
        let rt = reg_ty line pt in
        let v = I.fresh proto rt in
        params := I.PVal (rt, v) :: !params;
        let slot = new_tmp ctx pt in
        (* a narrow argument is widened again here: the caller need not have *)
        let x = match pt with
          | TInt (1, s) -> emit ctx I.I32 (I.Conv ((if s then I.Sext else I.Zext), I.I8, emit ctx I.I8 (I.Conv (I.Trunc, I.I32, I.V v))))
          | TInt (2, s) -> emit ctx I.I32 (I.Conv ((if s then I.Sext else I.Zext), I.I16, emit ctx I.I16 (I.Conv (I.Trunc, I.I32, I.V v))))
          | _ -> I.V v in
        store ctx line pt (slot, 0) x;
        bind slot
      end) fd.fn_params;
  let f = { proto with I.params = List.rev !params } in
  let ctx = { ctx with f } in
  (* the blocks made so far belong to proto: carry them over *)
  f.I.blocks <- proto.I.blocks; f.I.nblocks <- proto.I.nblocks;
  stmt ctx body;
  if not ctx.fin then
    terminate ctx (I.Ret (match ctx.sret, rets with
        | Some p, _ -> [ (I.I64, p) ]
        | None, rs -> List.map (fun t -> (t, if I.is_float t then I.F 0.0 else I.C 0L)) rs));
  I.iter_blocks f (fun b -> b.I.body <- List.rev b.I.body);
  I.compute_preds f;
  f

(* ---- the unit ---- *)

type program = {
  p_funcs : I.func list;        (* every function main can reach, callees after callers as they were met *)
  p_data : datum list;
}

let lower_unit (u : unit_) : program =
  let g = { structs = u.structs; layouts = Hashtbl.create 64; enums = Hashtbl.create 16; fdecls = Hashtbl.create 256; fattrs = Hashtbl.create 256;
            vdecls = Hashtbl.create 64; funcs = Hashtbl.create 256; forder = []; data = []; strs = Hashtbl.create 64; emitted = Hashtbl.create 64;
            fwork = []; fseen = Hashtbl.create 256; nstr = 0 } in
  List.iter (function
      | GFunc fd ->
          let old = fn_attrs g fd.fn_name in
          Hashtbl.replace g.fattrs fd.fn_name (fd.fn_attrs @ old);
          (match Hashtbl.find_opt g.fdecls fd.fn_name with
           | Some prev when prev.fn_body <> None -> ()
           | _ -> Hashtbl.replace g.fdecls fd.fn_name fd)
      | GVar d -> (
          match Hashtbl.find_opt g.vdecls d.dname with
          | Some prev when prev.dinit <> None -> ()
          | Some prev when prev.dstorage <> SExtern && d.dinit = None -> ()
          | _ -> Hashtbl.replace g.vdecls d.dname d)
      | GEnum consts ->
          let next = ref 0L in
          List.iter (fun (name, v) ->
              (match v with Some e -> next := const_int g e | None -> ());
              Hashtbl.replace g.enums name !next;
              next := Int64.succ !next) consts) u.globals;
  need_func g "main";
  let rec drain () =
    match g.fwork with
    | [] -> ()
    | name :: rest ->
        g.fwork <- rest;
        (match Hashtbl.find_opt g.fdecls name with
         | Some fd when fd.fn_body <> None ->
             let f = lower_func g fd in
             Hashtbl.replace g.funcs name f;
             g.forder <- f :: g.forder
         | _ -> ());
        drain () in
  drain ();
  { p_funcs = List.rev g.forder; p_data = List.rev g.data }
