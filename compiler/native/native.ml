(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* The native backend (section 11.7): from the C of a program to an object file for x86-64 Linux,
   with no C compiler on the way. The runtime is still C, compiled apart and linked in. *)

exception Error of string

type stats = { mutable functions : int; mutable code_bytes : int }

let stats = { functions = 0; code_bytes = 0 }

let dump_ir = ref false

let compile ?(optimize = true) ~(header : string) ~(defines : (string * string) list) ~(file : string) (c_text : string) : string =
  let fail stage m l = raise (Error (Printf.sprintf "native backend, %s: %s (generated C, line %d)" stage m l)) in
  let u =
    try Front.parse ~header ~defines ~file c_text with
    | Cpp.Error (m, l) -> fail "reading" m l
    | Cparse.Error (m, l) -> fail "reading" m l in
  let p = try Lower.lower_unit u with Lower.Error (m, l) -> fail "lowering" m l | Lower.Not_const -> fail "lowering" "a constant was expected" 0 in
  let data_refs = List.concat_map (fun (d : Lower.datum) -> List.map (fun (_, s, _) -> s) d.Lower.d_relocs) p.Lower.p_data in
  (* what data declared const holds, for loads from it *)
  let consts = Hashtbl.create 64 in
  List.iter (fun (d : Lower.datum) -> if d.Lower.d_const then Hashtbl.replace consts d.Lower.d_name d) p.Lower.p_data;
  Opt.const_load := (fun sym off ty ->
      match Hashtbl.find_opt consts sym with
      | None -> None
      | Some d ->
          let size = Ir.size_of ty in
          if off < 0 || off + size > d.Lower.d_size then None
          else begin
            match List.filter (fun (o, _, _) -> o < off + size && off < o + 8) d.Lower.d_relocs with
            | [ (o, s, add) ] when o = off && ty = Ir.I64 -> Some (Ir.G (s, add))
            | _ :: _ -> None
            | [] ->
                let b = d.Lower.d_bytes in
                let zero = Bytes.length b = 0 in
                (match ty with
                 | Ir.I8 -> Some (Ir.C (if zero then 0L else Int64.of_int (Bytes.get_int8 b off)))
                 | Ir.I16 -> Some (Ir.C (if zero then 0L else Int64.of_int (Bytes.get_int16_le b off)))
                 | Ir.I32 -> Some (Ir.C (if zero then 0L else Int64.of_int32 (Bytes.get_int32_le b off)))
                 | Ir.I64 -> Some (Ir.C (if zero then 0L else Bytes.get_int64_le b off))
                 | Ir.F32 -> Some (Ir.F (if zero then 0.0 else Int32.float_of_bits (Bytes.get_int32_le b off)))
                 | Ir.F64 -> Some (Ir.F (if zero then 0.0 else Int64.float_of_bits (Bytes.get_int64_le b off)))
                 | Ir.V128 -> None)
          end);
  let funcs = try Pipeline.optimize ~inline:optimize p.Lower.p_funcs data_refs with Verify.Broken m -> raise (Error ("native backend, verifier: " ^ m)) in
  if !dump_ir then List.iter (Ir.print_func stderr) funcs;
  let defined = Hashtbl.create 256 in
  List.iter (fun (f : Ir.func) -> Hashtbl.replace defined f.Ir.name ()) funcs;
  List.iter (fun (d : Lower.datum) -> Hashtbl.replace defined d.Lower.d_name ()) p.Lower.p_data;
  let local s =
    Hashtbl.mem defined s || (String.length s > 4 && String.sub s 0 4 = "stn_") || (String.length s > 2 && String.sub s 0 2 = ".L") in
  let pool = Isel.new_pool () in
  let text = Buffer.create 65536 in
  let symbols = ref [] and relocs = ref [] in
  List.iter (fun (f : Ir.func) ->
      let m = Isel.select pool local f in
      let m = { m with Isel.code = Coalesce.run f m.Isel.code } in
      let code = Regalloc.run m in
      let bytes, rs = (try X86.assemble code with Failure msg -> raise (Error (Printf.sprintf "native backend, encoding %s: %s" f.Ir.name msg))) in
      while Buffer.length text mod 16 <> 0 do Buffer.add_char text '\x90' done;
      let at = Buffer.length text in
      Buffer.add_bytes text bytes;
      symbols := { Elf.s_name = f.Ir.name; s_section = Elf.Text; s_offset = at; s_size = Bytes.length bytes; s_global = not f.Ir.static; s_func = true } :: !symbols;
      List.iter (fun (r : X86.reloc) -> relocs := (Elf.Text, { r with X86.r_offset = r.X86.r_offset + at }) :: !relocs) rs;
      stats.functions <- stats.functions + 1;
      stats.code_bytes <- stats.code_bytes + Bytes.length bytes) funcs;
  let rodata = Buffer.create 4096 and data = Buffer.create 4096 in
  let bss = ref 0 in
  let place buf align = while Buffer.length buf mod align <> 0 do Buffer.add_char buf '\000' done; Buffer.length buf in
  List.iter (fun (name, bytes, align) ->
      let at = place rodata align in
      Buffer.add_bytes rodata bytes;
      symbols := { Elf.s_name = name; s_section = Elf.Rodata; s_offset = at; s_size = Bytes.length bytes; s_global = false; s_func = false } :: !symbols)
    (List.rev pool.Isel.pdata);
  List.iter (fun (d : Lower.datum) ->
      if d.Lower.d_ro then begin
        let at = place rodata d.Lower.d_align in
        Buffer.add_bytes rodata d.Lower.d_bytes;
        symbols := { Elf.s_name = d.Lower.d_name; s_section = Elf.Rodata; s_offset = at; s_size = d.Lower.d_size; s_global = false; s_func = false } :: !symbols
      end else if Bytes.length d.Lower.d_bytes = 0 then begin
        bss := (!bss + d.Lower.d_align - 1) / d.Lower.d_align * d.Lower.d_align;
        symbols := { Elf.s_name = d.Lower.d_name; s_section = Elf.Bss; s_offset = !bss; s_size = d.Lower.d_size; s_global = false; s_func = false } :: !symbols;
        bss := !bss + max 1 d.Lower.d_size
      end else begin
        let at = place data d.Lower.d_align in
        Buffer.add_bytes data d.Lower.d_bytes;
        symbols := { Elf.s_name = d.Lower.d_name; s_section = Elf.Data; s_offset = at; s_size = d.Lower.d_size; s_global = false; s_func = false } :: !symbols;
        List.iter (fun (off, sym, add) ->
            relocs := (Elf.Data, { X86.r_offset = at + off; r_kind = X86.R_ABS64; r_sym = sym; r_addend = add }) :: !relocs) d.Lower.d_relocs
      end) p.Lower.p_data;
  Elf.write { Elf.text = Buffer.to_bytes text; rodata = Buffer.to_bytes rodata; data = Buffer.to_bytes data; bss_size = !bss;
              symbols = List.rev !symbols; relocs = List.rev !relocs }
