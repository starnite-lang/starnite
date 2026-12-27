(* SPDX-License-Identifier: GPL-3.0-or-later *)

(* A canonical tar packer and a strict reader.

   [pack] writes one fixed form of a file tree, so that equal trees give
   equal bytes.  [unpack] reads archives from anywhere and treats them as
   untrusted: every offset is checked against the input before it is used
   and every failure is an Error. *)

type entry = { path : string; data : string; exec : bool }

(* ---- paths ---- *)

let safe_path p =
  let n = String.length p in
  if n = 0 || n > 4096 then false
  else begin
    let ok = ref true in
    let seg = ref 0 in
    let i = ref 0 in
    (* i = n stands for the end of the last segment. *)
    while !ok && !i <= n do
      if !i = n || String.unsafe_get p !i = '/' then begin
        (* An empty segment covers a leading, a trailing and a doubled
           slash; a final dot covers "." and "..". *)
        if !i = !seg then ok := false
        else begin
          let last = String.unsafe_get p (!i - 1) in
          if last = ' ' || last = '.' then ok := false
        end;
        seg := !i + 1
      end else begin
        let c = Char.code (String.unsafe_get p !i) in
        if c < 0x20 || c = 0x7f || c = 0x5c || c = 0x3a then ok := false
      end;
      incr i
    done;
    !ok
  end

(* ---- header layout (POSIX ustar) ---- *)

let block = 512
let o_name = 0
let o_mode = 100
let o_uid = 108
let o_gid = 116
let o_size = 124
let o_mtime = 136
let o_chksum = 148
let o_type = 156
let o_magic = 257
let o_devmajor = 329
let o_devminor = 337
let o_prefix = 345
let name_len = 100
let prefix_len = 155

(* The largest size 11 octal digits can hold. *)
let max_file = 0o77777777777

let pad_of size = (block - (size land (block - 1))) land (block - 1)

(* ---- pack ---- *)

(* Where to cut a path longer than the name field: the last slash that
   leaves a prefix of at most 155 bytes.  That gives the shortest possible
   name, so if this cut does not fit, none does. *)
let split_point path =
  let n = String.length path in
  let i = ref (min (n - 1) prefix_len) in
  while !i > 0 && String.unsafe_get path !i <> '/' do decr i done;
  if !i > 0 && n - !i - 1 <= name_len then Some !i else None

(* [digits] octal digits of [v] at [off], most significant first. *)
let put_octal buf off digits v =
  let v = ref v in
  for i = digits - 1 downto 0 do
    Bytes.set buf (off + i) (Char.chr (0x30 + (!v land 7)));
    v := !v lsr 3
  done

let write_header buf off e cut =
  Bytes.fill buf off block '\000';
  let n = String.length e.path in
  (match cut with
   | None -> Bytes.blit_string e.path 0 buf (off + o_name) n
   | Some i ->
     Bytes.blit_string e.path 0 buf (off + o_prefix) i;
     Bytes.blit_string e.path (i + 1) buf (off + o_name) (n - i - 1));
  (* Each number is octal digits and a NUL.  The device fields are filled
     the way GNU tar fills them for a plain file. *)
  put_octal buf (off + o_mode) 7 (if e.exec then 0o755 else 0o644);
  put_octal buf (off + o_uid) 7 0;
  put_octal buf (off + o_gid) 7 0;
  put_octal buf (off + o_size) 11 (String.length e.data);
  put_octal buf (off + o_mtime) 11 0;
  Bytes.set buf (off + o_type) '0';
  Bytes.blit_string "ustar\00000" 0 buf (off + o_magic) 8;
  put_octal buf (off + o_devmajor) 7 0;
  put_octal buf (off + o_devminor) 7 0;
  (* The checksum is the sum of the header bytes with its own field read
     as eight spaces; it is stored as six digits, a NUL and a space. *)
  Bytes.fill buf (off + o_chksum) 8 ' ';
  let sum = ref 0 in
  for i = off to off + block - 1 do
    sum := !sum + Char.code (Bytes.unsafe_get buf i)
  done;
  put_octal buf (off + o_chksum) 6 !sum;
  Bytes.set buf (off + o_chksum + 6) '\000'

let pack entries =
  let arr = Array.of_list entries in
  Array.stable_sort (fun a b -> String.compare a.path b.path) arr;
  let n = Array.length arr in
  let cuts = Array.make n None in
  let err = ref None in
  let total = ref (2 * block) in
  let i = ref 0 in
  while !err = None && !i < n do
    let e = arr.(!i) in
    let fail what = err := Some (Printf.sprintf "tar: %s: %S" what e.path) in
    if not (safe_path e.path) then fail "unsafe path"
    else if !i > 0 && String.equal arr.(!i - 1).path e.path then fail "duplicate path"
    else if String.length e.data > max_file then fail "file too large for ustar"
    else begin
      if String.length e.path > name_len then begin
        match split_point e.path with
        | None -> fail "path does not fit a ustar header"
        | cut -> cuts.(!i) <- cut
      end;
      let size = String.length e.data in
      total := !total + block + size + pad_of size
    end;
    incr i
  done;
  match !err with
  | Some msg -> Error msg
  | None ->
    let buf = Bytes.create !total in
    let off = ref 0 in
    for i = 0 to n - 1 do
      let e = arr.(i) in
      let size = String.length e.data in
      write_header buf !off e cuts.(i);
      Bytes.blit_string e.data 0 buf (!off + block) size;
      Bytes.fill buf (!off + block + size) (pad_of size) '\000';
      off := !off + block + size + pad_of size
    done;
    (* two empty blocks end the archive *)
    Bytes.fill buf !off (2 * block) '\000';
    Ok (Bytes.unsafe_to_string buf)

(* ---- unpack ---- *)

exception Bad of string

let bad fmt = Printf.ksprintf (fun m -> raise (Bad m)) fmt

(* Whether s.[off .. off+len-1] is all zero bytes.  The caller has checked
   the range. *)
let all_zero s off len =
  let i = ref off in
  let stop = off + len in
  let ok = ref true in
  while !ok && !i + 8 <= stop do
    if String.get_int64_ne s !i <> 0L then ok := false;
    i := !i + 8
  done;
  while !ok && !i < stop do
    if String.unsafe_get s !i <> '\000' then ok := false;
    incr i
  done;
  !ok

(* The text of a header field: up to its first NUL. *)
let field s off len =
  let stop = off + len in
  let i = ref off in
  while !i < stop && s.[!i] <> '\000' do incr i done;
  String.sub s off (!i - off)

(* A number field: octal digits between optional spaces, ended by a space,
   a NUL or the end of the field; or, with the top bit of the first byte
   set, the base-256 form GNU tar uses for values that do not fit. *)
let number s off len what =
  let stop = off + len in
  if Char.code s.[off] land 0x80 <> 0 then begin
    if Char.code s.[off] land 0x40 <> 0 then bad "negative %s" what;
    let v = ref (Char.code s.[off] land 0x3f) in
    for i = off + 1 to stop - 1 do
      if !v > max_int lsr 8 then bad "%s out of range" what;
      v := (!v lsl 8) lor Char.code s.[i]
    done;
    !v
  end else begin
    let i = ref off in
    while !i < stop && s.[!i] = ' ' do incr i done;
    let v = ref 0 in
    let more = ref true in
    while !more && !i < stop do
      let c = s.[!i] in
      if c >= '0' && c <= '7' then begin
        (* 12 octal digits are 36 bits, far from overflow *)
        v := (!v lsl 3) lor (Char.code c - 0x30);
        incr i
      end
      else if c = ' ' || c = '\000' then more := false
      else bad "bad digit in %s" what
    done;
    !v
  end

let type_name = function
  | '1' -> "a hard link"
  | '2' -> "a symbolic link"
  | '3' -> "a character device"
  | '4' -> "a block device"
  | '6' -> "a fifo"
  | '7' -> "a contiguous file"
  | 'x' | 'g' | 'X' -> "a pax extended header"
  | 'L' | 'K' -> "a GNU long name header"
  | 'S' -> "a sparse file"
  | 'D' | 'M' | 'N' | 'V' -> "a GNU extension entry"
  | c -> Printf.sprintf "of unsupported type %C" c

let unpack_exn max_size max_entries s =
  let n = String.length s in
  let rec go off count total acc =
    if n - off < block then bad "truncated archive: no end marker"
    else if all_zero s off block then begin
      (* The end marker is two empty blocks; anything after the first must
         be empty too (tar pads archives with more of them). *)
      if n - off < 2 * block then bad "truncated end marker";
      if (n - off) land (block - 1) <> 0 then bad "archive size is not a multiple of 512";
      if not (all_zero s (off + block) (n - off - block)) then bad "data after the end marker";
      acc
    end else begin
      if count >= max_entries then bad "more than %d entries" max_entries;
      (* The stored checksum; old tars summed the bytes as signed chars. *)
      let want = number s (off + o_chksum) 8 "checksum" in
      let usum = ref 0 and ssum = ref 0 in
      for i = off to off + block - 1 do
        let c = Char.code (String.unsafe_get s i) in
        usum := !usum + c;
        ssum := !ssum + (if c >= 128 then c - 256 else c)
      done;
      for i = off + o_chksum to off + o_chksum + 7 do
        let c = Char.code (String.unsafe_get s i) in
        usum := !usum - c + 32;
        ssum := !ssum - (if c >= 128 then c - 256 else c) + 32
      done;
      if want <> !usum && want <> !ssum then bad "bad header checksum at offset %d" off;
      let name = field s (off + o_name) name_len in
      (* Only POSIX ustar headers have a prefix field; GNU headers keep
         other things there. *)
      let posix = String.sub s (off + o_magic) 6 = "ustar\000" in
      let prefix = if posix then field s (off + o_prefix) prefix_len else "" in
      let path = if prefix = "" then name else prefix ^ "/" ^ name in
      let size = number s (off + o_size) 12 "size" in
      let typ = s.[off + o_type] in
      match typ with
      | '0' | '\000' ->
        if not (safe_path path) then bad "unsafe path: %S" path;
        let mode = number s (off + o_mode) 8 "mode" in
        (* Compare against what is left, not the other way round: [size]
           is as large as the header says. *)
        if size > max_size - total then bad "contents are larger than max_size";
        let body = off + block in
        if size > n - body || pad_of size > n - body - size then
          bad "truncated archive: %S is cut short" path;
        let e = { path; data = String.sub s body size; exec = mode land 0o100 <> 0 } in
        go (body + size + pad_of size) (count + 1) (total + size) (e :: acc)
      | '5' ->
        let l = String.length path in
        let dir = if l > 0 && path.[l - 1] = '/' then String.sub path 0 (l - 1) else path in
        if not (safe_path dir) then bad "unsafe path: %S" path;
        if size <> 0 then bad "directory with contents: %S" path;
        go (off + block) (count + 1) total acc
      | c -> bad "%S is %s" path (type_name c)
    end
  in
  let entries = go 0 0 0 [] in
  let sorted = List.stable_sort (fun a b -> String.compare a.path b.path) entries in
  let rec check = function
    | a :: (b :: _ as rest) ->
      if String.equal a.path b.path then bad "duplicate path: %S" a.path;
      check rest
    | _ -> ()
  in
  check sorted;
  sorted

let unpack ?(max_size = 256 * 1024 * 1024) ?(max_entries = 100000) s =
  match unpack_exn (max 0 max_size) max_entries s with
  | entries -> Ok entries
  | exception Bad msg -> Error ("tar: " ^ msg)
  | exception Out_of_memory -> Error "tar: out of memory"
  (* Every offset above is checked on purpose.  Should one have been
     missed, the bounds check turns it into this, not a crash. *)
  | exception Invalid_argument msg -> Error ("tar: internal error: " ^ msg)

let is_canonical s =
  match unpack ~max_size:max_int ~max_entries:max_int s with
  | Error _ -> false
  | Ok entries -> (
    match pack entries with
    | Ok p -> String.equal p s
    | Error _ -> false)
