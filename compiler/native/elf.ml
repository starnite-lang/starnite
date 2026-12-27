(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Relocatable object files for x86-64 Linux (ELF64), as section 11.7 step 1 asks. *)

type section = Text | Rodata | Data | Bss

type symbol = {
  s_name : string;
  s_section : section;
  s_offset : int;
  s_size : int;
  s_global : bool;
  s_func : bool;
}

type obj = {
  text : Bytes.t;
  rodata : Bytes.t;
  data : Bytes.t;
  bss_size : int;
  symbols : symbol list;                                (* the symbols defined here *)
  relocs : (section * X86.reloc) list;                  (* a symbol not defined here is left for the linker *)
}

(* The bytes of the .o file. The sizes of all its parts are known before any is written, so
   everything goes straight to its place in one block of memory the size of the file. *)
let write (o : obj) : string =
  (* number the symbols: the local ones, the global ones, then those someone else defines *)
  let index = Hashtbl.create (List.length o.symbols + 64) in
  let nsym = ref 1 and strsize = ref 1 in
  let number name =
    Hashtbl.add index name !nsym;
    incr nsym;
    strsize := !strsize + String.length name + 1 in
  let define global =
    List.iter (fun s ->
        if s.s_global = global then begin
          if Hashtbl.mem index s.s_name then failwith ("elf: the symbol " ^ s.s_name ^ " is defined twice");
          number s.s_name
        end) o.symbols in
  define false;
  let first_global = !nsym in
  define true;
  let nrel = Array.make 3 0 and undefined = ref [] in
  let rsym = Array.make (List.length o.relocs) 0 in          (* the symbol of each relocation *)
  List.iteri (fun k (sec, (r : X86.reloc)) ->
      let s = match sec with Text -> 0 | Rodata -> 1 | Data -> 2 | Bss -> failwith "elf: a relocation in .bss" in
      nrel.(s) <- nrel.(s) + 1;
      rsym.(k) <-
        (try Hashtbl.find index r.r_sym
         with Not_found -> undefined := r.r_sym :: !undefined; number r.r_sym; !nsym - 1)) o.relocs;
  (* the sections: name, type, flags, size, link, info, alignment, entry size *)
  let sections =
    [ "", 0, 0, 0, 0, 0, 0, 0;
      ".text", 1, 6, Bytes.length o.text, 0, 0, 64, 0;
      ".rodata", 1, 2, Bytes.length o.rodata, 0, 0, 16, 0;
      ".data", 1, 3, Bytes.length o.data, 0, 0, 16, 0;
      ".bss", 8, 3, o.bss_size, 0, 0, 16, 0;
      ".note.GNU-stack", 1, 0, 0, 0, 0, 1, 0;                 (* its presence keeps the stack non-executable *)
      ".symtab", 2, 0, 24 * !nsym, 7, first_global, 8, 24;
      ".strtab", 3, 0, !strsize, 0, 0, 1, 0 ]
    @ List.concat (List.mapi (fun i name ->
        if nrel.(i) = 0 then [] else [ name, 4, 0x40, 24 * nrel.(i), 6, i + 1, 8, 24 ])
        [ ".rela.text"; ".rela.rodata"; ".rela.data" ]) in
  let names = List.fold_left (fun n (name, _, _, _, _, _, _, _) -> n + String.length name + 1) 10 sections in
  let sections = Array.of_list (sections @ [ ".shstrtab", 3, 0, names, 0, 0, 1, 0 ]) in
  let shnum = Array.length sections in
  let up v a = if a <= 1 then v else (v + a - 1) / a * a in
  let end_ = ref 64 in
  let offs = Array.map (fun (_, ty, _, size, _, _, align, _) ->
      let at = up !end_ align in
      end_ := if ty = 8 then at else at + size;
      at) sections in
  let shoff = up !end_ 8 in
  let out = Bytes.make (shoff + 64 * shnum) '\000' in
  let u16 at v = Bytes.set_uint16_le out at v
  and u32 at v = Bytes.set_int32_le out at (Int32.of_int v)
  and u64 at v = Bytes.set_int64_le out at (Int64.of_int v) in
  Bytes.blit_string "\x7FELF\x02\x01\x01" 0 out 0 7;         (* 64 bits, little-endian, version 1 *)
  u16 16 1 (* ET_REL *); u16 18 62 (* EM_X86_64 *); u32 20 1; u64 40 shoff;
  u16 52 64; u16 58 64; u16 60 shnum; u16 62 (shnum - 1);
  Bytes.blit o.text 0 out offs.(1) (Bytes.length o.text);
  Bytes.blit o.rodata 0 out offs.(2) (Bytes.length o.rodata);
  Bytes.blit o.data 0 out offs.(3) (Bytes.length o.data);
  (* the symbols, in the order they were numbered in *)
  let k = ref 1 and sp = ref 1 in
  let symbol name info shndx value size =
    let at = offs.(6) + 24 * !k in
    u32 at !sp; Bytes.set_uint8 out (at + 4) info; u16 (at + 6) shndx; u64 (at + 8) value; u64 (at + 16) size;
    Bytes.blit_string name 0 out (offs.(7) + !sp) (String.length name);
    sp := !sp + String.length name + 1;
    incr k in
  let defined global =
    List.iter (fun s ->
        if s.s_global = global then
          symbol s.s_name ((if global then 0x10 else 0) lor (if s.s_func then 2 else 1))
            (match s.s_section with Text -> 1 | Rodata -> 2 | Data -> 3 | Bss -> 4) s.s_offset s.s_size) o.symbols in
  defined false;
  defined true;
  List.iter (fun name -> symbol name 0x10 0 0 0) (List.rev !undefined);
  (* the relocations *)
  let at = Array.make 3 0 and next = ref 8 in
  for s = 0 to 2 do if nrel.(s) > 0 then (at.(s) <- offs.(!next); incr next) done;
  List.iteri (fun k (sec, (r : X86.reloc)) ->
      let s = match sec with Text -> 0 | Rodata -> 1 | Data | Bss -> 2 in
      let a = at.(s) in
      u64 a r.r_offset;
      u32 (a + 8) (match r.r_kind with R_ABS64 -> 1 | R_PC32 -> 2 | R_PLT32 -> 4 | R_GOTPCRELX -> 42);
      u32 (a + 12) rsym.(k);
      u64 (a + 16) r.r_addend;
      at.(s) <- a + 24) o.relocs;
  (* the section names and the section headers *)
  let np = ref 0 in
  Array.iteri (fun i (name, ty, flags, size, link, info, align, entsize) ->
      let h = shoff + 64 * i in
      Bytes.blit_string name 0 out (offs.(shnum - 1) + !np) (String.length name);
      u32 h !np; u32 (h + 4) ty; u64 (h + 8) flags; u64 (h + 24) (if ty = 0 then 0 else offs.(i)); u64 (h + 32) size;
      u32 (h + 40) link; u32 (h + 44) info; u64 (h + 48) align; u64 (h + 56) entsize;
      np := !np + String.length name + 1) sections;
  Bytes.unsafe_to_string out
