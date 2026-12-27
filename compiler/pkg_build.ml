(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Packages in a build (section 3.8): the lock file of a manifest, where the source of each
   locked package is, what an import that names a package leads to, and the checks a build
   makes of its dependencies. The files, versions and resolution themselves are in pkg/. *)

open Stnpkg

let locked = ref false
let offline = ref false
let quiet = ref false

let note fmt = Printf.ksprintf (fun m -> if not !quiet then prerr_endline m) fmt

let warn ?(notes = []) code fmt =
  Printf.ksprintf (fun msg -> prerr_string (Diag.to_text { Diag.code; msg; file = ""; line = 0; notes; help = None })) fmt

(* ---------- who and when ---------- *)

(* the name an approval or an upload is recorded under: --as, or the version-control identity *)
let as_name : string option ref = ref None

let who () : string =
  match !as_name with
  | Some n -> n
  | None -> (
      match Fsutil.capture [ "git"; "config"; "user.name" ] with
      | 0, out when String.trim out <> "" -> String.trim out
      | _ -> (match Sys.getenv_opt "USER" with Some u when u <> "" -> u | _ -> "unknown"))

(* today, or the day SOURCE_DATE_EPOCH names, so that a build that sets it writes the same files *)
let today () : string =
  let t = match Option.bind (Sys.getenv_opt "SOURCE_DATE_EPOCH") float_of_string_opt with Some t -> t | None -> Unix.time () in
  let tm = Unix.gmtime t in
  Printf.sprintf "%04d-%02d-%02d" (tm.Unix.tm_year + 1900) (tm.Unix.tm_mon + 1) tm.Unix.tm_mday

(* ---------- registries ---------- *)

let config_registries : (string * string) list Lazy.t =
  lazy
    (let file =
       match Sys.getenv_opt "STARNITE_CONFIG" with
       | Some f when f <> "" -> Some f
       | _ -> (
           match Sys.getenv_opt "XDG_CONFIG_HOME", Sys.getenv_opt "HOME" with
           | Some d, _ when d <> "" -> Some (Filename.concat d "starnite/config.toml")
           | _, Some h when h <> "" -> Some (Filename.concat h ".config/starnite/config.toml")
           | _ -> None) in
     match file with
     | Some f when Sys.file_exists f -> (
         match Toml.parse (Fsutil.read_file f) with
         | t -> (match Toml.get t "registries" with
             | Some (Toml.Table r) -> List.filter_map (fun (k, v, _) -> match v with Toml.String s -> Some (k, s) | _ -> None) r
             | _ -> [])
         | exception Toml.Error (line, m) -> Diag.fail ~file:f ~line "E1100" "%s" m)
     | _ -> [])

(* Where the registry of a name is: the manifest's [registries], then STARNITE_REGISTRY for the
   default one, then the user's configuration. The default registry of the specification is
   starnite.dev, which is not there to be read yet, so a default has to be named. *)
let registry_location (m : Manifest.t) (name : string) : string =
  let relative_to dir loc = if Filename.is_relative loc && not (String.contains loc ':') then Filename.concat dir loc else loc in
  match List.assoc_opt name m.registries with
  | Some loc -> relative_to m.dir loc
  | None -> (
      match (if name = "default" then Sys.getenv_opt "STARNITE_REGISTRY" else None) with
      | Some loc when loc <> "" -> loc
      | _ -> (
          match List.assoc_opt name (Lazy.force config_registries) with
          | Some loc -> loc
          | None ->
              Diag.fail "E1115" "no registry is known by the name '%s'" name
                ~help:(Printf.sprintf "name its directory under [registries] in starnite.toml: %s = \"path/to/registry\"%s" name
                         (if name = "default" then ", or in STARNITE_REGISTRY" else ""))))

let open_registries : (string, Registry.t) Hashtbl.t = Hashtbl.create 4

let registry (m : Manifest.t) (name : string) : Registry.t =
  let loc = registry_location m name in
  match Hashtbl.find_opt open_registries loc with
  | Some r -> r
  | None -> let r = Registry.open_ ~name loc in Hashtbl.replace open_registries loc r; r

(* ---------- paths ---------- *)

let split_path p = List.filter (fun s -> s <> "" && s <> ".") (String.split_on_char '/' p)

(* [target] as written from [from]; both are absolute *)
let relative_path ~(from : string) (target : string) : string =
  let rec strip a b = match a, b with x :: a', y :: b' when x = y -> strip a' b' | _ -> (a, b) in
  let up, down = strip (split_path from) (split_path target) in
  match List.map (fun _ -> "..") up @ down with [] -> "." | l -> String.concat "/" l

let absolute dir p = if Filename.is_relative p then Filename.concat dir p else p

(* ---------- the provider of a resolution ---------- *)

let read_dep_manifest ~what dir : Manifest.t =
  let file = Filename.concat dir Manifest.file_name in
  if not (Sys.file_exists file) then Diag.fail "E1107" "%s has no %s" what Manifest.file_name;
  let m = Manifest.read file in
  (match m.grants with
   | Some (_, line) -> Diag.fail ~file ~line "E1120" "[grants] is for the manifest of an application; '%s' is used as a library here" m.name
   | None -> ());
  m

(* the checkouts of the git dependencies met so far *)
let git_dirs : (string, unit) Hashtbl.t = Hashtbl.create 4

let provider (root : Manifest.t) : Resolve.provider =
  { Resolve.versions = (fun reg name -> Registry.index (registry root reg) name);
    local = (fun src ~base name ->
        match src with
        | Manifest.Path p ->
            if base = "" then Diag.fail "E1107" "a package of a registry requires %s by a path" name;
            (* The manifest of a git dependency is someone else's: a path in it could name any
               directory of this machine, and what it named would be compiled into the build. *)
            if Hashtbl.mem git_dirs base then
              Diag.fail "E1107" "a git dependency requires %s by the path %s; it may depend on registry packages and on other git dependencies" name p;
            let dir = Fsutil.canonical (absolute base p) in
            if not (Fsutil.is_dir dir) then Diag.fail "E1107" "the dependency '%s' is at %s, which is not a directory" name (absolute base p);
            { Resolve.lmanifest = read_dep_manifest ~what:(Printf.sprintf "the dependency '%s' at %s" name dir) dir; ldir = dir; lchecksum = "" }
        | Manifest.Git (url, rev) ->
            let dir = Fsutil.canonical (Store.git_checkout ~offline:!offline url rev) in
            Hashtbl.replace git_dirs dir ();
            (* a link in a checkout can lead anywhere, and reading the manifest would follow it *)
            (match Fsutil.kind_of (Filename.concat dir Manifest.file_name) with
             | Fsutil.File _ -> ()
             | _ -> Diag.fail "E1107" "the commit %s of %s has no %s that is a file of its own" rev url Manifest.file_name);
            let m = read_dep_manifest ~what:(Printf.sprintf "the commit %s of %s" rev url) dir in
            { Resolve.lmanifest = m; ldir = dir; lchecksum = snd (Store.pack_tree dir) }
        | Manifest.Registry _ -> assert false) }

(* ---------- a workspace: the locked packages and where each one is ---------- *)

(* a locked package, and its directory once something of it was asked for: the source of a
   package that a build never imports, as a dev-dependency is to a build, is never fetched *)
type located = { entry : Lockfile.entry; mutable dir : string option }

type workspace = {
  root : Manifest.t;
  root_dir : string;                          (* canonical *)
  lock : Lockfile.t;
  pkgs : (string, located) Hashtbl.t;         (* by name: one version of a name in a build, for now *)
}

let vendor_dir (root : Manifest.t) = Filename.concat root.dir "vendor"
let vendored (root : Manifest.t) (e : Lockfile.entry) = Filename.concat (vendor_dir root) (Printf.sprintf "%s-%s" e.name (Semver.to_string e.version))

let lock_path (root : Manifest.t) = Filename.concat root.dir Lockfile.file_name

(* the directory the source of a locked package is in, fetched when it has to be *)
let locate (root : Manifest.t) (e : Lockfile.entry) : string =
  let what = Printf.sprintf "%s %s" e.name (Semver.to_string e.version) in
  match e.source with
  | Manifest.Path p -> Fsutil.canonical (absolute root.dir p)
  | _ when Fsutil.is_dir (vendor_dir root) ->
      (* with vendor/ a build reads only that (section 3.8.3) *)
      let d = vendored root e in
      if not (Fsutil.is_dir d) then Diag.fail "E1106" "%s is not in vendor/" what ~help:"run `starnite vendor` to copy it there, or remove vendor/";
      Fsutil.canonical d
  | Manifest.Registry reg ->
      let dir = Store.src_dir e.name e.version e.checksum in
      Fsutil.canonical (if Sys.file_exists dir then dir else Store.fetch ~offline:!offline (registry root reg) e.name e.version e.checksum)
  | Manifest.Git (url, rev) ->
      let fresh = not (Sys.file_exists (Store.git_dir url rev)) in
      let dir = Store.git_checkout ~offline:!offline url rev in
      if fresh && snd (Store.pack_tree dir) <> e.checksum then begin
        Fsutil.rm_rf dir;
        Diag.fail "E1104" "the commit %s of %s does not match the checksum of %s in starnite.lock" rev url what
      end;
      Fsutil.canonical dir

let workspace (root : Manifest.t) (lock : Lockfile.t) : workspace =
  let pkgs = Hashtbl.create 16 in
  List.iter (fun (e : Lockfile.entry) ->
      (match Hashtbl.find_opt pkgs e.name with
       | Some (o : located) ->
           (* the resolver and the lock keep two major versions apart; the checker, which names a
              module by its path, cannot yet (section 3.8.2, rule 2, and E1101) *)
           raise (Syntax.Unsupported (Printf.sprintf "two versions of the package %s in one build: %s and %s" e.name
                                        (Semver.to_string o.entry.version) (Semver.to_string e.version), Syntax.noloc))
       | None -> ());
      Hashtbl.replace pkgs e.name { entry = e; dir = None }) lock.packages;
  { root; root_dir = Fsutil.canonical root.dir; lock; pkgs }

let dir_of (ws : workspace) (l : located) : string =
  match l.dir with
  | Some d -> d
  | None -> let d = locate ws.root l.entry in l.dir <- Some d; d

(* have the source of every package in place *)
let locate_all (ws : workspace) = Hashtbl.iter (fun _ l -> ignore (dir_of ws l)) ws.pkgs

(* ---------- imports (sections 3.5 and 3.8.1) ---------- *)

let program_dirs = [ "tests"; "bench"; "examples" ]

let module_file dir (name : string) (rest : string list) =
  Filename.concat dir (match rest with [] -> name ^ ".stn" | _ -> String.concat "/" rest ^ ".stn")

(* Inside a package, `import json.value` is value.stn of the dependency json, `import json` is
   its json.stn, and a module of the package itself is named the same way, by the package's
   name. The root package may also import a file next to the one being compiled, as a program
   without a manifest does; a dependency may not, since "next to" is not its own directory. *)
let install_imports ?(strict = false) ?entry_dir (ws : workspace) ~(with_dev : bool) =
  (* the directories of the packages asked for so far: a file can only be in one of those *)
  let by_dir : (string * located) list ref = ref [] in
  let seen_files : (string, string) Hashtbl.t = Hashtbl.create 32 in
  let dirs_seen : (string, located option) Hashtbl.t = Hashtbl.create 32 in
  let package_of (file : string) : located option =
    let d = Filename.dirname file in
    match Hashtbl.find_opt dirs_seen d with
    | Some r -> r
    | None ->
        let c = Fsutil.canonical d ^ "/" in
        (* the longest directory, so that a package kept inside another is found as itself *)
        let r = List.fold_left (fun best (pd, l) ->
            if String.length c >= String.length pd && String.sub c 0 (String.length pd) = pd
               && (match best with Some (bd, _) -> String.length pd > String.length bd | None -> true)
            then Some (pd, l) else best) None !by_dir in
        let r = Option.map snd r in
        Hashtbl.replace dirs_seen d r;
        r in
  let dev_names = List.map (fun (d : Manifest.dep) -> d.name) ws.root.dev_deps in
  let root_deps = List.map (fun (d : Manifest.dep) -> d.name) ws.root.deps @ (if with_dev then dev_names else []) in
  let pkg_dir (l : located) =
    match l.dir with
    | Some d -> d
    | None ->
        let d = dir_of ws l in
        by_dir := (d ^ "/", l) :: !by_dir;
        (* a directory looked up before this package was known may be inside it *)
        Hashtbl.reset dirs_seen;
        d in
  let dep_dir name = match Hashtbl.find_opt ws.pkgs name with
    | Some l -> pkg_dir l
    | None -> Diag.fail "E1103" "%s is not in starnite.lock" name ~help:"run `starnite update`" in
  (* packages already in place: the package whose own modules are being checked is one *)
  Hashtbl.iter (fun _ (l : located) -> match l.dir with Some d -> by_dir := (d ^ "/", l) :: !by_dir | None -> ()) ws.pkgs;
  let found path file =
    let key = String.concat "." path in
    let canon = Fsutil.canonical file in
    (match Hashtbl.find_opt seen_files canon with
     | Some other when other <> key ->
         fun l -> raise (Syntax.Error ("E0101", l, Printf.sprintf "'%s' and '%s' are the same file, %s; import it by one name, so that it is one module" other key file))
     | _ -> Hashtbl.replace seen_files canon key; fun _ -> ());
  in
  (* A module of a dependency is a file of its own tree. A git checkout can hold a link that
     leads anywhere, and a link is followed when a file is read: such a module is refused. *)
  let inside (dir : string) (file : string) l : string =
    if Sys.file_exists file then begin
      let c = Fsutil.canonical file and d = dir ^ "/" in
      if not (String.length c > String.length d && String.sub c 0 (String.length d) = d) then
        raise (Syntax.Error ("E0101", l, Printf.sprintf "the module %s is a link that leads out of its package, to %s" file c))
    end;
    file in
  (* The tests, benchmarks and examples of a package are programs of its own, left out of what
     it exports (its summary and the semantic-versioning check): another package cannot import them. *)
  let not_a_program (pkg : string) (rest : string list) l =
    match rest with
    | d :: _ when List.mem d program_dirs ->
        raise (Syntax.Error ("E0101", l, Printf.sprintf "%s.%s is one of the programs of the package %s, not a module of it" pkg (String.concat "." rest) pkg))
    | _ -> () in
  Loader.package_import := (fun ~from path l ->
      match path with
      | [] -> None
      | first :: rest -> (
          let err fmt = Printf.ksprintf (fun m -> raise (Syntax.Error ("E0101", l, m))) fmt in
          match package_of from with
          | Some p ->
              (* a module of a dependency: its own package, or one that package depends on *)
              let own = p.entry.name in
              if first = own then (let f = inside (pkg_dir p) (module_file (pkg_dir p) own rest) l in found path f l; Some f)
              else if List.mem_assoc first p.entry.deps then (not_a_program first rest l; let f = inside (dep_dir first) (module_file (dep_dir first) first rest) l in found path f l; Some f)
              else err "'%s' is neither a module of %s (written %s.%s) nor a package it depends on" first own own first
          | None ->
              if first = ws.root.name && (rest <> [] || strict) then (let f = module_file ws.root_dir first rest in found path f l; Some f)
              else if List.mem first root_deps then (not_a_program first rest l; let f = inside (dep_dir first) (module_file (dep_dir first) first rest) l in found path f l; Some f)
              else if List.mem first dev_names then err "'%s' is a dev-dependency: only tests and benchmarks can import it" first
              (* a package that is being published is checked as the dependency it will be *)
              else if strict then err "'%s' is neither a module of %s (written %s.%s) nor a package it depends on" first ws.root.name ws.root.name first
              else begin
                (* looked up next to the program, by the loader; noted here so that the same
                   file under the package's name is seen to be the same module *)
                (match entry_dir with Some d -> found path (Filename.concat d (String.concat "/" path ^ ".stn")) l | None -> ());
                None
              end))

(* ---------- what a package exports and can do ---------- *)

(* the modules of the package in [dir], as import paths: every source file except the ones that
   are programs of their own (tests, benchmarks, examples) *)
let modules_of ?(programs = false) ~(name : string) (dir : string) : string list list =
  let ident s = s <> "" && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_') s in
  let files = Fsutil.walk dir ~keep:(fun rel ~dir ->
      if dir then Store.packaged rel ~dir && (programs || not (List.mem rel program_dirs)) && ident (Filename.basename rel)
      else Filename.extension rel = ".stn" && ident (Filename.remove_extension (Filename.basename rel))) in
  List.map (fun (rel, _) ->
      let parts = String.split_on_char '/' (Filename.remove_extension rel) in
      if parts = [ name ] then [ name ] else name :: parts) files

let load_prelude () =
  Parser.allow_bodiless := true;
  let p = Parser.parse_file "<prelude>" Runtime_src.prelude in
  Parser.allow_bodiless := false;
  p

(* Check every module of a package together, as a program whose only file imports them all. The
   file is not written anywhere: it is the place the imports are looked up from. *)
let check_package ?(programs = false) ~(name : string) (dir : string) : Types.tprog * (string * Syntax.file) list =
  let mods = modules_of ~programs ~name dir in
  let src = String.concat "" (List.mapi (fun i p -> Printf.sprintf "import %s as m%d\n" (String.concat "." p) i) mods) in
  let entry = Filename.concat dir "package__.stn" in
  let user = Parser.parse_file entry src in
  let imported = Loader.load ~entry user in
  (Typecheck.check_program (load_prelude ()) imported user, imported)

let in_package (name : string) (m : string) =
  m = name || (String.length m > String.length name && String.sub m 0 (String.length name + 1) = name ^ ".")

(* does a value of this type hold a function that performs io? A function that hands one back
   gives its caller the means to do what it does not do itself. *)
let rec holds_io (t : Types.ty) : bool =
  match Types.repr t with
  | Types.TFn f -> f.feff.io || holds_io f.fret
  | Types.TArray t -> holds_io t
  | Types.TTuple ts | Types.TNamed (_, ts) | Types.TAny (_, ts) | Types.TErr ts -> List.exists holds_io ts
  | _ -> false

let fn_effects (sg : Types.fsig) : string list = if sg.seff.io || holds_io sg.sret then [ "io" ] else []

(* the methods of impls, by their global names: reached through a trait or a method call
   whether or not anything is marked exported *)
let impl_methods (prog : Types.tprog) : (string, string) Hashtbl.t =
  let t = Hashtbl.create 64 in
  List.iter (fun (i : Types.impl_info) ->
      let ty = String.concat "" (String.split_on_char ' ' (Types.show_ty i.ifor_)) in
      List.iter (fun (m, u) -> Hashtbl.replace t u (ty ^ "." ^ m)) i.imethods_) prog.impls;
  t

(* the name a function goes by in a summary: module.name, or for a method of an impl the type
   it is for and the method, under the module the impl is in *)
let fn_label (methods : (string, string) Hashtbl.t) (u : string) (sg : Types.fsig) : string =
  match Hashtbl.find_opt methods u with
  | Some m ->
      let pre = sg.smodule ^ "." in
      if String.length m > String.length pre && String.sub m 0 (String.length pre) = pre then m else pre ^ m
  | None -> sg.smodule ^ "." ^ sg.sdisplay

(* the functions a call can reach: the one it names, or, through a trait, the method of every
   impl of that trait, since which one runs is settled by the value *)
let callees (prog : Types.tprog) : Types.texpr -> string list =
  let by_trait = Hashtbl.create 64 in
  List.iter (fun (i : Types.impl_info) -> List.iter (fun (m, u) -> Hashtbl.add by_trait (i.itrait_, m) u) i.imethods_) prog.impls;
  fun (x : Types.texpr) ->
    match x.e with
    | Types.XCall (Types.CFn (u, _), _, _) | Types.XFnRef (u, _) -> [ u ]
    | Types.XCall (Types.CTrait (tr, _, m, _, _), _, _) -> Hashtbl.find_all by_trait (tr, m)
    | _ -> []

(* the capability summary of the package [name] in a checked program (section 3.8.4) *)
let caps_of (prog : Types.tprog) (name : string) : Caps.t =
  let methods = impl_methods prog in
  let fns = Hashtbl.fold (fun u (f : Types.tfn) acc ->
      let sg = f.fsig in
      if (sg.sexport || Hashtbl.mem methods u) && in_package name sg.smodule && fn_effects sg <> [] then (fn_label methods u sg, fn_effects sg) :: acc else acc) prog.fns [] in
  (* two traits can give one type a method of the same name: their effects are told together *)
  let fns = List.fold_left (fun acc (k, es) ->
      match List.assoc_opt k acc with
      | Some have -> (k, List.sort_uniq compare (have @ es)) :: List.remove_assoc k acc
      | None -> (k, es) :: acc) [] fns in
  (* trusted functions and linked libraries arrive with `trusted fn` and `extern` (milestone 4) *)
  Caps.normal { Caps.fns; trusted = []; links = [] }

let show_mode = function Syntax.MMut -> "mut " | Syntax.MTake -> "take " | Syntax.MBorrow -> ""

let show_sig (sg : Types.fsig) : string =
  let generics = match sg.stparams with
    | [] -> ""
    | ps -> "[" ^ String.concat ", " (List.map (fun (n, bounds) ->
        n ^ (match bounds with [] -> "" | bs -> ": " ^ String.concat " + " (List.map (fun (t, args) -> Types.show_ty (Types.TNamed (t, args))) bs))) ps) ^ "]" in
  let params = List.map (fun (m, n, t, default) -> show_mode m ^ n ^ ": " ^ Types.show_ty t ^ (if default <> None then " = _" else "")) sg.sparams in
  let effects = List.sort compare ((if sg.seff.io then [ "io" ] else []) @ List.map Types.show_ty sg.seff.errs) in
  Printf.sprintf "%s%s(%s) -> %s%s%s" (String.concat "" (List.map (fun m -> m ^ " ") sg.smods)) generics (String.concat ", " params)
    ((match sg.slend with Some true -> "lend mut " | Some false -> "lend " | None -> "") ^ Types.show_ty sg.sret)
    (if effects = [] then "" else " ! " ^ String.concat ", " effects)
    (if sg.seff.poly then " ! _" else "")

(* The exported items of a package, one line each: kind, name, signature. Two versions are
   compared line by line for the semantic-versioning check (section 3.8.5). *)
let rec show_written (t : Syntax.ty) : string =
  let args = function [] -> "" | ts -> "[" ^ String.concat ", " (List.map show_written ts) ^ "]" in
  match t with
  | Syntax.TyPath (p, ts, _) -> String.concat "." p ^ args ts
  | Syntax.TyAny (n, ts, _) -> "any " ^ n ^ args ts
  | Syntax.TyFn (ps, ret, effs, _) ->
      "fn(" ^ String.concat ", " (List.map (fun (m, t) -> show_mode m ^ show_written t) ps) ^ ")"
      ^ (match ret with Some r -> " -> " ^ show_written r | None -> "")
      ^ (match effs with Some es -> " ! " ^ String.concat ", " (List.map show_written es) | None -> " ! _")
  | Syntax.TyTuple (ts, _) -> "(" ^ String.concat ", " (List.map show_written ts) ^ ")"
  | Syntax.TyOpt (t, _) -> show_written t ^ "?"
  | Syntax.TyQual (q, t, _) -> q ^ " " ^ show_written t

let api_of ?(dir = "") (prog : Types.tprog) (imported : (string * Syntax.file) list) (name : string) : string =
  let lines = ref [] in
  let add kind n s = lines := Printf.sprintf "%s\t%s\t%s" kind n s :: !lines in
  Hashtbl.iter (fun _ (f : Types.tfn) ->
      let sg = f.fsig in
      if sg.sexport && in_package name sg.smodule then add "fn" (sg.smodule ^ "." ^ sg.sdisplay) (show_sig sg)) prog.fns;
  let fields fs = String.concat ", " (List.map (fun (f : Types.field_info) -> f.fname_ ^ ": " ^ Types.show_ty f.fty) fs) in
  Hashtbl.iter (fun key (d : Types.tdecl) ->
      if d.dexport && in_package name d.dmodule then begin
        let generics = if d.dparams = [] then "" else "[" ^ String.concat ", " d.dparams ^ "]" in
        match d.dbody with
        | Types.DStruct fs -> add "type" key (Printf.sprintf "struct%s { %s }" generics (fields fs))
        | Types.DData vs ->
            add "type" key (Printf.sprintf "data%s%s" generics (if d.dopen then " open" else ""));
            List.iter (fun (v : Types.variant_info) -> add "variant" (key ^ "." ^ v.vname_) ("(" ^ fields v.vfields ^ ")")) vs
        | Types.DAlias t -> add "type" key ("alias" ^ generics ^ " = " ^ Types.show_ty t)
        | Types.DBuiltin -> add "type" key "builtin"
      end) prog.decls;
  (* the methods a trait leaves to its impls, as written: one more of them breaks every impl *)
  let required = Hashtbl.create 16 in
  List.iter (fun (m, (f : Syntax.file)) ->
      if in_package name m then
        List.iter (function
            | Syntax.ITrait td -> Hashtbl.replace required (m ^ "." ^ td.trname) (List.sort compare (List.filter_map (fun (fd : Syntax.fn_def) -> if fd.fbody = None then Some fd.fname else None) td.trmethods))
            | _ -> ()) f.items) imported;
  Hashtbl.iter (fun key (t : Types.trait_info) ->
      if t.trexport && in_package name t.trmodule then begin
        add "trait" key ((if t.trparams = [] then "" else "[" ^ String.concat ", " t.trparams ^ "] ")
                         ^ "requires " ^ String.concat ", " (try Hashtbl.find required key with Not_found -> List.sort compare (List.map fst t.trmethods_)));
        List.iter (fun (m, sg) -> add "method" (key ^ "." ^ m) (show_sig sg)) t.trmethods_
      end) prog.traits;
  (* an impl that others can see: of a trait and for a type that are exported, or that come from outside *)
  let visible_trait k = match Hashtbl.find_opt prog.traits k with Some (t : Types.trait_info) -> t.trexport || not (in_package name t.trmodule) | None -> true in
  let rec visible_type (t : Types.ty) = match Types.repr t with
    | Types.TNamed (n, ts) -> (match Hashtbl.find_opt prog.decls n with Some (d : Types.tdecl) -> d.dexport || not (in_package name d.dmodule) | None -> true) && List.for_all visible_type ts
    | Types.TArray t -> visible_type t
    | Types.TTuple ts -> List.for_all visible_type ts
    | _ -> true in
  List.iter (fun (i : Types.impl_info) ->
      let here = dir <> "" && String.length i.iloc_.file > String.length dir && String.sub i.iloc_.file 0 (String.length dir + 1) = dir ^ "/" in
      if here && visible_trait i.itrait_ && visible_type i.ifor_ then
        add "impl" (Printf.sprintf "%s%s for %s" i.itrait_ (if i.itargs_ = [] then "" else "[" ^ String.concat ", " (List.map Types.show_ty i.itargs_) ^ "]") (Types.show_ty i.ifor_)) "") prog.impls;
  (* a constant: its type as written, or the kind of the literal it is *)
  List.iter (fun (m, (f : Syntax.file)) ->
      if in_package name m then
        List.iter (function
            | Syntax.IConst (n, true, ty, e, _) ->
                add "const" (m ^ "." ^ n)
                  (match ty, e.Syntax.d with
                   | Some t, _ -> show_written t
                   | None, Syntax.Lit (Syntax.LInt _) -> "Int" | None, Syntax.Lit (Syntax.LFloat _) -> "Float"
                   | None, (Syntax.Lit (Syntax.LStr _) | Syntax.FStr _) -> "Str" | None, Syntax.Lit (Syntax.LChar _) -> "Char"
                   | None, Syntax.Lit (Syntax.LBool _) -> "Bool" | None, _ -> "")
            | _ -> ()) f.items) imported;
  String.concat "" (List.map (fun l -> l ^ "\n") (List.sort_uniq compare !lines))

(* What the new version breaks of the old one's interface: each line is a reason a major version
   is needed (E1112). *)
let breaking_changes ~(old : string) (now : string) : string list =
  let parse s = List.filter_map (fun l -> match String.split_on_char '\t' l with [ k; n; sg ] -> Some (k, n, sg) | _ -> None) (String.split_on_char '\n' s) in
  let o = parse old and n = parse now in
  let has l (k, nm) = List.exists (fun (k', n', _) -> k = k' && nm = n') l in
  let removed_or_changed = List.filter_map (fun (k, nm, sg) ->
      if List.mem (k, nm, sg) n then None
      else if has n (k, nm) then
        let now_sg = match List.find_opt (fun (k', n', _) -> k = k' && nm = n') n with Some (_, _, s) -> s | None -> "" in
        (* a data type that becomes open, or stops being open, changes what a match must cover *)
        Some (Printf.sprintf "the %s %s changes: was `%s`, now `%s`" (if k = "fn" || k = "method" then "signature of" else k) nm sg now_sg)
      else Some (Printf.sprintf "the exported %s %s is removed" k nm)) o in
  (* a new variant of a data type that is not open breaks every match over it (section 5.5) *)
  let new_variants = List.filter_map (fun (k, nm, _) ->
      if k <> "variant" || has o (k, nm) then None
      else
        let ty = match String.rindex_opt nm '.' with Some i -> String.sub nm 0 i | None -> nm in
        match List.find_opt (fun (k', n', _) -> k' = "type" && n' = ty) o with
        | Some (_, _, sg) when not (String.length sg >= 5 && String.sub sg (String.length sg - 5) 5 = " open") ->
            Some (Printf.sprintf "the data type %s, which is not open, gains the variant %s" ty (String.sub nm (String.length ty + 1) (String.length nm - String.length ty - 1)))
        | _ -> None) n in
  removed_or_changed @ new_variants

(* ---------- which functions of its dependencies a build reaches ---------- *)

(* The functions of other packages that the functions of [name] call, directly or through other
   functions, each with the chain of calls that gets there (section 3.8.4: "used by"). *)
let reached_from (prog : Types.tprog) ~(is_root : string -> bool) : (string, string list) Hashtbl.t =
  let reached : (string, string list) Hashtbl.t = Hashtbl.create 64 in   (* unique name -> chain, innermost first *)
  let callees_of = callees prog in
  let methods = impl_methods prog in
  let label u = match Hashtbl.find_opt prog.fns u with Some f -> fn_label methods u f.fsig | None -> u in
  let rec visit chain u =
    if not (Hashtbl.mem reached u) then begin
      let chain = label u :: chain in
      Hashtbl.replace reached u chain;
      match Hashtbl.find_opt prog.fns u with
      | Some f -> calls chain f.fbody
      | None -> ()
    end
  and calls chain (body : Types.texpr) = Cgen.walk_texpr (fun (x : Types.texpr) -> List.iter (visit chain) (callees_of x)) (fun _ -> ()) body in
  Hashtbl.iter (fun u (f : Types.tfn) -> if is_root f.fsig.smodule then visit [] u) prog.fns;
  List.iter (fun (_, body, _, _, _) -> calls [ "a test" ] body) prog.tests;
  (* by the name a summary uses *)
  let by_label = Hashtbl.create 64 in
  Hashtbl.iter (fun u chain -> Hashtbl.replace by_label (label u) (List.rev chain)) reached;
  by_label

(* ---------- the lock of a manifest ---------- *)

type mode = Keep | Update of string list option

let entry_text (e : Lockfile.entry) = Printf.sprintf "%s %s" e.name (Semver.to_string e.version)

(* is the lock still the lock of this manifest? Then nothing needs to be resolved or read *)
let lock_is_current (root : Manifest.t) (lock : Lockfile.t) : bool =
  lock.fingerprint = Manifest.fingerprint root
  && List.for_all (fun (e : Lockfile.entry) ->
      match e.source with
      | Manifest.Path p -> (
          let file = Filename.concat (absolute root.dir p) Manifest.file_name in
          match Manifest.read file with
          | m -> Manifest.fingerprint m = e.manifest && Semver.equal m.version e.version
          | exception Diag.Error _ -> false)
      | _ -> true) lock.packages

(* this hook is given the checked root program when a capability check needs to know what the
   build reaches; set by `relock`'s callers that can provide one *)
let policy_check (root : Manifest.t) (n : Resolve.node) ~(exempt : bool) =
  let p = root.policy in
  if (not exempt) && n.registry <> "" && (p.min_coverage <> None || p.min_mutation <> None || p.effect_coverage) then begin
    let meta = Registry.meta (registry root n.registry) n.name n.version in
    let what = Printf.sprintf "%s %s" n.name (Semver.to_string n.version) in
    let pct key label bar =
      match bar with
      | None -> ()
      | Some need -> (
          match Option.bind (List.assoc_opt key meta) int_of_string_opt with
          | Some have when have >= need -> ()
          | Some have -> Diag.fail "E1113" "%s is below the [policy] bar: %s is %d%%, and the bar is %d%%" what label have need
                           ~help:(Printf.sprintf "to take it anyway, write %s = { version = \"...\", policy = \"exempt\" }" n.name)
          | None -> Diag.fail "E1113" "%s is below the [policy] bar: the registry has recorded no %s for it, and the bar is %d%%" what label need
                      ~help:(Printf.sprintf "to take it anyway, write %s = { version = \"...\", policy = \"exempt\" }" n.name)) in
    pct "coverage" "line coverage" p.min_coverage;
    pct "mutation" "mutation score" p.min_mutation;
    if p.effect_coverage && List.assoc_opt "effect-coverage" meta <> Some "true" then
      Diag.fail "E1113" "%s is below the [policy] bar: not every effect of it is reached by a test" what
        ~help:(Printf.sprintf "to take it anyway, write %s = { version = \"...\", policy = \"exempt\" }" n.name)
  end

(* the summary of a git dependency, worked out from its source with its own dependencies in place *)
let summarize_hook : (Manifest.t -> Lockfile.t -> string -> string -> Caps.t) ref = ref (fun _ _ _ _ -> Caps.empty)

(* what the root program reaches, for the capability check: None when it cannot be worked out *)
let reach_hook : (Manifest.t -> Lockfile.t -> (string, string list) Hashtbl.t option) ref = ref (fun _ _ -> None)

type relocked = { lock : Lockfile.t; result : Resolve.result; changed : bool; moved : (Lockfile.entry option * Lockfile.entry) list }

(* Resolve the manifest and bring starnite.lock up to date: what the lock has stays where it is
   unless [mode] moves it. A package that moves, or a new one that the manifest does not itself
   name, may not bring more capabilities than the lock records (E1110) unless [accept]. *)
let relock ?(write = true) (root : Manifest.t) ~(mode : mode) ~(accept : bool) : relocked =
  let old = Lockfile.read (lock_path root) in
  let old_entries = match old with Some l -> l.packages | None -> [] in
  let p = provider root in
  let floors0 = List.map (fun (e : Lockfile.entry) -> (e.name, e.version)) old_entries in
  let result =
    match mode with
    | Keep -> Resolve.resolve p ~root ~floors:floors0
    | Update which ->
        (match which with
         | Some names -> List.iter (fun n -> if not (List.exists (fun (e : Lockfile.entry) -> e.name = n) old_entries) && not (List.exists (fun (d : Manifest.dep) -> d.name = n) (root.deps @ root.dev_deps)) then
                                       Diag.fail "E1103" "%s is not a package of this build" n) names
         | None -> ());
        let wanted (n : Resolve.node) = match which with None -> true | Some names -> List.mem n.name names in
        (* raise the floors to the newest versions, and again while that brings in packages that can move *)
        let rec go floors round =
          let r = Resolve.resolve p ~root ~floors in
          let classes = Resolve.class_table r in
          let raised = List.filter_map (fun (n : Resolve.node) ->
              if not (wanted n) then None
              else let v = Resolve.newest_in p classes n in if Semver.equal v n.version then None else Some (n.name, v)) r.nodes in
          if raised = [] || round >= 20 then r
          else go (raised @ List.filter (fun (n, v) -> not (List.exists (fun (n', v') -> n = n' && Semver.compat v = Semver.compat v') raised)) floors) (round + 1) in
        go floors0 0 in
  let direct = List.map (fun (d : Manifest.dep) -> d.name) (root.deps @ root.dev_deps) in
  let exempt name = List.exists (fun (d : Manifest.dep) -> d.name = name && d.policy_exempt) (root.deps @ root.dev_deps) in
  let reach = lazy (match old with Some l -> !reach_hook root l | None -> None) in
  let stamp = Printf.sprintf " (accepted by %s on %s)" (who ()) (today ()) in
  let moved = ref [] in
  (* an exemption from the [policy] bar is recorded like an accepted widening (section 3.8.1) *)
  let exemption name (e : Lockfile.entry) : Lockfile.entry =
    let mark = "exempt from the [policy] bar" in
    let is_mark l = String.length l >= String.length mark && String.sub l 0 (String.length mark) = mark in
    let has = List.exists is_mark e.accepted in
    if exempt name && not has then { e with accepted = e.accepted @ [ mark ^ stamp ] }
    else if (not (exempt name)) && has then { e with accepted = List.filter (fun l -> not (is_mark l)) e.accepted }
    else e in
  let base_of (n : Resolve.node) : Lockfile.entry =
    let source = match n.source, n.dir with
      | Manifest.Path _, Some dir -> Manifest.Path (relative_path ~from:(Fsutil.canonical root.dir) dir)
      | s, _ -> s in
    { Lockfile.name = n.name; version = n.version; source; checksum = n.checksum; deps = n.deps; dev = n.dev;
      caps = Caps.empty; accepted = []; manifest = (match n.manifest, source with Some m, Manifest.Path _ -> Manifest.fingerprint m | _ -> "") } in
  (* every package with no summary yet: what the summary of a git dependency is worked out in,
     since it needs its own dependencies in place *)
  let draft = lazy { Lockfile.fingerprint = ""; packages = List.map base_of result.nodes } in
  let entry_of (n : Resolve.node) : Lockfile.entry =
    let base = base_of n in
    let source = base.source in
    let same (e : Lockfile.entry) = e.name = n.name && Semver.equal e.version n.version && e.checksum = n.checksum && Manifest.source_text e.source = Manifest.source_text source in
    (* the bar is the manifest's, and may have been raised since the lock was written *)
    policy_check root n ~exempt:(exempt n.name);
    exemption n.name @@
    match List.find_opt same old_entries with
    | Some e -> { base with caps = e.caps; accepted = e.accepted }
    | None ->
        let caps = match source with
          | Manifest.Registry reg -> Registry.caps (registry root reg) n.name n.version
          | Manifest.Git _ -> !summarize_hook root (Lazy.force draft) n.name (Option.get n.dir)
          (* the source of a path dependency is the user's own, and changes under them *)
          | Manifest.Path _ -> Caps.empty in
        (* the version it takes the place of: the one of its class, or, when the manifest moved
           it across a breaking version, the one that is no longer in the build *)
        let before =
          match List.find_opt (fun (e : Lockfile.entry) -> e.name = n.name && Semver.compat e.version = Semver.compat n.version) old_entries with
          | Some e -> Some e
          | None ->
              List.find_opt (fun (e : Lockfile.entry) ->
                  e.name = n.name && not (List.exists (fun (m : Resolve.node) -> m.name = e.name && Semver.compat m.version = Semver.compat e.version) result.nodes)) old_entries in
        moved := (before, { base with caps }) :: !moved;
        let label = entry_text base in
        let lines, header =
          match before with
          | Some o ->
              let all = Caps.widenings ~old:o.caps caps in
              let lines =
                if all = [] then []
                else
                  (* only what the build reaches counts, when that can be known *)
                  match Lazy.force reach with
                  | None -> List.map (fun l -> (l, None)) all
                  | Some reached ->
                      List.filter_map (fun l ->
                          match String.split_on_char ' ' l with
                          | f :: "gains" :: "effect" :: _ -> (match Hashtbl.find_opt reached f with Some chain -> Some (l, Some chain) | None -> None)
                          | _ -> Some (n.name ^ " " ^ l, None)) all in
              List.iter (fun l -> note "note: %s %s" label l) (Caps.narrowings ~old:o.caps caps);
              (lines, Printf.sprintf "%s can do more than %s" label (entry_text o))
          | None ->
              (* a package nobody asked for by name, which arrives able to do things *)
              if old = None || List.mem n.name direct || Caps.is_pure caps then ([], "")
              else ([ (Printf.sprintf "%s %s" n.name (Caps.describe caps), None) ], Printf.sprintf "%s is new to the build, and is not pure" label) in
        if lines <> [] && not accept then
          Diag.fail "E1110" "%s" header
            ~notes:(List.concat_map (fun (l, chain) -> l :: (match chain with Some c when List.length c > 1 -> [ "  used by: " ^ String.concat " -> " c ] | _ -> [])) lines)
            ~help:(Printf.sprintf "if this is intended, run `starnite update %s --accept` and commit starnite.lock" n.name);
        let accepted = (match before with Some o -> o.accepted | None -> []) @ List.map (fun (l, _) -> l ^ stamp) lines in
        if List.mem "flagged" n.flags || List.mem "queued" n.flags then
          note "note: the registry has %s %s" label (if List.mem "queued" n.flags then "queued for review" else "flagged: it can do more than the version before it");
        { base with caps; accepted } in
  let packages = List.map entry_of result.nodes in
  let lock = { Lockfile.fingerprint = Manifest.fingerprint root; packages } in
  let text = Lockfile.to_text lock in
  let old_text = try Some (Fsutil.read_file (lock_path root)) with Sys_error _ -> None in
  let changed = old_text <> Some text && not (old_text = None && packages = []) in
  if changed && !locked then begin
    let names l = List.map entry_text l in
    let before = names old_entries and after = names packages in
    Diag.fail "E1105" "starnite.lock would change, and --locked does not let it"
      ~notes:(List.map (fun x -> "would add " ^ x) (List.filter (fun x -> not (List.mem x before)) after)
              @ List.map (fun x -> "would remove " ^ x) (List.filter (fun x -> not (List.mem x after)) before)
              @ (if List.sort compare before = List.sort compare after then [ (if old = None then "there is no lock file yet" else "the manifest changed since the lock was written") ] else []))
      ~help:"run the command without --locked, and commit starnite.lock"
  end;
  if changed && write then ignore (Lockfile.write (lock_path root) lock);
  { lock; result; changed; moved = List.rev !moved }

(* the lock of a manifest as a build uses it: read when it is current, made or mended when not *)
let ensure_lock (root : Manifest.t) : Lockfile.t =
  match Lockfile.read (lock_path root) with
  | Some lock when lock_is_current root lock -> lock
  | None when root.deps = [] && root.dev_deps = [] -> { Lockfile.fingerprint = Manifest.fingerprint root; packages = [] }
  | _ -> (relock root ~mode:Keep ~accept:false).lock

(* ---------- hooks that need the compiler ---------- *)

let () =
  summarize_hook := (fun root lock name dir ->
      let saved = !Loader.package_import in
      Fun.protect ~finally:(fun () -> Loader.package_import := saved) (fun () ->
          let ws = workspace root lock in
          (* the package being summarized is found by its directory *)
          Option.iter (fun (l : located) -> ignore (dir_of ws l)) (Hashtbl.find_opt ws.pkgs name);
          install_imports ws ~with_dev:false;
          let prog, _ = check_package ~name dir in
          caps_of prog name))

(* every module of the root package, checked with the packages of [lock] *)
let check_root ?(strict = false) ?(programs = false) (root : Manifest.t) (lock : Lockfile.t) ~(with_dev : bool) : Types.tprog * (string * Syntax.file) list =
  let saved = !Loader.package_import in
  Fun.protect ~finally:(fun () -> Loader.package_import := saved) (fun () ->
      let ws = workspace root lock in
      install_imports ~strict ws ~with_dev;
      check_package ~programs ~name:root.name ws.root_dir)

let () =
  reach_hook := (fun root lock ->
      (* the tests, benchmarks and examples of the root are part of what it runs: a function used
         only from one of them is reached too. When they cannot be checked together with the
         rest (a program may import a file next to itself), every function counts. *)
      match check_root ~programs:true root lock ~with_dev:true with
      | prog, _ ->
          let dep m = List.exists (fun (e : Lockfile.entry) -> in_package e.name m) lock.packages in
          Some (reached_from prog ~is_root:(fun m -> m <> "core" && not (dep m)))
      (* a program that does not check, or whose packages are not at hand: every function counts *)
      | exception (Syntax.Error _ | Syntax.Unsupported _ | Diag.Error _ | Sys_error _) -> None)

(* ---------- a build ---------- *)

let current : workspace option ref = ref None

(* Before the modules of [file] are loaded: when the file belongs to a package, have its lock and
   the source of its dependencies in place, and send the imports that name a package there. *)
let prepare ~(cmd : string) (file : string) : unit =
  current := None;
  Loader.package_import := (fun ~from:_ _ _ -> None);
  match Manifest.find_above (Filename.dirname file) with
  | None -> if !locked || !offline then note "note: %s belongs to no package: there is no %s at or above it" file Manifest.file_name
  | Some mf ->
      let root = Manifest.read mf in
      (match root.grants with
       | Some (_, line) when not (Sys.file_exists (Filename.concat root.dir "main.stn")) ->
           Diag.fail ~file:mf ~line "E1120" "[grants] is for the manifest of an application, and '%s' has no main.stn" root.name
       | _ -> ());
      let lock = ensure_lock root in
      let ws = workspace root lock in
      install_imports ws ~entry_dir:(Filename.dirname file) ~with_dev:(cmd = "test" || cmd = "bench");
      current := Some ws

(* After the program is checked: what the manifest and the lock say of its dependencies must be
   true of the functions the program holds. *)
let after_check (prog : Types.tprog) : unit =
  match !current with
  | None -> ()
  | Some ws ->
      let package_of m = Hashtbl.fold (fun name l acc -> if in_package name m then Some l else acc) ws.pkgs None in
      let allow = List.filter_map (fun (d : Manifest.dep) -> Option.map (fun es -> (d.name, es)) d.effects) (ws.root.deps @ ws.root.dev_deps) in
      (* E1111: a call from the root package into a dependency with an allow-list *)
      if allow <> [] then begin
        let callees_of = callees prog in
        let methods = impl_methods prog in
        let check_body (body : Types.texpr) =
          Cgen.walk_texpr (fun (x : Types.texpr) ->
              List.iter (fun u ->
                  match Hashtbl.find_opt prog.fns u with
                  | Some callee -> (
                      match package_of callee.fsig.smodule with
                      | Some l when List.mem_assoc l.entry.name allow ->
                          let allowed = List.assoc l.entry.name allow in
                          List.iter (fun e ->
                              if not (Caps.covers allowed e) then
                                raise (Syntax.Error ("E1111", x.l, Printf.sprintf "%s performs %s, which the effects list of the dependency '%s' does not allow (it allows %s)"
                                                       (fn_label methods u callee.fsig) e l.entry.name
                                                       (if allowed = [] then "none" else String.concat ", " allowed)))) (fn_effects callee.fsig)
                      | _ -> ())
                  | None -> ()) (callees_of x)) (fun _ -> ()) body in
        Hashtbl.iter (fun _ (f : Types.tfn) -> if f.fsig.smodule <> "core" && package_of f.fsig.smodule = None then check_body f.fbody) prog.fns;
        (* a test is the package's code too *)
        List.iter (fun (_, body, _, _, _) -> check_body body) prog.tests
      end;
      (* what the lock records of a package must cover what its functions here can do: a summary
         that says less than the source is refused, whoever wrote it (section 3.8.4) *)
      let methods = impl_methods prog in
      Hashtbl.iter (fun u (f : Types.tfn) ->
          let sg = f.fsig in
          if (sg.sexport || Hashtbl.mem methods u) && fn_effects sg <> [] then
            match package_of sg.smodule with
            | Some l when (match l.entry.source with Manifest.Path _ -> false | _ -> true) ->
                let have = try List.assoc (fn_label methods u sg) l.entry.caps.Caps.fns with Not_found -> [] in
                List.iter (fun e ->
                    if not (Caps.covers have e) then
                      Diag.fail "E1110" "%s can do more than starnite.lock records of it" (entry_text l.entry)
                        ~notes:[ Printf.sprintf "%s performs %s" (fn_label methods u sg) e ]
                        ~help:"the summary the package came with does not match its source; do not use it") (fn_effects sg)
            | _ -> ()) prog.fns;
      (* trusted = "deny": nothing under the dependency may hold trusted code (section 18.5) *)
      List.iter (fun (d : Manifest.dep) ->
          if d.trusted_deny then begin
            let seen = Hashtbl.create 8 in
            let rec under name =
              if not (Hashtbl.mem seen name) then begin
                Hashtbl.replace seen name ();
                match Hashtbl.find_opt ws.pkgs name with
                | Some l ->
                    if l.entry.caps.Caps.trusted <> [] || l.entry.caps.Caps.links <> [] then
                      Diag.fail ~file:ws.root.file ~line:d.line "E1116" "the dependency '%s' is declared trusted = \"deny\", and %s holds trusted code" d.name (entry_text l.entry)
                        ~notes:(List.map (fun t -> "trusted function " ^ t) l.entry.caps.Caps.trusted @ List.map (fun t -> "links " ^ t) l.entry.caps.Caps.links);
                    List.iter (fun (n, _) -> under n) l.entry.deps
                | None -> ()
              end in
            under d.name
          end) (ws.root.deps @ ws.root.dev_deps);
      (* W1120: a locked version with an advisory; a registry that cannot be read warns of nothing *)
      if not !offline then begin
        let by_registry = Hashtbl.create 2 in
        List.iter (fun (e : Lockfile.entry) ->
            match e.source with
            | Manifest.Registry reg -> (
                let advs = match Hashtbl.find_opt by_registry reg with
                  | Some a -> a
                  | None ->
                      let a = try Registry.advisories (registry ws.root reg) with Diag.Error _ | Sys_error _ -> [] in
                      Hashtbl.replace by_registry reg a; a in
                List.iter (fun (a : Registry.advisory) ->
                    if a.apkg = e.name && Semver.in_range a.arange e.version then
                      warn "W1120" "%s has a security advisory: %s" (entry_text e) a.aid ~notes:[ a.asummary; "run `starnite audit` for the list, and `starnite update` to move past it" ]) advs)
            | _ -> ()) ws.lock.packages
      end
