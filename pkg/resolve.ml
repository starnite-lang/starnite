(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Version resolution (section 3.8.2): minimal version selection, as in Go.

   Each requirement, taken alone, names the lowest version that meets it. The version a package
   gets is the highest of those, among the versions that can stand in for each other (one
   class: a major number, or a minor one before 1.0), and it must meet every constraint that
   the versions chosen lay on that class, or there is no answer (E1102). Nothing is searched
   and nothing is tried twice: the result is a function of the manifests and the registry's
   index, the same on every machine, and a version published later, above the others, does not
   change it. As in Go, a version that was named on the way raises what it requires even when
   a higher version of it was chosen in the end; it cannot make a conflict, since it is not
   in the build.

   A lock file adds one thing: the version it records for a class is a floor, so what was
   chosen once stays chosen until `starnite update` raises it.

   The work is one visit of each version named and one scan of a package's versions for each
   different constraint on it: no list of constraints is kept while the graph is walked. *)

type key = string * (int * int)

type node = {
  name : string;
  version : Semver.t;
  source : Manifest.source;       (* for a path dependency, the path as its requirer wrote it *)
  registry : string;              (* the registry it comes from, or "" *)
  dir : string option;            (* where a path or git dependency is *)
  checksum : string;
  deps : (string * Semver.t) list;
  dev : bool;
  flags : string list;
  manifest : Manifest.t option;   (* of a path or git dependency *)
}

type local = { lmanifest : Manifest.t; ldir : string; lchecksum : string }

type provider = {
  versions : string -> string -> Registry.index;            (* registry, package: lowest first *)
  local : Manifest.source -> base:string -> string -> local; (* a path or git source named from [base] *)
}

type requirer = string   (* how a requirement is attributed: "app" or "json 2.1.0" *)

(* a version of a registry package that was looked into: what it requires, and where each
   requirement led once it was followed *)
type ver = { at : int; deps : (string * Semver.constr) list; mutable edges : cls list }

(* the versions of a package that can stand in for each other *)
and cls = {
  pkg : pk;
  compat : int * int;
  mutable sel : ver option;             (* of a registry package: the version chosen so far *)
  mutable sel_v : Semver.t;
  mutable reached : int;                (* 0 not in the build, 1 only for tests, 2 in the build *)
  mutable asked : (string * Semver.constr option * requirer) list;   (* filled at the end, from the versions chosen *)
}

and pk = {
  pname : string;
  psource : Manifest.source;
  from_root : bool;
  vers : Registry.index;                             (* of a registry package, lowest first *)
  mutable looked : ver list;                         (* the versions of it that were looked into *)
  mutable classes : cls list;
  mutable picks : (string * cls) list;               (* constraint, as written -> where it led *)
  plocal : local option;
  mutable ledges : cls list;                         (* of a path or git package *)
}

type state = {
  p : provider;
  floors : (string, Semver.t list) Hashtbl.t;
  pkgs : (string, pk) Hashtbl.t;
  mutable todo : (pk * ver option) list;             (* versions whose requirements are still to be followed *)
  root_name : string;
}

let show_constraint (c : Semver.constr option) = match c with Some c -> "\"" ^ String.trim c.text ^ "\"" | None -> "any version"

let who name (v : Semver.t) = name ^ " " ^ Semver.to_string v

let class_of (pk : pk) (v : Semver.t) : cls =
  let compat = Semver.compat v in
  match List.find_opt (fun c -> c.compat = compat) pk.classes with
  | Some c -> c
  | None ->
      let c = { pkg = pk; compat; sel = None; sel_v = v; reached = 0; asked = [] } in
      pk.classes <- c :: pk.classes;
      c

(* a requirement of a registry package: on the registry the package itself came from *)
let dep_of (source : Manifest.source) (dn, c) = { Manifest.name = dn; req = Some c; source; effects = None; trusted_deny = false; policy_exempt = false; line = 0 }

(* where a requirement leads: the class it falls in, whose version it may raise *)
let require st ~(from : unit -> requirer) ~(base : string) ~(is_root : bool) (d : Manifest.dep) : cls =
  let name = d.name in
  let pk =
    match Hashtbl.find_opt st.pkgs name with
    | Some pk ->
        (* one name is one source in a build; what the root says wins, so that an application
           can put a local copy in the place of a package *)
        if pk.psource != d.source && pk.psource <> d.source && not pk.from_root then
          Diag.fail "E1107" "%s is required from two sources: %s and %s" name (Manifest.source_text pk.psource) (Manifest.source_text d.source)
            ~help:(Printf.sprintf "name %s in the manifest of %s to say which one the build uses" name st.root_name);
        pk
    | None ->
        let pk =
          match d.source with
          | Manifest.Registry reg ->
              let all = st.p.versions reg name in
              if Registry.count all = 0 then Diag.fail "E1103" "there is no package '%s' in the registry '%s'" name reg ~notes:[ Printf.sprintf "required by %s" (from ()) ];
              { pname = name; psource = d.source; from_root = is_root; vers = all; looked = []; classes = []; picks = []; plocal = None; ledges = [] }
          | src ->
              let l = st.p.local src ~base name in
              if l.lmanifest.name <> name then
                Diag.fail ~file:l.lmanifest.file "E1107" "the dependency '%s' leads to the package '%s'" name l.lmanifest.name ~notes:[ Printf.sprintf "required by %s" (from ()) ];
              let pk = { pname = name; psource = src; from_root = is_root; vers = Registry.no_index; looked = []; classes = []; picks = []; plocal = Some l; ledges = [] } in
              st.todo <- (pk, None) :: st.todo;
              pk in
        Hashtbl.replace st.pkgs name pk;
        pk in
  match pk.plocal with
  | Some l ->
      let v = l.lmanifest.version in
      (match d.req with
       | Some c when not (Semver.satisfies c v) ->
           Diag.fail "E1102" "%s requires %s %s, and the one at %s is %s" (from ()) name (show_constraint d.req) (Manifest.source_text pk.psource) (Semver.to_string v)
       | _ -> ());
      class_of pk v
  | None -> (
      let text = match d.req with Some c -> c.text | None -> "" in
      match List.assoc_opt text pk.picks with
      | Some c -> c
      | None ->
          let reg = match pk.psource with Manifest.Registry r -> r | _ -> "" in
          let ix = pk.vers in
          let meets (v : Semver.t) = match d.req with Some c -> Semver.satisfies c v | None -> v.pre = [] in
          let floors = match Hashtbl.find_opt st.floors name with Some fs -> fs | None -> [] in
          let floor_of (v : Semver.t) = let k = Semver.compat v in List.find_opt (fun f -> Semver.compat f = k) floors in
          (* One pass over the versions, lowest first, for the first of each of: the version a
             lock has, a version of a class a lock has, any version. A version that was yanked or
             quarantined is not chosen anew, but a lock that has it still builds. *)
          let locked = ref (-1) and in_class = ref (-1) and lowest = ref (-1) and free = ref (-1) in
          (try
             for i = 0 to Registry.count ix - 1 do
               let v = ix.vs.(i) in
               if meets v then begin
                 (match (if floors = [] then None else floor_of v) with
                  | Some f ->
                      let c = Semver.compare v f in
                      if c = 0 && !locked < 0 then locked := i
                      else if c > 0 && !in_class < 0 && not (Registry.hidden_at ix i) then in_class := i
                  | None -> if !lowest < 0 && not (Registry.hidden_at ix i) then lowest := i);
                 (* a floor that the manifest no longer allows gives way *)
                 if !free < 0 && not (Registry.hidden_at ix i) then free := i;
                 (* with no lock for this package the first one found is the answer *)
                 if floors = [] && !lowest >= 0 then raise Exit
               end
             done
           with Exit -> ());
          let at =
            if !locked >= 0 then !locked else if !in_class >= 0 then !in_class else if !lowest >= 0 then !lowest else if !free >= 0 then !free
            else begin
              let shown = List.filter (fun i -> not (Registry.hidden_at ix i)) (List.init (Registry.count ix) Fun.id) in
              let some = List.filteri (fun n _ -> n >= List.length shown - 8) shown in
              Diag.fail "E1102" "no version of %s meets %s, which %s requires" name (show_constraint d.req) (from ())
                ~notes:[ (if shown = [] then "every version of it has been yanked"
                          else Printf.sprintf "the registry '%s' has %s%s" reg (if List.length shown > 8 then "... " else "")
                              (String.concat ", " (List.map (fun i -> Semver.to_string ix.vs.(i)) some))) ]
            end in
          let v0 =
            match List.find_opt (fun (x : ver) -> x.at = at) pk.looked with
            | Some x -> x
            | None ->
                (* entered before its requirements are followed, so a cycle ends here *)
                let x = { at; deps = Lazy.force (Registry.info_at ix at).deps; edges = [] } in
                pk.looked <- x :: pk.looked;
                st.todo <- (pk, Some x) :: st.todo;
                x in
          let c = class_of pk ix.vs.(at) in
          (match c.sel with
           | Some cur when cur.at >= at -> ()
           | _ -> c.sel <- Some v0; c.sel_v <- ix.vs.(at));
          pk.picks <- (text, c) :: pk.picks;
          c)

(* follow the requirements of every version named, each once; a list, not recursion, so that a
   long chain of packages is no deeper than a short one *)
let rec drain st =
  match st.todo with
  | [] -> ()
  | (pk, v) :: rest ->
      st.todo <- rest;
      (match v, pk.plocal with
       | Some v, _ ->
           let from () = who pk.pname pk.vers.vs.(v.at) in
           v.edges <- List.map (fun d -> require st ~from ~base:"" ~is_root:false (dep_of pk.psource d)) v.deps
       | None, Some l ->
           let from () = who pk.pname l.lmanifest.version in
           pk.ledges <- List.map (fun d -> require st ~from ~base:l.ldir ~is_root:false d) l.lmanifest.deps
       | None, None -> ());
      drain st

type result = {
  nodes : node list;                                  (* sorted by name, then version *)
  direct : (string * Semver.t) list;                  (* what the root names, dev-dependencies included *)
  classes : (key * (Semver.constr option * requirer) list) list;   (* what the versions chosen ask of each class *)
}

(* the requirements of the version chosen for a class, each with the class it led to *)
let chosen_edges (c : cls) : (string * Semver.constr option * cls) list =
  match c.pkg.plocal, c.sel with
  | Some l, _ -> List.map2 (fun (d : Manifest.dep) e -> (d.name, d.req, e)) l.lmanifest.deps c.pkg.ledges
  | None, Some v -> List.map2 (fun (n, cc) e -> (n, Some cc, e)) v.deps v.edges
  | None, None -> []

(* a conflict in a class that a lock holds up: the floor may be what is in the way *)
exception Floor_in_the_way of string

let rec resolve (p : provider) ~(root : Manifest.t) ~(floors : (string * Semver.t) list) : result =
  (* A floor gives way for its whole package when the versions chosen cannot agree with it: a
     manifest that now pins a package below what the lock has is still answered, as it would
     be with no lock. Each retry takes one package's floors away, so there are few. *)
  try resolve_once p ~root ~floors
  with Floor_in_the_way name -> resolve p ~root ~floors:(List.filter (fun (n, _) -> n <> name) floors)

and resolve_once (p : provider) ~(root : Manifest.t) ~(floors : (string * Semver.t) list) : result =
  let st = { p; floors = Hashtbl.create 16; pkgs = Hashtbl.create 64; todo = []; root_name = root.name } in
  List.iter (fun (n, v) -> Hashtbl.replace st.floors n (v :: (try Hashtbl.find st.floors n with Not_found -> []))) floors;
  let from () = root.name in
  let req dev (d : Manifest.dep) = (dev, d, require st ~from ~base:root.dir ~is_root:true d) in
  let roots = List.map (req false) root.deps @ List.map (req true) root.dev_deps in
  drain st;
  (* the build is what the root reaches through the versions chosen *)
  let rec reach mark stack =
    match stack with
    | [] -> ()
    | c :: rest ->
        if c.reached >= mark then reach mark rest
        else begin
          c.reached <- mark;
          reach mark (List.fold_left (fun acc (_, _, e) -> e :: acc) rest (chosen_edges c))
        end in
  reach 2 (List.filter_map (fun (dev, _, c) -> if dev then None else Some c) roots);
  reach 1 (List.filter_map (fun (dev, _, c) -> if dev then Some c else None) roots);
  (* what the build asks of each class: the root and the versions chosen, and no others *)
  let ask (c : cls) (req : Semver.constr option) (by : unit -> requirer) =
    let text = match req with Some r -> r.text | None -> "" in
    if not (List.exists (fun (t, _, _) -> t = text) c.asked) then c.asked <- (text, req, by ()) :: c.asked in
  List.iter (fun (_, (d : Manifest.dep), c) -> ask c d.req from) roots;
  let reached = Hashtbl.fold (fun _ (pk : pk) acc -> List.filter (fun c -> c.reached > 0) pk.classes @ acc) st.pkgs [] in
  List.iter (fun c -> List.iter (fun (_, req, e) -> ask e req (fun () -> who c.pkg.pname c.sel_v)) (chosen_edges c)) reached;
  (* the version of a class must meet everything the build asks of the class *)
  List.iter (fun c ->
      if c.pkg.plocal = None && not (List.for_all (fun (_, req, _) -> match req with Some r -> Semver.satisfies r c.sel_v | None -> true) c.asked) then begin
        if Hashtbl.mem st.floors c.pkg.pname then raise (Floor_in_the_way c.pkg.pname);
        Diag.fail "E1102" "no version of %s meets every constraint on it" c.pkg.pname
          ~notes:(List.sort compare (List.rev_map (fun (_, req, by) -> Printf.sprintf "%s requires %s %s" by c.pkg.pname (show_constraint req)) c.asked))
          ~help:"loosen one of these constraints, or move the package that imposes it to a version that agrees"
      end) reached;
  let nodes = List.map (fun c ->
      let pk = c.pkg in
      let deps = List.sort_uniq compare (List.map (fun (n, _, e) -> (n, e.sel_v)) (chosen_edges c)) in
      match pk.plocal, c.sel with
      | Some l, _ -> { name = pk.pname; version = c.sel_v; source = pk.psource; registry = ""; dir = Some l.ldir; checksum = l.lchecksum; deps; dev = c.reached = 1; flags = []; manifest = Some l.lmanifest }
      | None, Some v ->
          let reg = match pk.psource with Manifest.Registry r -> r | _ -> "" in
          let info = Registry.info_at pk.vers v.at in
          { name = pk.pname; version = c.sel_v; source = pk.psource; registry = reg; dir = None; checksum = info.checksum; deps; dev = c.reached = 1; flags = info.flags; manifest = None }
      | None, None -> assert false) reached in
  let nodes = List.sort (fun a b -> let c = compare a.name b.name in if c <> 0 then c else Semver.compare a.version b.version) nodes in
  { nodes;
    direct = List.map (fun (_, (d : Manifest.dep), c) -> (d.name, c.sel_v)) roots;
    classes = List.map (fun c -> ((c.pkg.pname, c.compat), List.rev_map (fun (_, req, by) -> (req, by)) c.asked)) reached }

(* The newest version of a class that still meets everything the build asks of it: where
   `starnite update` moves a package (section 3.8.6). [classes] is the table of a result. *)
let newest_in (p : provider) (classes : (key, (Semver.constr option * requirer) list) Hashtbl.t) (n : node) : Semver.t =
  if n.registry = "" then n.version
  else
    let cs = try Hashtbl.find classes (n.name, Semver.compat n.version) with Not_found -> [] in
    let ix = p.versions n.registry n.name in
    let best = ref n.version in
    for i = 0 to Registry.count ix - 1 do
      let v = ix.vs.(i) in
      if Semver.compat v = Semver.compat n.version && Semver.compare v !best > 0
         && List.for_all (fun (c, _) -> match c with Some c -> Semver.satisfies c v | None -> v.pre = []) cs
         && not (Registry.hidden_at ix i)
      then best := v
    done;
    !best

let class_table (r : result) = let t = Hashtbl.create 64 in List.iter (fun (k, cs) -> Hashtbl.replace t k cs) r.classes; t

let newest (p : provider) (r : result) (n : node) : Semver.t = newest_in p (class_table r) n
