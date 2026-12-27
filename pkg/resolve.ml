(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Version resolution (section 3.8.2): minimal version selection, as in Go.

   Each requirement, taken alone, names the lowest version that meets it. The version a package
   gets is the highest of those, among the versions that can stand in for each other (one
   class: a major number, or a minor one before 1.0), and it must meet every constraint laid
   on that class, or there is no answer (E1102). Nothing is searched and nothing is tried
   twice: the result is a function of the manifests and the registry's index, the same on every
   machine, and a new version published later does not change it. As in Go, the requirements
   of a version that was named on the way count even when a higher version was chosen in
   the end.

   A lock file adds one thing: the version it records for a class is a floor, so what was
   chosen once stays chosen until `starnite update` raises it. *)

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
  versions : string -> string -> Registry.info list;        (* registry, package: lowest first *)
  local : Manifest.source -> base:string -> string -> local; (* a path or git source named from [base] *)
}

type requirer = string   (* how a requirement is attributed: "app" or "json 2.1.0" *)

type state = {
  p : provider;
  floors : (key, Semver.t) Hashtbl.t;
  sel : (key, Semver.t) Hashtbl.t;
  constraints : (key, (Semver.constr option * requirer) list ref) Hashtbl.t;
  srcs : (string, Manifest.source * string * bool) Hashtbl.t;   (* name -> source, base dir, from the root *)
  locals : (string, local) Hashtbl.t;                           (* name -> the path or git package *)
  walked : (string * string, (string * key) list) Hashtbl.t;    (* name, version -> its dependencies and the class each fell in *)
  root_name : string;
}

let show_constraint (c : Semver.constr option) = match c with Some c -> "\"" ^ String.trim c.text ^ "\"" | None -> "any version"

let conflict st (name : string) (k : key) =
  let cs = List.rev !(Hashtbl.find st.constraints k) in
  Diag.fail "E1102" "no version of %s meets every constraint on it" name
    ~notes:(List.map (fun (c, who) -> Printf.sprintf "%s requires %s %s" who name (show_constraint c)) cs)
    ~help:"loosen one of these constraints, or move the package that imposes it to a version that agrees"

(* the dependencies a package brings: its own, and for the root its dev-dependencies too *)
let rec require st ~(from : requirer) ~(base : string) ~(is_root : bool) (d : Manifest.dep) : string * key =
  let name = d.name in
  (* one name is one source in a build; what the root says wins, so that an application can
     put a local copy in the place of a package *)
  let source, base =
    match Hashtbl.find_opt st.srcs name with
    | None -> Hashtbl.replace st.srcs name (d.source, base, is_root); (d.source, base)
    | Some (s, b, from_root) ->
        if s = d.source || from_root then (s, b)
        else if is_root then begin Hashtbl.replace st.srcs name (d.source, base, true); (d.source, base) end
        else Diag.fail "E1107" "%s is required from two sources: %s and %s" name (Manifest.source_text s) (Manifest.source_text d.source)
            ~help:(Printf.sprintf "name %s in the manifest of %s to say which one the build uses" name st.root_name) in
  match source with
  | Manifest.Registry reg ->
      let all = st.p.versions reg name in
      if all = [] then
        Diag.fail "E1103" "there is no package '%s' in the registry '%s'" name reg ~notes:[ Printf.sprintf "required by %s" from ];
      let meets (i : Registry.info) = match d.req with Some c -> Semver.satisfies c i.version | None -> i.version.pre = [] in
      let floor_of (i : Registry.info) = Hashtbl.find_opt st.floors (name, Semver.compat i.version) in
      (* a version that was yanked or quarantined is not chosen anew, but a lock that has it still builds *)
      let usable (i : Registry.info) =
        meets i
        && (match floor_of i with
            | Some f -> Semver.compare i.version f >= 0 && ((not (Registry.hidden i)) || Semver.equal i.version f)
            | None -> not (Registry.hidden i)) in
      let candidates = List.filter usable all in
      (* a class the lock already has comes first, then the lowest version; a floor that the
         manifest no longer allows gives way *)
      let v0 =
        match List.find_opt (fun i -> floor_of i <> None) candidates, candidates, List.filter (fun i -> meets i && not (Registry.hidden i)) all with
        | Some i, _, _ -> i
        | None, i :: _, _ -> i
        | None, [], i :: _ -> i
        | None, [], [] ->
            let shown = List.filter (fun i -> not (Registry.hidden i)) all in
            let some = List.filteri (fun n _ -> n >= List.length shown - 8) shown in
            Diag.fail "E1102" "no version of %s meets %s, which %s requires" name (show_constraint d.req) from
              ~notes:[ (if shown = [] then "every version of it has been yanked"
                        else Printf.sprintf "the registry '%s' has %s%s" reg (if List.length shown > 8 then "... " else "")
                            (String.concat ", " (List.map (fun (i : Registry.info) -> Semver.to_string i.version) some))) ] in
      let k = (name, Semver.compat v0.version) in
      let cs = match Hashtbl.find_opt st.constraints k with Some r -> r | None -> let r = ref [] in Hashtbl.replace st.constraints k r; r in
      cs := (d.req, from) :: !cs;
      (match Hashtbl.find_opt st.sel k with
       | Some cur when Semver.compare cur v0.version >= 0 -> ()
       | _ -> Hashtbl.replace st.sel k v0.version);
      walk_registry st reg name v0;
      (name, k)
  | Manifest.Path _ | Manifest.Git _ ->
      let l =
        match Hashtbl.find_opt st.locals name with
        | Some l -> l
        | None ->
            let l = st.p.local source ~base name in
            if l.lmanifest.name <> name then
              Diag.fail ~file:l.lmanifest.file "E1107" "the dependency '%s' leads to the package '%s'" name l.lmanifest.name
                ~notes:[ Printf.sprintf "required by %s" from ];
            Hashtbl.replace st.locals name l;
            l in
      let v = l.lmanifest.version in
      let k = (name, Semver.compat v) in
      let cs = match Hashtbl.find_opt st.constraints k with Some r -> r | None -> let r = ref [] in Hashtbl.replace st.constraints k r; r in
      cs := (d.req, from) :: !cs;
      (match d.req with
       | Some c when not (Semver.satisfies c v) ->
           Diag.fail "E1102" "%s requires %s %s, and the one at %s is %s" from name (show_constraint d.req) (Manifest.source_text source) (Semver.to_string v)
       | _ -> ());
      Hashtbl.replace st.sel k v;
      let id = (name, Semver.to_string v) in
      if not (Hashtbl.mem st.walked id) then begin
        Hashtbl.replace st.walked id [];
        let who = Printf.sprintf "%s %s" name (Semver.to_string v) in
        let edges = List.map (fun dd -> require st ~from:who ~base:l.ldir ~is_root:false dd) l.lmanifest.deps in
        Hashtbl.replace st.walked id edges
      end;
      (name, k)

and walk_registry st reg name (i : Registry.info) =
  let id = (name, Semver.to_string i.version) in
  if not (Hashtbl.mem st.walked id) then begin
    (* entered before its dependencies are followed, so a cycle ends here *)
    Hashtbl.replace st.walked id [];
    let who = Printf.sprintf "%s %s" name (Semver.to_string i.version) in
    let edges = List.map (fun (dn, c) ->
        require st ~from:who ~base:"" ~is_root:false
          { Manifest.name = dn; req = Some c; source = Manifest.Registry reg; effects = None; trusted_deny = false; policy_exempt = false; line = 0 }) i.deps in
    Hashtbl.replace st.walked id edges
  end

type result = {
  nodes : node list;                                  (* sorted by name, then version *)
  direct : (string * Semver.t) list;                  (* what the root names, dev-dependencies included *)
  classes : (key * (Semver.constr option * requirer) list) list;
}

let resolve (p : provider) ~(root : Manifest.t) ~(floors : (string * Semver.t) list) : result =
  let st = { p; floors = Hashtbl.create 16; sel = Hashtbl.create 64; constraints = Hashtbl.create 64; srcs = Hashtbl.create 64;
             locals = Hashtbl.create 8; walked = Hashtbl.create 64; root_name = root.name } in
  List.iter (fun (n, v) -> Hashtbl.replace st.floors (n, Semver.compat v) v) floors;
  let req dev (d : Manifest.dep) = (dev, require st ~from:root.name ~base:root.dir ~is_root:true d) in
  let roots = List.map (req false) root.deps @ List.map (req true) root.dev_deps in
  (* the version of a class must meet everything that was asked of the class *)
  Hashtbl.iter (fun ((name, _) as k) cs ->
      if not (Hashtbl.mem st.locals name) then begin
        let v = Hashtbl.find st.sel k in
        if not (List.for_all (fun (c, _) -> match c with Some c -> Semver.satisfies c v | None -> true) !cs) then conflict st name k
      end) st.constraints;
  (* the build is what the root reaches through the versions chosen *)
  let seen : (key, bool) Hashtbl.t = Hashtbl.create 64 in   (* class -> reached only by dev-dependencies *)
  let rec reach dev ((name, _) as k) =
    match Hashtbl.find_opt seen k with
    | Some was_dev when (not was_dev) || dev -> ()
    | _ ->
        Hashtbl.replace seen k dev;
        let v = Hashtbl.find st.sel k in
        List.iter (fun (_, dk) -> reach dev dk) (try Hashtbl.find st.walked (name, Semver.to_string v) with Not_found -> []) in
  List.iter (fun (dev, (_, k)) -> reach dev k) roots;
  (* the walk of the chosen version: when the class moved past the version a requirement
     named, the chosen one was walked by the requirement that named it *)
  let nodes =
    Hashtbl.fold (fun ((name, _) as k) dev acc ->
        let v = Hashtbl.find st.sel k in
        let deps = List.map (fun (dn, dk) -> (dn, Hashtbl.find st.sel dk)) (try Hashtbl.find st.walked (name, Semver.to_string v) with Not_found -> []) in
        let deps = List.sort_uniq compare deps in
        let source, _, _ = Hashtbl.find st.srcs name in
        let node =
          match Hashtbl.find_opt st.locals name with
          | Some l -> { name; version = v; source; registry = ""; dir = Some l.ldir; checksum = l.lchecksum; deps; dev; flags = []; manifest = Some l.lmanifest }
          | None ->
              let reg = match source with Manifest.Registry r -> r | _ -> "" in
              let i = List.find (fun (i : Registry.info) -> Semver.equal i.version v) (p.versions reg name) in
              { name; version = v; source; registry = reg; dir = None; checksum = i.checksum; deps; dev; flags = i.flags; manifest = None } in
        node :: acc) seen [] in
  let nodes = List.sort (fun a b -> let c = compare a.name b.name in if c <> 0 then c else Semver.compare a.version b.version) nodes in
  { nodes;
    direct = List.map (fun (_, (n, k)) -> (n, Hashtbl.find st.sel k)) roots;
    classes = Hashtbl.fold (fun k cs acc -> if Hashtbl.mem seen k then (k, List.rev !cs) :: acc else acc) st.constraints [] }

(* The newest version of a class that still meets everything asked of it: where `starnite
   update` moves a package (section 3.8.6). *)
let newest (p : provider) (r : result) (n : node) : Semver.t =
  if n.registry = "" then n.version
  else
    let cs = try List.assoc (n.name, Semver.compat n.version) r.classes with Not_found -> [] in
    let ok (i : Registry.info) =
      Semver.compat i.version = Semver.compat n.version && (not (Registry.hidden i)) && Semver.compare i.version n.version >= 0
      && List.for_all (fun (c, _) -> match c with Some c -> Semver.satisfies c i.version | None -> i.version.pre = []) cs in
    List.fold_left (fun best (i : Registry.info) -> if ok i && Semver.compare i.version best > 0 then i.version else best) n.version (p.versions n.registry n.name)

(* the ways from the root to a package, for `starnite tree --why`: each a list of names *)
let why (root_name : string) (r : result) (target : string) : string list list =
  let node n v = List.find_opt (fun x -> x.name = n && Semver.equal x.version v) r.nodes in
  let label (x : node) = Printf.sprintf "%s %s" x.name (Semver.to_string x.version) in
  let out = ref [] in
  let rec go path (seen : string list) (n, v) =
    match node n v with
    | None -> ()
    | Some x ->
        let path = label x :: path in
        if n = target then out := List.rev path :: !out
        else if not (List.mem n seen) then List.iter (go path (n :: seen)) x.deps in
  List.iter (go [ root_name ] []) r.direct;
  List.rev !out
