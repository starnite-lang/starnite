(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Tests of the package library (section 3.8): versions and constraints, the manifest's TOML, the
   lock file, the registry's files and its log, and resolution, whose properties are checked on
   random registries. Then every reader is given damaged input, which it must refuse with its
   own error and nothing else. *)

open Stnpkg

let passed = ref 0
let failed = ref 0

let check name ok = if ok then incr passed else begin incr failed; Printf.printf "FAIL: %s\n%!" name end

let v s = match Semver.parse s with Some v -> v | None -> failwith ("not a version: " ^ s)
let c s = match Semver.parse_constraint s with Ok c -> c | Error e -> failwith e

(* ---------- versions ---------- *)

let () =
  let order = [ "0.0.1"; "0.1.0"; "0.1.1"; "1.0.0-alpha"; "1.0.0-alpha.1"; "1.0.0-alpha.beta"; "1.0.0-beta"; "1.0.0-beta.2"; "1.0.0-beta.11"; "1.0.0-rc.1"; "1.0.0"; "1.0.1"; "1.2.0"; "1.10.0"; "2.0.0" ] in
  List.iteri (fun i a -> List.iteri (fun j b -> check (Printf.sprintf "order %s %s" a b) (compare (Semver.compare (v a) (v b)) 0 = compare i j)) order) order;
  List.iter (fun s -> check ("round trip " ^ s) (Semver.to_string (v s) = s)) order;
  check "build metadata is dropped" (Semver.equal (v "1.2.3+build.5") (v "1.2.3"));
  List.iter (fun s -> check ("not a version: " ^ s) (Semver.parse s = None))
    [ ""; "1"; "1.2"; "1.2.3.4"; "01.2.3"; "1.02.3"; "a.b.c"; "1.2.x"; "-1.2.3"; "1.2.3-"; "1.2.3-a..b"; "1.2.3 "; "1.2.99999999999" ];
  (* the table of section 3.8.2 *)
  let sat cs vs expect = check (Printf.sprintf "%s on %s" cs vs) (Semver.satisfies (c cs) (v vs) = expect) in
  sat "2.1" "2.1.0" true; sat "2.1" "2.9.9" true; sat "2.1" "2.0.9" false; sat "2.1" "3.0.0" false;
  sat "0.4" "0.4.0" true; sat "0.4" "0.4.7" true; sat "0.4" "0.5.0" false; sat "0.4" "0.3.9" false;
  sat "=2.1.4" "2.1.4" true; sat "=2.1.4" "2.1.5" false;
  sat ">=2.1, <2.5" "2.1.0" true; sat ">=2.1, <2.5" "2.4.9" true; sat ">=2.1, <2.5" "2.5.0" false; sat ">=2.1, <2.5" "2.0.0" false;
  sat "2" "2.0.0" true; sat "2" "2.7.1" true; sat "2" "3.0.0" false; sat "0" "0.9.0" true; sat "0" "1.0.0" false;
  sat "^1.2.3" "1.2.3" true; sat "^1.2.3" "1.2.2" false; sat "0.0.3" "0.0.9" true; sat "0.0.3" "0.1.0" false;
  sat ">1.0.0" "1.0.0" false; sat ">1.0.0" "1.0.1" true; sat "<=1.0.0" "1.0.0" true;
  (* a pre-release is taken only when it is asked for *)
  sat "2.1" "2.2.0-rc.1" false; sat ">=2.2.0-rc.1" "2.2.0-rc.2" true; sat ">=2.2.0-rc.1" "2.3.0-rc.1" false; sat "=1.0.0-beta" "1.0.0-beta" true;
  List.iter (fun s -> check ("not a constraint: " ^ s) (match Semver.parse_constraint s with Error _ -> true | Ok _ -> false))
    [ ""; "latest"; "=2.1"; ">="; "2.1,"; "2.1 2.2"; "~2.1"; "*" ];
  check "classes" (Semver.compat (v "2.3.4") = Semver.compat (v "2.0.0") && Semver.compat (v "0.3.1") <> Semver.compat (v "0.4.0") && Semver.compat (v "1.0.0") <> Semver.compat (v "2.0.0"))

(* ---------- TOML ---------- *)

let () =
  let open Toml in
  let t = parse "# a manifest\n[package]\nname = \"http\"   # the name\nversion = '0.4.2'\n\n[dependencies]\njson = \"2.1\"\nnet = { version = \"1.3\", effects = [\"io.net\"] }\n\"odd key\" = 1\n\n[policy]\ndependencies.min-coverage = 70\ndependencies.effect-coverage = true\nlist = [\n  1,\n  2, # two\n]\nf = 1.5\nneg = -3\nbig = 1_000\ns = \"a\\tb\\u00e9\\\"\"\n\n[[package.x]]\na = 1\n[[package.x]]\na = 2\n" in
  let tbl k = match get t k with Some (Table x) -> x | _ -> [] in
  check "toml string" (get (tbl "package") "name" = Some (String "http"));
  check "toml literal string" (get (tbl "package") "version" = Some (String "0.4.2"));
  check "toml inline table" (match get (tbl "dependencies") "net" with Some (Table n) -> get n "effects" = Some (Array [ String "io.net" ]) | _ -> false);
  check "toml quoted key" (get (tbl "dependencies") "odd key" = Some (Int 1));
  check "toml dotted key" (match get (tbl "policy") "dependencies" with Some (Table d) -> get d "min-coverage" = Some (Int 70) && get d "effect-coverage" = Some (Bool true) | _ -> false);
  check "toml array over lines" (get (tbl "policy") "list" = Some (Array [ Int 1; Int 2 ]));
  check "toml numbers" (get (tbl "policy") "f" = Some (Float 1.5) && get (tbl "policy") "neg" = Some (Int (-3)) && get (tbl "policy") "big" = Some (Int 1000));
  check "toml escapes" (get (tbl "policy") "s" = Some (String "a\tb\xc3\xa9\""));
  check "toml array of tables" (match get (tbl "package") "x" with Some (Array [ Table a; Table b ]) -> get a "a" = Some (Int 1) && get b "a" = Some (Int 2) | _ -> false);
  check "toml line numbers" (line_of (tbl "dependencies") "net" = 8);
  check "toml keeps the order written" (List.map (fun (k, _, _) -> k) t = [ "package"; "dependencies"; "policy" ]);
  let bad name text line = check ("toml refuses " ^ name) (match parse text with exception Error (l, _) -> l = line | _ -> false) in
  bad "a key twice" "a = 1\na = 2\n" 2;
  bad "a table twice" "[a]\nx = 1\n[a]\ny = 2\n" 3;
  bad "a value that is missing" "a =\n" 1;
  bad "a string that does not end" "a = \"abc\n" 1;
  bad "a bare word" "a = abc\n" 1;
  bad "text after a value" "a = 1 2\n" 1;
  bad "a table over a value" "a = 1\n[a]\n" 2;
  bad "an inline table extended" "a = { b = 1 }\na.c = 2\n" 2;
  bad "an unknown escape" "a = \"\\q\"\n" 1;
  bad "a multi-line string" "a = \"\"\"x\"\"\"\n" 1;
  bad "a header that does not end" "[a\n" 1;
  bad "nesting too deep" ("a = " ^ String.make 100 '[' ^ String.make 100 ']' ^ "\n") 1;
  bad "a leading zero" "a = 012\n" 1;
  bad "an underscore alone" "a = _\n" 1;
  bad "a key of very many parts" (String.concat "." (List.init 200000 (fun _ -> "a")) ^ " = 1\n") 1;
  check "toml: a table of many keys" (
    let n = 50000 in
    let t0 = Unix.gettimeofday () in
    let t = parse ("[t]\n" ^ String.concat "" (List.init n (fun i -> Printf.sprintf "k%d = %d\n" i i))) in
    (match get t "t" with Some (Table x) -> List.length x = n && get x "k49999" = Some (Int 49999) | _ -> false) && Unix.gettimeofday () -. t0 < 5.0);
  bad "a key twice in a table of many" ("[t]\n" ^ String.concat "" (List.init 100 (fun i -> Printf.sprintf "k%d = %d\n" i i)) ^ "k7 = 0\n") 102;
  bad "a sign alone" "a = -\n" 1;
  check "toml quote round trip" (List.for_all (fun s -> get (parse ("a = " ^ quote s ^ "\n")) "a" = Some (String s)) [ ""; "plain"; "with \"quotes\" and \\"; "tab\tnl\n"; "\001\127"; "caf\xc3\xa9" ])

(* ---------- the manifest ---------- *)

let spec_manifest =
  "[package]\nname = \"http\"\nversion = \"0.4.2\"\nlicense = \"MIT OR Apache-2.0\"\ndescription = \"HTTP/1.1 client\"\nrepository = \"https://github.com/starnite-lang/http\"\n\n\
   [dependencies]\njson = \"2.1\"\nnet = { version = \"1.3\", effects = [\"io.net\"] }\nimage = { version = \"0.8\", trusted = \"deny\" }\nutil = { path = \"../util\" }\nfork = { git = \"https://github.com/someone/fork\", rev = \"a1b2c3d\" }\n\n\
   [dev-dependencies]\ntestdata = \"0.2\"\n\n[policy]\ndependencies.min-coverage = 70          # line coverage, percent\ndependencies.min-mutation = 50          # mutation score, percent\ndependencies.effect-coverage = true\n"

let () =
  let m = Manifest.parse ~file:"starnite.toml" spec_manifest in
  check "manifest: the package" (m.name = "http" && Semver.to_string m.version = "0.4.2" && m.license = "MIT OR Apache-2.0");
  let dep n = List.find (fun (d : Manifest.dep) -> d.name = n) m.deps in
  check "manifest: a version" ((dep "json").source = Manifest.Registry "default" && (Option.get (dep "json").req).text = "2.1");
  check "manifest: effects" ((dep "net").effects = Some [ "io.net" ] && (dep "json").effects = None);
  check "manifest: trusted" ((dep "image").trusted_deny && not (dep "net").trusted_deny);
  check "manifest: path" ((dep "util").source = Manifest.Path "../util" && (dep "util").req = None);
  check "manifest: git" ((dep "fork").source = Manifest.Git ("https://github.com/someone/fork", "a1b2c3d"));
  check "manifest: dev" (List.map (fun (d : Manifest.dep) -> d.name) m.dev_deps = [ "testdata" ]);
  check "manifest: policy" (m.policy = { Manifest.min_coverage = Some 70; min_mutation = Some 50; effect_coverage = true });
  check "manifest: lines" ((dep "net").line = 10);
  (* edits leave every other byte alone *)
  let t1 = Manifest.set_dep spec_manifest ~section:"dependencies" "extra" "\"1.0\"" in
  check "set_dep adds a line at the end of its section" (
    let lines = String.split_on_char '\n' t1 and old = String.split_on_char '\n' spec_manifest in
    List.length lines = List.length old + 1 && List.filter (fun l -> l <> "extra = \"1.0\"") lines = old
    && (let rec after = function "fork = { git = \"https://github.com/someone/fork\", rev = \"a1b2c3d\" }" :: "extra = \"1.0\"" :: _ -> true | _ :: r -> after r | [] -> false in after lines));
  let t2 = Manifest.set_dep t1 ~section:"dependencies" "json" "\"2.4.0\"" in
  check "set_dep replaces a line in place" (List.length (String.split_on_char '\n' t2) = List.length (String.split_on_char '\n' t1)
                                              && (Option.get (List.find (fun (d : Manifest.dep) -> d.name = "json") (Manifest.parse ~file:"m" t2).deps).req).text = "2.4.0");
  check "remove_dep undoes set_dep" (Manifest.remove_dep t1 ~section:"dependencies" "extra" = Some spec_manifest);
  check "remove_dep of what is not there" (Manifest.remove_dep spec_manifest ~section:"dependencies" "nosuch" = None);
  check "remove_dep stays in its section" (Manifest.remove_dep spec_manifest ~section:"dependencies" "testdata" = None);
  let bare = "[package]\nname = \"a\"\nversion = \"1.0.0\"" in
  check "set_dep makes the section" ((Manifest.parse ~file:"m" (Manifest.set_dep bare ~section:"dev-dependencies" "x" "\"1\"")).dev_deps <> []);
  check "fingerprint ignores what resolution does not read" (
    Manifest.fingerprint m = Manifest.fingerprint (Manifest.parse ~file:"m" (Manifest.set_dep spec_manifest ~section:"package" "description" "\"other\"")));
  check "fingerprint follows the policy" (Manifest.fingerprint m <> Manifest.fingerprint { m with policy = { m.policy with min_coverage = Some 90 } });
  check "fingerprint follows a constraint" (Manifest.fingerprint m <> Manifest.fingerprint (Manifest.parse ~file:"m" t2));
  List.iter (fun n -> check ("name refused: " ^ n) (not (Manifest.name_ok n))) [ ""; "Http"; "my-pkg"; "9lives"; "a.b"; "core"; "_x"; String.make 65 'a'; "a b" ];
  List.iter (fun n -> check ("name taken: " ^ n) (Manifest.name_ok n)) [ "a"; "http"; "json2"; "my_pkg" ]

(* ---------- capability summaries ---------- *)

let () =
  let a = Caps.normal { Caps.fns = [ ("json.parse", [ "io.fs" ]); ("json.pure", []) ]; trusted = []; links = [] } in
  let b = Caps.normal { Caps.fns = [ ("json.parse", [ "io.fs"; "io.net" ]); ("json.load", [ "io" ]) ]; trusted = [ "json.fast.scan" ]; links = [ "simdjson" ] } in
  check "caps: pure functions are left out" (a.fns = [ ("json.parse", [ "io.fs" ]) ]);
  check "caps: widenings" (Caps.widenings ~old:a b = [ "json.load gains effect io"; "json.parse gains effect io.net"; "gains trusted function json.fast.scan"; "gains linked library simdjson" ]);
  check "caps: only what is reached" (Caps.widenings ~reached:(fun f -> f = "json.parse") ~old:a b |> List.filter (fun l -> String.length l > 4 && String.sub l 0 4 = "json") = [ "json.parse gains effect io.net" ]);
  check "caps: nothing gained" (Caps.widenings ~old:b a = [] && Caps.widenings ~old:a a = []);
  check "caps: io holds its parts" (Caps.widenings ~old:{ a with fns = [ ("json.parse", [ "io" ]) ] } { a with fns = [ ("json.parse", [ "io.net" ]) ] } = []);
  check "caps: text round trip" (Caps.of_text (Caps.to_text b) = Ok b && Caps.of_text "" = Ok Caps.empty);
  check "caps: text refused" (match Caps.of_text "fn\tx\n" with Error _ -> true | Ok _ -> false);
  check "caps: describe" (Caps.describe Caps.empty = "pure" && Caps.describe b = "trusted (1 function), links simdjson, performs io, io.fs, io.net")

(* ---------- the lock file ---------- *)

let rng = Random.State.make [| 20261227 |]
let rint n = Random.State.int rng n
let pick l = List.nth l (rint (List.length l))

let random_lock () : Lockfile.t =
  let n = rint 12 in
  let entry i =
    let name = Printf.sprintf "p%d" i in
    let source = pick [ Manifest.Registry "default"; Manifest.Registry "other"; Manifest.Path "../x y"; Manifest.Git ("https://example.invalid/r#frag", "abc1234") ] in
    { Lockfile.name; version = { Semver.major = rint 3; minor = rint 5; patch = rint 5; pre = (if rint 5 = 0 then [ "rc"; "1" ] else []) };
      source; checksum = (match source with Manifest.Path _ -> "" | _ -> Sha256.string name);
      deps = List.init (rint 3) (fun j -> (Printf.sprintf "p%d" (i + j + 1), { Semver.major = 1; minor = j; patch = 0; pre = [] }));
      dev = rint 4 = 0;
      caps = Caps.normal { Caps.fns = List.init (rint 3) (fun j -> (Printf.sprintf "%s.f%d" name j, pick [ [ "io" ]; [ "io.fs"; "io.net" ] ])); trusted = (if rint 5 = 0 then [ name ^ ".t" ] else []); links = (if rint 5 = 0 then [ "z" ] else []) };
      accepted = (if rint 4 = 0 then [ name ^ ".f0 gains effect io (accepted by \"a\" on 2026-12-27)" ] else []);
      manifest = (match source with Manifest.Path _ -> Sha256.string "m" | _ -> "") } in
  { Lockfile.fingerprint = Sha256.string (string_of_int n); packages = List.init n entry }

let () =
  for i = 1 to 200 do
    let l = random_lock () in
    let text = Lockfile.to_text l in
    let back = Lockfile.parse ~file:"starnite.lock" text in
    check (Printf.sprintf "lock round trip %d" i) (Lockfile.to_text back = text && back.fingerprint = l.fingerprint && List.length back.packages = List.length l.packages)
  done;
  check "an empty lock" (Lockfile.to_text (Lockfile.parse ~file:"l" (Lockfile.to_text Lockfile.empty)) = Lockfile.to_text Lockfile.empty);
  let refused text = match Lockfile.parse ~file:"l" text with exception Diag.Error d -> d.code = "E1100" | _ -> false in
  check "lock: a later version is refused" (refused "version = 2\n");
  check "lock: no version" (refused "manifest = \"\"\n");
  check "lock: a package without a checksum" (refused "version = 1\n[[package]]\nname = \"a\"\nversion = \"1.0.0\"\nsource = \"registry+default\"\n");
  check "lock: a source that is not one" (refused ("version = 1\n[[package]]\nname = \"a\"\nversion = \"1.0.0\"\nsource = \"ftp+x\"\nchecksum = \"" ^ Sha256.string "" ^ "\"\n"))

(* ---------- the registry's files ---------- *)

let tmp =
  let d = Filename.concat (Filename.get_temp_dir_name ()) (Printf.sprintf "starnite-pkg-unit-%d" (Unix.getpid ())) in
  Fsutil.rm_rf d; Fsutil.mkdirs d; at_exit (fun () -> Fsutil.rm_rf d); d

let () =
  let root = Filename.concat tmp "reg" in
  Registry.create root;
  let r = Registry.open_ ~name:"default" root in
  let info vs deps flags = { Registry.version = v vs; checksum = Sha256.string vs; size = 10; flags; deps = Lazy.from_val (List.map (fun (n, cs) -> (n, c cs)) deps) } in
  let add name i = Registry.add r ~name ~info:i ~archive:"archive" ~caps:Caps.empty ~api:"" ~meta:[ ("review", "published") ] ~who:"t" ~date:"2026-12-27" in
  add "json" (info "2.1.0" [ ("util", "1.0"); ("fmt", ">=1.2, <1.5") ] []);
  add "json" (info "2.0.0" [] []);
  add "a" (info "1.0.0" [] []);
  check "index: versions come back lowest first" (List.map (fun (i : Registry.info) -> Semver.to_string i.version) (Registry.versions r "json") = [ "2.0.0"; "2.1.0" ]);
  check "index: dependencies round trip" (match Registry.find r "json" (v "2.1.0") with Some i -> List.map (fun (n, (x : Semver.constr)) -> (n, x.text)) (Lazy.force i.deps) = [ ("util", "1.0"); ("fmt", ">=1.2, <1.5") ] | None -> false);
  check "index: an unknown package has no versions" (Registry.versions r "nosuch" = [] && Registry.versions r "../etc" = []);
  check "index: a one-letter name has a place" (Registry.versions r "a" <> []);
  check "index: names" (Registry.names r = [ "a"; "json" ]);
  let cp = Caps.normal { Caps.fns = [ ("z.f", [ "io" ]) ]; trusted = []; links = [] } in
  Registry.add r ~name:"z" ~info:(info "1.0.0" [] []) ~archive:"archive" ~caps:cp ~api:"fn\tz.f\t() -> Int ! io\n" ~meta:[ ("review", "published"); ("reason", "one\n[api]\ntwo") ] ~who:"t" ~date:"2026-12-27";
  check "the parts of a version's meta file come back apart" (
    Registry.caps r "z" (v "1.0.0") = cp && Registry.api r "z" (v "1.0.0") = Some "fn\tz.f\t() -> Int ! io\n"
    && Registry.meta r "z" (v "1.0.0") = [ ("review", "published"); ("reason", "one [api] two") ]
    && Registry.caps r "json" (v "2.1.0") = Caps.empty && Registry.api r "json" (v "2.1.0") = Some "" && Registry.api r "json" (v "9.0.0") = None);
  check "a version is never published twice" (match add "json" (info "2.1.0" [] []) with exception Diag.Error d -> d.code = "E1108" | _ -> false);
  Registry.set_flag r ~name:"json" ~version:(v "2.0.0") ~flag:"yanked" ~on:true ~who:"t" ~date:"2026-12-27";
  check "yank hides a version" (match Registry.find r "json" (v "2.0.0") with Some i -> Registry.hidden i | None -> false);
  Registry.set_flag r ~name:"json" ~version:(v "2.0.0") ~flag:"yanked" ~on:true ~who:"t" ~date:"2026-12-27";
  check "the log records each change once" (match Registry.log_read r with Ok l -> List.map (fun (e : Registry.log_entry) -> e.action) l = [ "publish"; "publish"; "publish"; "publish"; "yanked" ] | Error _ -> false);
  (* a line of the log changed, taken out or put in is found *)
  let log = Fsutil.read_file (Registry.log_path r) in
  let lines = List.filter (fun l -> l <> "") (String.split_on_char '\n' log) in
  let with_log ls = Fsutil.write_atomic (Registry.log_path r) (String.concat "" (List.map (fun l -> l ^ "\n") ls)) in
  let broken () = match Registry.log_read r with Error _ -> true | Ok _ -> false in
  with_log (List.mapi (fun i l -> if i = 1 then String.concat "\t" (List.mapi (fun j f -> if j = 4 then Sha256.string "other" else f) (String.split_on_char '\t' l)) else l) lines);
  check "log: a changed checksum is found" (broken ());
  with_log (List.filteri (fun i _ -> i <> 1) lines);
  check "log: a line taken out is found" (broken ());
  with_log (List.filteri (fun i _ -> i < 4) lines);
  check "log: an end cut off still reads, and no longer has the yank" (match Registry.log_read r with Ok l -> List.length l = 4 | Error _ -> false);
  with_log lines;
  with_log [ "1\ta\tb\tc\td\te\tf\tg" ];
  check "log: a line that is too short is found, not read past" (broken ());
  with_log lines;
  check "log: restored" (not (broken ()));
  check "a directory that is not a registry" (match Registry.open_ ~name:"x" tmp with exception Diag.Error d -> d.code = "E1115" | _ -> false);
  check "a registry on the network is refused plainly" (match Registry.open_ ~name:"x" "https://starnite.dev" with exception Diag.Error d -> d.code = "E1115" | _ -> false)

(* ---------- resolution ---------- *)

(* a registry in memory: package -> versions, lowest first *)
type world = (string, Registry.info list) Hashtbl.t

let provider (w : world) : Resolve.provider =
  { Resolve.versions = (fun _ name -> try Registry.index_of_infos (Hashtbl.find w name) with Not_found -> Registry.no_index);
    local = (fun _ ~base:_ name -> Diag.fail "E1107" "no local package %s" name) }

let world (l : (string * (string * (string * string) list) list) list) : world =
  let w = Hashtbl.create 16 in
  List.iter (fun (name, versions) ->
      Hashtbl.replace w name (List.sort (fun (a : Registry.info) b -> Semver.compare a.version b.version)
                                (List.map (fun (vs, deps) -> { Registry.version = v vs; checksum = Sha256.string (name ^ vs); size = 0; flags = []; deps = Lazy.from_val (List.map (fun (n, cs) -> (n, c cs)) deps) }) versions))) l;
  w

let root_of (deps : (string * string) list) : Manifest.t =
  let text = "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\n" ^ String.concat "" (List.map (fun (n, cs) -> Printf.sprintf "%s = \"%s\"\n" n cs) deps) in
  Manifest.parse ~file:"starnite.toml" text

let chosen (r : Resolve.result) = List.map (fun (n : Resolve.node) -> n.name ^ " " ^ Semver.to_string n.version) r.nodes

let resolve ?(floors = []) w deps = Resolve.resolve (provider w) ~root:(root_of deps) ~floors

let () =
  let w = world [
      ("util", [ ("1.0.0", []); ("1.1.0", []); ("1.2.0", []); ("2.0.0", []) ]);
      ("json", [ ("2.1.0", [ ("util", "1.0") ]); ("2.2.0", [ ("util", "1.1") ]) ]);
      ("fmt", [ ("1.0.0", [ ("util", "1.1") ]) ]);
      ("strict", [ ("1.0.0", [ ("util", ">=1.0, <1.1") ]) ]);
      ("two", [ ("1.0.0", [ ("util", "2.0") ]) ]);
      ("loop_a", [ ("1.0.0", [ ("loop_b", "1.0") ]) ]);
      ("loop_b", [ ("1.0.0", [ ("loop_a", "1.0") ]) ]) ] in
  check "the lowest version that meets the constraint" (chosen (resolve w [ ("json", "2.1") ]) = [ "json 2.1.0"; "util 1.0.0" ]);
  check "the highest of the lowest versions asked for" (chosen (resolve w [ ("json", "2.1"); ("fmt", "1.0") ]) = [ "fmt 1.0.0"; "json 2.1.0"; "util 1.1.0" ]);
  check "two major versions coexist" (chosen (resolve w [ ("fmt", "1.0"); ("two", "1.0") ]) = [ "fmt 1.0.0"; "two 1.0.0"; "util 1.1.0"; "util 2.0.0" ]);
  check "a cycle of packages ends" (chosen (resolve w [ ("loop_a", "1.0") ]) = [ "loop_a 1.0.0"; "loop_b 1.0.0" ]);
  check "no version meets every constraint" (match resolve w [ ("strict", "1.0"); ("fmt", "1.0") ] with
      | exception Diag.Error d -> d.code = "E1102" && List.mem "strict 1.0.0 requires util \">=1.0, <1.1\"" d.notes && List.mem "fmt 1.0.0 requires util \"1.1\"" d.notes
      | _ -> false);
  (* json 2.1.0 is named on the way and wants util below 1.1; json 2.2.0 is what is built *)
  let w2 = world [ ("util", [ ("1.0.0", []); ("1.1.0", []) ]); ("json", [ ("2.1.0", [ ("util", ">=1.0, <1.1") ]); ("2.2.0", [ ("util", "1.1") ]) ]); ("fmt", [ ("1.0.0", [ ("json", "2.2") ]) ]) ] in
  check "a version named on the way makes no conflict" (chosen (resolve w2 [ ("json", "2.1"); ("fmt", "1.0") ]) = [ "fmt 1.0.0"; "json 2.2.0"; "util 1.1.0" ]);
  check "a package that is not there" (match resolve w [ ("nosuch", "1.0") ] with exception Diag.Error d -> d.code = "E1103" | _ -> false);
  check "a version that is not there" (match resolve w [ ("util", "3.0") ] with exception Diag.Error d -> d.code = "E1102" | _ -> false);
  (* a lock: what was chosen stays chosen, and a floor the manifest no longer allows gives way *)
  check "a floor keeps a version" (chosen (resolve ~floors:[ ("util", v "1.2.0") ] w [ ("json", "2.1") ]) = [ "json 2.1.0"; "util 1.2.0" ]);
  check "a floor of another class is not a floor" (chosen (resolve ~floors:[ ("util", v "2.0.0") ] w [ ("json", "2.1") ]) = [ "json 2.1.0"; "util 1.0.0" ]);
  check "a floor the manifest no longer allows gives way" (chosen (resolve ~floors:[ ("util", v "1.2.0") ] w [ ("util", ">=1.0, <1.2") ]) = [ "util 1.0.0" ]);
  (* yanked versions *)
  let yank name vs = Hashtbl.replace w name (List.map (fun (i : Registry.info) -> if Semver.equal i.version (v vs) then { i with flags = [ "yanked" ] } else i) (Hashtbl.find w name)) in
  yank "util" "1.0.0";
  check "a yanked version is passed over" (chosen (resolve w [ ("json", "2.1") ]) = [ "json 2.1.0"; "util 1.1.0" ]);
  check "a lock that has a yanked version keeps it" (chosen (resolve ~floors:[ ("util", v "1.0.0") ] w [ ("json", "2.1") ]) = [ "json 2.1.0"; "util 1.0.0" ]);
  (* newest: where update moves a package *)
  let r = resolve w [ ("json", "2.1"); ("util", ">=1.0, <1.2") ] in
  let node n = List.find (fun (x : Resolve.node) -> x.name = n) r.nodes in
  check "newest stays inside every constraint" (Semver.to_string (Resolve.newest (provider w) r (node "util")) = "1.1.0" && Semver.to_string (Resolve.newest (provider w) r (node "json")) = "2.2.0");
  (* a pin below what the lock has: the floor gives way for the package, not for one requirement *)
  let w3 = world [ ("util", [ ("1.0.0", []); ("1.1.0", []); ("1.2.0", []) ]); ("json", [ ("2.3.0", [ ("util", "1.1") ]) ]) ] in
  check "a pin below the lock's version is still answered" (chosen (resolve ~floors:[ ("util", v "1.2.0"); ("json", v "2.3.0") ] w3 [ ("json", "2.3"); ("util", "=1.1.0") ]) = [ "json 2.3.0"; "util 1.1.0" ]);
  check "in_range takes a pre-release" (Semver.in_range (c "<1.3.0") (v "1.3.0-rc.1") && not (Semver.satisfies (c "<1.3.0") (v "1.3.0-rc.1")))

(* random registries *)
let random_world () : world * (string * string) list =
  let n = 2 + rint 10 in
  let name i = Printf.sprintf "p%d" i in
  let versions () = List.sort_uniq compare (List.init (1 + rint 6) (fun _ -> Printf.sprintf "%d.%d.%d" (1 + rint 2) (rint 3) (rint 2))) in
  let constr () =
    let ma = 1 + rint 2 and mi = rint 3 in
    match rint 6 with
    | 0 -> Printf.sprintf "%d" ma
    | 1 -> Printf.sprintf "=%d.%d.%d" ma mi (rint 2)
    | 2 -> Printf.sprintf ">=%d.%d, <%d.%d" ma mi ma (mi + 1 + rint 2)
    | 3 -> Printf.sprintf ">=%d.%d" ma mi
    | _ -> Printf.sprintf "%d.%d" ma mi in
  (* mostly downwards, so most worlds have an answer; sometimes any package, so cycles are met *)
  let dep i = let j = if rint 8 = 0 then rint n else i + 1 + rint (max 1 (n - i - 1)) in if j < n && j <> i then Some (name j, constr ()) else None in
  let w = world (List.init n (fun i -> (name i, List.map (fun vs -> (vs, List.sort_uniq compare (List.filter_map (fun _ -> dep i) (List.init (rint 3) Fun.id)) |> List.fold_left (fun acc (n, c) -> if List.mem_assoc n acc then acc else (n, c) :: acc) [])) (versions ())))) in
  let roots = List.sort_uniq compare (List.init (1 + rint 3) (fun _ -> rint n)) in
  (w, List.map (fun i -> (name i, constr ())) roots)

let () =
  let solved = ref 0 and refused = ref 0 in
  for case = 1 to 3000 do
    let w, roots = random_world () in
    let tag s = Printf.sprintf "random registry %d: %s" case s in
    match resolve w roots with
    | exception Diag.Error d -> incr refused; check (tag "refused with a code of its own") (List.mem d.code [ "E1102"; "E1103" ])
    | exception e -> check (tag ("exception " ^ Printexc.to_string e)) false
    | r ->
        incr solved;
        let version_of name cls = List.find_opt (fun (n : Resolve.node) -> n.name = name && Semver.compat n.version = cls) r.nodes in
        let meets name (cs : Semver.constr) = List.exists (fun (n : Resolve.node) -> n.name = name && Semver.satisfies cs n.version) r.nodes in
        (* every requirement of the root and of every chosen version is met by a chosen version *)
        check (tag "the root's requirements are met") (List.for_all (fun (n, cs) -> meets n (c cs)) roots);
        check (tag "the requirements of what was chosen are met")
          (List.for_all (fun (n : Resolve.node) ->
               let info = List.find (fun (i : Registry.info) -> Semver.equal i.version n.version) (Hashtbl.find w n.name) in
               List.for_all (fun (dn, dc) -> meets dn dc) (Lazy.force info.deps)
               && List.for_all (fun (dn, dv) -> version_of dn (Semver.compat dv) <> None) n.deps) r.nodes);
        check (tag "one version of a class") (List.for_all (fun (n : Resolve.node) -> List.length (List.filter (fun (m : Resolve.node) -> m.name = n.name && Semver.compat m.version = Semver.compat n.version) r.nodes) = 1) r.nodes);
        (* minimal: nothing is higher than some requirement made it. Each chosen version is the
           lowest one that meets one of the constraints laid on its class *)
        check (tag "nothing is newer than a requirement made it")
          (List.for_all (fun (n : Resolve.node) ->
               (* every constraint anyone lays on the package: the root, and any version of any
                  package, since one that was named on the way counts too *)
               let cs = List.filter_map (fun (rn, rc) -> if rn = n.name then Some (c rc) else None) roots
                        @ Hashtbl.fold (fun _ vs acc -> List.concat_map (fun (i : Registry.info) -> List.filter_map (fun (dn, dc) -> if dn = n.name then Some dc else None) (Lazy.force i.deps)) vs @ acc) w [] in
               List.exists (fun cc ->
                   match List.find_opt (fun (i : Registry.info) -> Semver.satisfies cc i.version) (Hashtbl.find w n.name) with
                   | Some i -> Semver.equal i.version n.version
                   | None -> false) cs) r.nodes);
        check (tag "what the build asks of a class is what its version meets")
          (List.for_all (fun (n : Resolve.node) ->
               let cs = try List.assoc (n.name, Semver.compat n.version) r.classes with Not_found -> [] in
               cs <> [] && List.for_all (fun (cc, _) -> match cc with Some cc -> Semver.satisfies cc n.version | None -> true) cs) r.nodes);
        (* the same whatever order the root names its dependencies in *)
        check (tag "the order of the manifest does not matter") (chosen (resolve w (List.rev roots)) = chosen r);
        (* a version published later, above every other, changes nothing *)
        let w' = Hashtbl.copy w in
        Hashtbl.iter (fun name vs -> Hashtbl.replace w' name (vs @ [ { (List.hd vs) with Registry.version = v "9.9.9"; deps = Lazy.from_val [] }; { (List.hd vs) with Registry.version = v "2.99.0"; deps = Lazy.from_val [] }; { (List.hd vs) with Registry.version = v "1.99.0"; deps = Lazy.from_val [] } ]
                                                              |> List.sort (fun (a : Registry.info) b -> Semver.compare a.version b.version))) w;
        let latest = Hashtbl.copy w in
        Hashtbl.iter (fun name vs -> Hashtbl.replace latest name (vs @ [ { (List.hd vs) with Registry.version = v "9.9.9"; deps = Lazy.from_val [] } ])) w;
        (* (a version published below one that is there, as 1.99.0 is here, can be the new lowest
           one of an open range such as >=1.2: that is what a lock file is for) *)
        check (tag "a version published later, above the others, changes nothing") (chosen (resolve latest roots) = chosen r);
        (* with its own result as the lock, resolution gives the same again, on the registry as it was and as it is later *)
        let floors = List.map (fun (n : Resolve.node) -> (n.name, n.version)) r.nodes in
        check (tag "a lock holds") (chosen (resolve ~floors w roots) = chosen r && chosen (resolve ~floors w' roots) = chosen r);
        (* update: the newest allowed versions still meet everything *)
        let p = provider w' in
        let raised = List.map (fun (n : Resolve.node) -> (n.name, Resolve.newest p (resolve w' roots) n)) r.nodes in
        (match resolve ~floors:raised w' roots with
         | exception Diag.Error d -> check (tag "an update that cannot be made says so") (List.mem d.code [ "E1102"; "E1103" ])
         | r2 -> check (tag "after an update the root's requirements are met") (List.for_all (fun (n, cs) -> List.exists (fun (x : Resolve.node) -> x.name = n && Semver.satisfies (c cs) x.version) r2.nodes) roots))
  done;
  check (Printf.sprintf "random registries: both answers were met often (%d solved, %d refused)" !solved !refused) (!solved > 500 && !refused > 100)

(* ---------- damaged input ---------- *)

let mutate (s : string) : string =
  let b = Bytes.of_string s in
  let n = Bytes.length b in
  if n = 0 then "\000"
  else
    match rint 6 with
    | 0 -> Bytes.set b (rint n) (Char.chr (rint 256)); Bytes.to_string b
    | 1 -> let i = rint n in String.sub s 0 i
    | 2 -> let i = rint n and l = rint 8 in String.sub s 0 i ^ String.sub s (min n (i + l)) (n - min n (i + l))
    | 3 -> let i = rint n in String.sub s 0 i ^ pick [ "\""; "["; "]"; "{"; "}"; "="; "\n"; "\t"; "\\"; "#"; ","; "."; "'"; "[["; "9999999999999999999"; "\xff\xfe" ] ^ String.sub s i (n - i)
    | 4 -> let i = rint n and j = rint n in let x = Bytes.get b i in Bytes.set b i (Bytes.get b j); Bytes.set b j x; Bytes.to_string b
    | _ -> let i = rint n and l = rint 40 in let piece = String.sub s i (min l (n - i)) in String.sub s 0 i ^ piece ^ piece ^ String.sub s i (n - i)

let () =
  let index_line = Registry.line_of { Registry.version = v "2.1.0"; checksum = Sha256.string "x"; size = 316; flags = [ "yanked" ]; deps = Lazy.from_val [ ("util", c "1.0"); ("fmt", c ">=1.2, <1.5") ] } in
  let lock_text = Lockfile.to_text (random_lock ()) ^ Lockfile.to_text { (random_lock ()) with fingerprint = "" } in
  let caps_text = "fn\tjson.parse\tio.fs,io.net\ntrusted\tjson.fast.scan\nlink\tsimdjson\n" in
  let escaped = ref 0 in
  let safe what f =
    match f () with
    | _ -> ()
    | exception Diag.Error _ -> ()
    | exception Toml.Error _ -> ()
    | exception e -> incr escaped; if !escaped <= 5 then Printf.printf "FAIL: %s let %s escape\n%!" what (Printexc.to_string e) in
  let rounds = match Sys.getenv_opt "STNPKG_FUZZ" with Some n -> (try int_of_string n with Failure _ -> 1) | None -> 1 in
  for _ = 1 to 20000 * rounds do
    let twice s = if rint 3 = 0 then mutate (mutate s) else mutate s in
    safe "the TOML reader" (fun () -> ignore (Toml.parse (twice spec_manifest)));
    safe "the manifest reader" (fun () -> ignore (Manifest.parse ~file:"m" (twice spec_manifest)));
    safe "the lock reader" (fun () -> ignore (Lockfile.parse ~file:"l" (twice lock_text)));
    safe "the index reader" (fun () -> ignore (Registry.parse_line ~file:"i" ~line:1 (twice index_line)));
    safe "the summary reader" (fun () -> ignore (Caps.of_text (twice caps_text)));
    safe "the constraint reader" (fun () -> ignore (Semver.parse_constraint (twice ">=2.1.0-rc.1, <2.5")));
    safe "the manifest editor" (fun () -> ignore (Manifest.set_dep (twice spec_manifest) ~section:"dependencies" "json" "\"1\""); ignore (Manifest.remove_dep (twice spec_manifest) ~section:"dependencies" "json"))
  done;
  check "damaged input is refused with the reader's own error" (!escaped = 0)

let () =
  Printf.printf "%d passed, %d failed\n" !passed !failed;
  exit (if !failed = 0 then 0 else 1)
