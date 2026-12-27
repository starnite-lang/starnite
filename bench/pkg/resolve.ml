(* SPDX-License-Identifier: GPL-3.0-or-later *)
(* Resolution on a registry of a size worth measuring (section 3.8.2).

     resolve.exe make <dir> <packages> <versions each>   write the index of a registry
     resolve.exe run <dir> <packages> <roots>            resolve an application against it, once,
                                                         then write its lock file and read it back

   Each `run` is a process of its own, so that the time is that of a registry read from disk
   for the first time by the process and the memory is that of one resolution (bench/pkg/run.sh
   measures both from outside). *)

open Stnpkg

let now = Unix.gettimeofday

let best ?(runs = 5) f =
  let b = ref infinity and r = ref None in
  for _ = 1 to runs do
    let t = now () in
    let x = f () in
    let d = now () -. t in
    if d < !b then b := d;
    r := Some x
  done;
  (!b, Option.get !r)

let rec du path =
  match Unix.lstat path with
  | { Unix.st_kind = Unix.S_DIR; _ } -> Array.fold_left (fun a n -> a + du (Filename.concat path n)) 0 (Sys.readdir path)
  | st -> st.Unix.st_size
  | exception Unix.Unix_error _ -> 0

let name i = Printf.sprintf "pkg%05d" i

let make dir packages versions =
  let rng = Random.State.make [| 3 |] in
  Registry.create dir;
  let r = Registry.open_ ~name:"default" dir in
  let constr s = match Semver.parse_constraint s with Ok c -> c | Error e -> failwith e in
  (* versions 1.0.0 to 1.k.0 and as many of 2.x; each depends on up to six packages after it *)
  for i = 0 to packages - 1 do
    let infos = List.init versions (fun k ->
        let version = { Semver.major = 1 + (k * 2 / versions); minor = k mod (max 1 (versions / 2)); patch = 0; pre = [] } in
        let ndeps = if i >= packages - 1 then 0 else Random.State.int rng 7 in
        let deps = List.sort_uniq compare (List.init ndeps (fun _ -> i + 1 + Random.State.int rng (min 400 (packages - i - 1)))) in
        { Registry.version; checksum = Sha256.string (name i ^ Semver.to_string version); size = 4096; flags = [];
          deps = Lazy.from_val (List.map (fun j -> (name j, constr (Printf.sprintf "%d.%d" (1 + Random.State.int rng 2) (Random.State.int rng (max 1 (versions / 4)))))) deps) }) in
    Registry.write_index r (name i) infos
  done;
  let index_bytes = du (Filename.concat dir "index") in
  Printf.printf "index: %d packages, %d versions each: %.1f MiB on disk, %.0f bytes a version\n"
    packages versions (float_of_int index_bytes /. 1048576.0) (float_of_int index_bytes /. float_of_int (packages * versions))

let run dir packages roots =
  let manifest =
    Manifest.parse ~file:"starnite.toml"
      ("[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\n"
       ^ String.concat "" (List.init roots (fun k -> Printf.sprintf "%s = \"1.0\"\n" (name (k * (packages / (4 * roots)))))) ) in
  let r = Registry.open_ ~name:"default" dir in
  let provider = { Resolve.versions = (fun _ n -> Registry.index r n); local = (fun _ ~base:_ n -> failwith n) } in
  let t = now () in
  let result = Resolve.resolve provider ~root:manifest ~floors:[] in
  let cold = now () -. t in
  let n = List.length result.nodes in
  let floors = List.map (fun (x : Resolve.node) -> (x.name, x.version)) result.nodes in
  let relock, again = best ~runs:3 (fun () -> Resolve.resolve provider ~root:manifest ~floors) in
  assert (List.map (fun (x : Resolve.node) -> (x.name, x.version)) again.nodes = floors);
  Printf.printf "resolve: %d roots reach %d packages: %.1f ms from the index on disk, %.1f ms again against its own lock\n" roots n (cold *. 1000.0) (relock *. 1000.0);
  let lock = { Lockfile.fingerprint = Manifest.fingerprint manifest;
               packages = List.map (fun (x : Resolve.node) -> { Lockfile.name = x.name; version = x.version; source = x.source; checksum = x.checksum; deps = x.deps;
                                                                 dev = false; caps = Caps.empty; accepted = []; manifest = "" }) result.nodes } in
  let wt, text = best (fun () -> Lockfile.to_text lock) in
  let rt, back = best (fun () -> Lockfile.parse ~file:"starnite.lock" text) in
  assert (List.length back.packages = n);
  Printf.printf "lock: %d packages in %.1f KiB, %.0f bytes a package: written in %.2f ms, read in %.2f ms\n"
    n (float_of_int (String.length text) /. 1024.0) (float_of_int (String.length text) /. float_of_int (max 1 n)) (wt *. 1000.0) (rt *. 1000.0)

let () =
  match Array.to_list Sys.argv with
  | [ _; "make"; dir; p; v ] -> make dir (int_of_string p) (int_of_string v)
  | [ _; "run"; dir; p; r ] -> run dir (int_of_string p) (int_of_string r)
  | _ -> prerr_endline "usage: resolve.exe make <dir> <packages> <versions> | run <dir> <packages> <roots>"; exit 2
