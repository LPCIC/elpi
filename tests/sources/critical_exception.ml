(* The printer of terms turns an exception into text, unless the host declares
   it critical with Setup.set_critical_exception *)
open Elpi.API
open Sepcomp.Sepcomp_template

exception Timeout
exception Other

(* an opaque value whose printer raises the exception it contains, as a signal
   handler of the host could do while a term is printed *)
let bomb : exn Conversion.t =
  OpaqueData.declare
    {
      OpaqueData.name = "bomb";
      doc = "raises an exception when printed";
      pp = (fun _ e -> raise e);
      compare = (fun e1 e2 -> String.compare (Printexc.to_string e1) (Printexc.to_string e2));
      hash = Hashtbl.hash;
      hconsed = false;
      constants = [];
    }

let builtins =
  let open BuiltInPredicate in
  let open Notation in
  let mk name exn = BuiltIn.MLCode (Pred (name, Out (bomb, "B", Easy "makes a bomb"), fun _ ~depth:_ -> !:exn), DocAbove) in
  BuiltIn.declare ~file_name:"bomb.elpi" [ BuiltIn.MLData bomb; mk "timeout" Timeout; mk "other" Other ]

let elpi =
  Setup.init ~builtins:[ Elpi.Builtin.std_builtins; builtins ] ~file_resolver:(Parse.std_resolver ~paths:[] ()) ()

(* prints the given bomb: does the program see the exception as text? *)
let is_text name =
  let flags = Compile.default_flags in
  let program = Printf.sprintf "main :- %s B, term_to_string B S, rex.match \"EXN PRINTING\" S." name in
  let base, _ = cc ~elpi ~flags ~base:(Compile.empty_base ~elpi) 0 program in
  try_exec (query ~elpi base)

let raises exn f = match f () with (_ : bool) -> false | exception e -> e == exn

let () =
  (* by default no exception is critical *)
  assert (is_text "timeout");
  assert (is_text "other");
  Setup.set_critical_exception (function Timeout -> true | _ -> false);
  assert (raises Timeout (fun () -> is_text "timeout"));
  assert (is_text "other");
  (* the last call wins *)
  Setup.set_critical_exception (fun _ -> false);
  assert (is_text "timeout");
  print_endline "all critical exception cases ok"
