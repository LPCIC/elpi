(* elpi: embedded lambda prolog interpreter                                  *)
(* license: GNU Lesser General Public License Version 2.1 or later           *)
(* ------------------------------------------------------------------------- *)
open Suite

let declare = Test.declare ~category:(Filename.(chop_extension (basename __FILE__)))

let () = declare "sepcomp1"
  ~source_dune:"sepcomp1.exe"
  ~description:"simple separate compilation"
  ~expectation:Test.(SuccessOutput (Str.regexp "ok"))
  ()

let () = declare "sepcomp2"
  ~source_dune:"sepcomp2.exe"
  ~description:"simple separate compilation"
  ~expectation:Test.(SuccessOutput (Str.regexp "ok"))
  ()

let () = declare "sepcomp3"
  ~source_dune:"sepcomp3.exe"
  ~description:"separate compilation double naming"
  ~expectation:Test.(FailureOutput (Str.regexp "duplicate clause name xxx"))
  ()

let () = declare "sepcomp4"
  ~source_dune:"sepcomp4.exe"
  ~description:"separate compilation double naming"
  ~expectation:Test.(FailureOutput (Str.regexp "Two types for the symbol.*cannot only differ on modes"))
  ()

let () = declare "sepcomp5"
  ~source_dune:"sepcomp5.exe"
  ~description:"separate compilation different processes (step 1)"
  ~expectation:Test.Success
  ()

let () = declare "sepcomp6"
  ~source_dune:"sepcomp6.exe"
  ~after:"sepcomp5"
  ~description:"separate compilation different processes (step 2)"
  ~expectation:Test.(SuccessOutput (Str.regexp "ok"))
  ()

  let () = declare "sepcomp7"
  ~source_dune:"sepcomp7.exe"
  ~description:"separate compilation different processes, with remove (step 1)"
  ~expectation:Test.Success
  ()

  let () = declare "sepcomp8"
  ~source_dune:"sepcomp8.exe"
  ~description:"separate compilation different processes, with remove (step 2)"
  ~expectation:Test.Success
  ()

  let () = declare "sepcomp9"
  ~source_dune:"sepcomp9.exe"
  ~description:"separate compilation different processes, with remove (step 3)"
  ~expectation:Test.Success
  ()
  let () = declare "sepcomp10"
  ~source_dune:"sepcomp10.exe"
  ~description:"separate compilation extend builtins"
  ~expectation:Test.Success
  ()

let () = declare "sepcomp_hover"
  ~source_dune:"sepcomp_hover.exe"
  ~description:"hover info"
  ~expectation:Test.Success
  ()

let () = declare "sepcomp_extend_sig"
  ~source_dune:"sepcomp_extend_sig.exe"
  ~description:"extend unit with signature"
  ~expectation:Test.Success
  ()

let () = declare "sepcomp_extend_sig2"
  ~source_dune:"sepcomp_extend_sig2.exe"
  ~description:"extend unit with signature then code"
  ~expectation:Test.Success
  ()

let () = declare "bug_407"
  ~source_dune:"bug_407.exe"
  ~description:"misleading API"
  ~expectation:Test.Success
  ()

let () = declare "compile_errors"
  ~source_dune:"compile_errors.exe"
  ~description:"the passes of the compiler return all the errors"
  ~expectation:Test.Success
  ()

let () = declare "builtin_lookup"
  ~source_dune:"builtin_lookup.exe"
  ~description:"OCaml terms of an Elpi predicate: Constants.lookup"
  ~expectation:Test.(SuccessOutput (Str.regexp_string "hyp 3"))
  ()

let () = declare "critical_exception"
  ~source_dune:"critical_exception.exe"
  ~description:"the printer lets the critical exceptions of the host through"
  ~expectation:Test.(SuccessOutput (Str.regexp_string "all critical exception cases ok"))
  ()

let () = declare "plugins"
  ~source_dune:"plugins.exe"
  ~description:"accumulate \"+pkg\" and \"+pkg/path\": plugins (static, on demand, stubs) and package files"
  ~expectation:Test.(SuccessOutput (Str.regexp_string "all plugin cases ok"))
  ()

let () = declare "late_globals"
  ~source_dune:"late_globals.exe"
  ~description:"global symbols, data types (also parametric), calc operations and builtins declared after Setup.init"
  ~expectation:Test.(SuccessOutput (Str.regexp_string "3 4 12 1 circle 4 4 43 6 ab int 7"))
  ()

let () = declare "builtin_constant"
  ~source_dune:"builtin_constant.exe"
  ~description:"global symbols bound by MLConstants: two more variants of (+), told apart by = \"variant\", and a func"
  ~expectation:Test.(SuccessOutput (Str.regexp_string "ab [1, 2, 3] 3 glob 4 dup.k nsk inner.nsk 3"))
  ()
