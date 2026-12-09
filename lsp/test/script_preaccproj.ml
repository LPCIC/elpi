open Test_lsp_lib

(* a file accumulated by the prelude of preaccproj/elpi.toml is opened in the
   editor: it is checked on the prelude before it, so it has its hover
   information, and its declarations and rules do not clash with the ones of
   the prelude, which has it already *)
let () = register ~name:"preaccproj" "preaccproj/lib.elpi" (fun file ->
  open_file file;
  hover file "lib.double N" 0;
  hover file "number ->" 0;
  open_file "preaccproj/main.elpi";
  hover "preaccproj/main.elpi" "lib.double X" 0;
  close_file "preaccproj/main.elpi")
