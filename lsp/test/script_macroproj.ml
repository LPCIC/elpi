open Test_lsp_lib

(* the prelude of macroproj/elpi.toml is opened in the editor: the instance of
   the document has it as builtins, so its macros are already there, with the
   same body, and they are not declared twice. Another file of the project
   that declares one of them with another body gets an error, not one that
   declares one with the same body, even twice *)
let () = register ~name:"macroproj" "macroproj/pre.elpi" (fun file ->
  open_file file;
  open_file "macroproj/main.elpi";
  close_file "macroproj/main.elpi")
