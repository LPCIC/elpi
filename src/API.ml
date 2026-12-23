(* elpi: embedded lambda prolog interpreter                                  *)
(* license: GNU Lesser General Public License Version 2.1 or later           *)
(* ------------------------------------------------------------------------- *)

open Elpi_util
open Elpi_parser
open Elpi_runtime
open Elpi_compiler

let Util.ErrorFun { error = data_error; anomaly = data_anomaly } = Util.error_fun ~component:"data"
let data_type_error = data_error

module type Runtime = (module type of Runtime_trace_off)

let r = ref (module Runtime_trace_off : Runtime)

let set_runtime b =
  begin match b with
  | true  -> r := (module Runtime  : Runtime)
  | false -> r := (module Runtime_trace_off : Runtime)
  end;
  let module R = (val !r) in
  Util.set_spaghetti_printer Util.pp_const R.Pp.pp_constant

(* The printer of constants is installed with the runtime, hence it has to be
   done at least once, not only when the host calls Setup.trace *)
let () = set_runtime false

let set_trace argv =
  let args = Trace_ppx_runtime.Runtime.parse_argv argv in
  set_runtime !Trace_ppx_runtime.Runtime.debug;
  args

module Setup = struct
  module StrMap = Util.StrMap
 
 
type state_descriptor = Data.State.descriptor
type quotations_descriptor = Compiler_data.QuotationHooks.descriptor ref
type hoas_descriptor = Data.HoasHooks.descriptor ref

let default_state_descriptor = Data.State.new_descriptor ()
let default_quotations_descriptor = Compiler_data.QuotationHooks.new_descriptor ()
let default_hoas_descriptor = Data.HoasHooks.new_descriptor ()

type builtins = Compiler.declared_builtins
type elpi = {
  parser : (module Parse.Parser);
  resolver : ?cwd:string -> unit:string -> unit -> string;
  header : Compiler.header
}
type flags = Compiler.flags

type packages = {
  dir : pkg:string -> string;
  load : (pkg:string -> unit) option;
  root_of_dir : dir:string -> string;
}

(* the errors about packages and plugins *)
let Util.ErrorFun { error = packages_error; _ } = Util.error_fun ~component:"Packages"

(* the plugin of [pkg] is registered, loading it with [load] if needed; then
   [after ()] checks what the loading did *)
let ensure_plugin ?(after = fun () -> ()) ~load pkg =
  let registered () = Compiler.is_declared_builtins ~file_name:("+" ^ pkg) in
  if not (registered ()) then begin
    (try load ~pkg with Util.ElpiError { Util.message; _ } ->
      packages_error (Printf.sprintf "plugin %s is not available: %s" pkg message));
    after ();
    if not (registered ()) then
      packages_error (Printf.sprintf "package %s did not register its plugin (Elpi.API.Plugin.register ~name:%S)" pkg pkg)
  end

(* [accumulate "+pkg"]: the text of the builtins of the plugin of [pkg],
   loading it with [packages] if it is not registered yet. A plugin loaded
   after Setup.init cannot extend the state, set quotations nor set HOAS
   hooks: the instance would not see them *)
let plugin_of_packages ~packages ~state ~quotations ~hoas ~pkg =
  let file_name = "+" ^ pkg in
  (match packages with
   | Some { load = Some load } ->
       (* the descriptors of the instance, and the default one of
          State.declare_component if the host gave another *)
       let descriptors =
         Data.elpi_state_descriptor :: state ::
         (if state == default_state_descriptor then [] else [default_state_descriptor]) in
       let components () = List.fold_left (fun n d -> n + Data.State.components d) 0 descriptors in
       let c0 = components () and q0 = !quotations and h0 = !hoas in
       let after () =
         if components () > c0 then
           packages_error (Printf.sprintf "plugin %s declares state components: it must be loaded before Setup.init" pkg);
         if not (q0 == !quotations) then
           packages_error (Printf.sprintf "plugin %s declares quotations: it must be loaded before Setup.init" pkg);
         if not (h0 == !hoas) then
           packages_error (Printf.sprintf "plugin %s sets HOAS hooks: it must be loaded before Setup.init" pkg) in
       ensure_plugin ~after ~load pkg
   | _ -> ());
  if Compiler.is_declared_builtins ~file_name then Some (Compiler.text_of_builtins ~file_name) else None

let init ?(versions=Elpi_util.Util.StrMap.empty) ?(flags=Compiler.default_flags) ?(state=default_state_descriptor) ?(quotations=default_quotations_descriptor) ?(hoas=default_hoas_descriptor) ~builtins ?file_resolver ?(file_reader = Elpi_util.Util.std_reader) ?packages () : elpi =
  (* At the moment we can only init the parser once *)
  let file_resolver =
    match file_resolver with
    | Some x -> x
    | None -> fun ?cwd:_ ~unit:_ () ->
        raise (Failure "'accumulate' is disabled since Setup.init was not given a ~file_resolver.") in
  let package_dir ~pkg =
    match packages with
    | Some { dir } -> dir ~pkg
    | None -> packages_error (Printf.sprintf "accumulate \"+%s\": packages are disabled since Setup.init was not given ~packages" pkg) in
  let root_of_dir ~dir =
    match packages with
    | Some { root_of_dir } -> root_of_dir ~dir
    | None -> packages_error "accumulate \"+/...\": packages are disabled since Setup.init was not given ~packages" in
  let plugin = plugin_of_packages ~packages ~state ~quotations ~hoas in
  let parser = (module Parse.Make(struct let versions = versions let resolver = file_resolver let reader = file_reader let package_dir = package_dir let plugin = plugin let root_of_dir = root_of_dir end) : Parse.Parser) in
  (* an error in the text of the builtins, e.g. of a prelude, is raised as it
     is *)
  let header = Compiler.header_of_ast ~flags ~parser state !quotations !hoas builtins in
  { parser; header; resolver = file_resolver }

let trace = set_trace

let usage =
  Trace_ppx_runtime.Runtime.usage

let set_std_formatter = Util.set_std_formatter
let set_err_formatter fmt =
  Util.set_err_formatter fmt; Trace_ppx_runtime.Runtime.(set_trace_output TTY fmt)
let set_critical_exception = Util.set_critical_exception

end

module EA = Ast

module Ast = struct
  type program = Ast.Program.t
  type query = Ast.Goal.t
  module Loc = Util.Loc

  module Goal = Ast.Goal
  module Scope = Compiler_data.Scope
  module Term = Compiler_data.ScopedTerm.QTerm
  module Type = Compiler_data.ScopedTypeExpression.SimpleType
  module Name = struct
    include Ast.Func
    type constant = int
    let is_global f i = equal f (Util.Constants.Map.find i Data.Global_symbols.table.c2s |> Data.Symbol.get_func)
  end
  module Opaque = Util.CData
end

module ED = Data

module Data = struct
  type term = Data.term
  type constraints = Data.constraints
  type state = Data.State.t
  type pretty_printer_context = ED.pp_ctx
  module StrMap = Util.StrMap
  type solution = {
    assignments : term StrMap.t;
    constraints : constraints;
    state : state;
    pp_ctx : pretty_printer_context;
    relocate_assignment_to_runtime : target:Compiler.program -> depth:int -> string -> (term, string) Stdlib.Result.t
  }
  type hyp = Data.clause_src = {
    hdepth : int;
    hsrc : term
  }
  type hyps = hyp list
  type constant = int
  module Constants = struct

    module Map = Util.Constants.Map

  end

end

module Error = struct
  type t = Util.error = { component : string; loc : Ast.Loc.t option; message : string }
  let pp = Compiler.pp_error
  let pp_message = Compiler.pp_error_message
  let show = Compiler.show_error
  type exn += private ElpiError = Util.ElpiError
  let error ?(component="") ?loc message =
    let Util.ErrorFun { error } = Util.error_fun ~component in
    error ?loc message
  type warning_id = Util.warning_id = LinearVariable | UndeclaredGlobal | FlexClause | ImplicationPrecedence | NestedAccumulate
  type warning = Util.warning = { warning_id : warning_id; warning : t }

  let warning_names = [
    LinearVariable, "linear-variable";
    UndeclaredGlobal, "undeclared-global";
    FlexClause, "flex-clause";
    ImplicationPrecedence, "implication-precedence";
    NestedAccumulate, "nested-accumulate";
  ]
  let warning_name id = List.assq id warning_names
  let warning_of_name n = List.find_map (fun (id, m) -> if String.equal n m then Some id else None) warning_names
  let all_warnings = List.map fst warning_names

  type warning_level = Off | On | As_error

  let warning_spec s =
    let names = "all" :: List.map snd warning_names in
    let fail () =
      error ~component:"Warnings"
        (Printf.sprintf "%S: a spec is +name, -name or @name, one kind of warnings, the names are %s" s
           (String.concat ", " names)) in
    let n = String.length s in
    if n < 2 then fail ();
    let level = match s.[0] with '+' -> On | '-' -> Off | '@' -> As_error | _ -> fail () in
    let name = String.sub s 1 (n - 1) in
    if String.equal name "all" then List.map (fun (id, _) -> id, level) warning_names
    else match warning_of_name name with Some id -> [ id, level ] | None -> fail ()

  let warning_level levels id =
    List.fold_left (fun l (id', l') -> if id' == id then l' else l) On levels
end

module Compile = struct

  type program = Compiler.program
  type query = Compiler.query
  type executable = ED.executable
  type scoped_program = Compiler.scoped_program
  let scoped_program_name = Compiler.scoped_program_name
  let scoped_program_digest = Compiler.scoped_program_digest
  let scoped_program_deps = Compiler.scoped_program_deps

  type compilation_unit = Compiler.checked_compilation_unit
  let compilation_unit_name = Compiler.checked_compilation_unit_name
  let compilation_unit_digest = Compiler.checked_compilation_unit_digest
  let compilation_unit_deps = Compiler.checked_compilation_unit_deps
  let pp_compilation_unit = Compiler.pp_checked_compilation_unit

  type compilation_unit_signature = Compiler.checked_compilation_unit_signature

  let compilation_unit_signature_name = Compiler.checked_compilation_unit_signature_name
  let compilation_unit_signature_digest = Compiler.checked_compilation_unit_signature_digest

  let to_setup_flags x = x

  let program ?(flags=Compiler.default_flags) ~elpi:{ Setup.header } p =
    Compiler.program_of_ast ~flags ~header p

  let empty_base ~elpi:{ Setup.header } = Compiler.empty_base ~header

  let query s_p t =
    Compiler.query_of_ast s_p t (fun st -> st)

  let total_type_checking_time q = Compiler.total_type_checking_time q
  let total_det_checking_time q = Compiler.total_det_checking_time q

  module StrSet = Util.StrSet

  type flags = Compiler.flags = {
    defined_variables : StrSet.t;
    print_units : bool;
    time_typechecking : bool;
    skip_det_checking: bool;
    max_errors: int;
    builtin_stubs: bool;
  }
  let default_flags = Compiler.default_flags
  let optimize = Compiler.optimize_query
  let scope_ast ?(flags=Compiler.default_flags) ~elpi:{ Setup.header; parser } a =
    Compiler.scoped_of_ast ~flags ~header a
  let scope_builtins ?(flags=Compiler.default_flags) ~elpi:{ Setup.header; parser } builtins =
    Compiler.scoped_of_builtins ~flags ~header builtins
  let unit ?(flags=Compiler.default_flags) ~elpi:{ Setup.header } ~base x =
    Compiler.compile_unit ~flags ~header ~base x

  let extend ?(flags=Compiler.default_flags) ~base u = Compiler.append_unit ~flags ~base u
  let signature u = Compiler.signature_of_checked_compilation_unit u
  let extend_signature ?(flags=Compiler.default_flags) ~base u = Compiler.append_unit_signature ~flags ~base u

  let map_compilation_unit = Compiler.map_compilation_unit

end

module Parse = struct

  let max_errors (flags : Compile.flags option) =
    (Option.value flags ~default:Compile.default_flags).max_errors

  let program ?flags ~elpi:{ Setup.parser } file =
    let module P = (val parser) in
    P.program ~max_errors:(max_errors flags) file

  let program_from ?flags ~elpi:{ Setup.parser } ~loc ~digest buf =
    let module P = (val parser) in
    P.program_from ~max_errors:(max_errors flags) ~loc ~digest buf

  let query ~elpi:{ Setup.parser } ~loc ~text =
    let module P = (val parser) in
    P.query ~loc ~text
  let query_from ~elpi:{ Setup.parser } ~loc buf =
    let module P = (val parser) in
    P.query_from ~loc buf

  exception ParseError = Elpi_parser.Parser_config.ParseError

  let resolve_file ~elpi:{ Setup.resolver } = resolver
  let std_resolver = Elpi_util.Util.std_resolver
  let prefixed_units = Elpi_util.Util.prefixed_units
  let std_reader = Elpi_util.Util.std_reader

end

module LSP = struct

  module IntervalTree = Compiler.IntervalTree

  type type_ = Compiler.type_
  let pp_type_ = Compiler.pp_type_
  type origin = Compiler.origin = User | Builtin | Core | Undeclared
  type sort = Compiler.cls = Predicate | Function | Data
  type kind = Compiler.kind =
    | Term
    | Constant of sort * origin
    | Bound
    | Binder
    | Unification_variable
    | Discard
    | Literal of [ `Int | `Float | `String | `Other ]
    | Keyword
    | Type_constructor | Type_abbreviation | Type_variable | Type_keyword
    | Macro
  type description = Compiler.description = Type of type_ | Text of string
  type info = Compiler.info = {
    kind : kind;
    description : description option;
    defined : Ast.Loc.t option;
    doc : Ast.Loc.t option;
    body : Ast.Loc.t option;
    declaration : bool;
    occurrences : Ast.Loc.t list;
  }
  let pp_info = Compiler.pp_info
  let hover = Compiler.hover

  let accumulated (p : Ast.program) =
    let open Elpi_parser.Ast in
    let rec files (o : Program.decl list parser_output) =
      let name = Elpi_parser.Parse.cleanup_fname o.file_name in
      (* a .mod comes with its .sig *)
      let names =
        if String.equal (Filename.extension name) ".mod" then [ name; Filename.chop_extension name ^ ".sig" ] else [ name ] in
      names @ List.concat_map (function Program.Accumulated (_, l) -> List.concat_map files l | _ -> []) o.ast in
    List.filter_map (function
      | Program.Accumulated (loc, l) -> Some (loc, List.concat_map files l)
      | _ -> None) p.ast

  let header_prefix ~elpi:{ Setup.header } sp = Compiler.header_prefix ~header sp

end

module Execute = struct
  type outcome =
    Success of Data.solution | Failure | NoMoreSteps

  let rec uvar2discard ~depth t =
    let open ED in
    let module R = (val !r) in
    match R.deref_head ~depth t with
    | App(c,x,xs) -> mkApp c (uvar2discard ~depth x) (List.map (uvar2discard ~depth) xs)
    | Cons(x,xs) -> mkCons (uvar2discard ~depth x) (uvar2discard ~depth xs)
    | Lam x -> mkLam (uvar2discard ~depth:(depth+1) x)
    | Builtin(c,xs) -> mkBuiltin c (List.map (uvar2discard ~depth) xs)
    | UVar _ | AppUVar _ -> mkDiscard
    | Arg _ | AppArg _ -> assert false
    | Const _ | Nil | CData _ | Discard -> t
  
  let map_outcome full_deref hmove = function
    | ED.Failure -> Failure
    | ED.NoMoreSteps -> NoMoreSteps
    | ED.Success { ED.assignments; constraints; state; pp_ctx; state_for_relocation = (idepth,from); } -> 
      Success { assignments; constraints; state; pp_ctx;
        relocate_assignment_to_runtime = (fun ~target ~depth s ->
          Compiler.relocate_closed_term ~from
            (Util.StrMap.find s assignments |> full_deref ~depth:idepth |> uvar2discard ~depth:idepth) ~to_:target
          |> Stdlib.Result.map (hmove ?oc:None ~from:depth ~to_:depth)
        );
        }

  let once ?max_steps ?delay_outside_fragment p =
    let module R = (val !r) in
    map_outcome R.full_deref R.hmove @@ R.execute_once ?max_steps ?delay_outside_fragment p
  let loop ?delay_outside_fragment p ~more ~pp =
    let module R = (val !r) in
    R.execute_loop ?delay_outside_fragment p ~more ~pp:(fun t o -> pp t (map_outcome R.full_deref R.hmove o))

end

module Pp = struct
  let term pp_ctx f t = (* XXX query depth *)
    let module R = (val !r) in let open R in
    Pp.uppterm ~pp_ctx 0 [] ~argsdepth:0 [||] f t

  let constraints pp_ctx f c =
    let module R = (val !r) in let open R in
    Util.pplist ~boxed:true (pp_stuck_goal ~pp_ctx) "" f c

  let state = ED.State.pp

  let program f c =
    let module R = (val !r) in let open R in
    Compiler.pp_program (fun ~pp_ctx ~depth -> Pp.uppterm ~pp_ctx depth [] ~argsdepth:0 [||]) f c
  let goal f c =
    let module R = (val !r) in let open R in
    Compiler.pp_goal (fun ~pp_ctx ~depth -> Pp.uppterm ~pp_ctx depth [] ~argsdepth:0 [||]) f c
  
  module Ast = struct
    let program = EA.Program.pp
    let query = EA.Goal.pp
  end
end

(****************************************************************************)

module Conversion = struct
type ty_ast = ED.Conversion.ty_ast = TyName of string | TyApp of string * ty_ast * ty_ast list
type extra_goal = ED.Conversion.extra_goal = ..
type extra_goal +=
  | Unify = ED.Conversion.Unify

type extra_goals = extra_goal list

type 'a embedding = 'a ED.Conversion.embedding

type 'a readback = 'a ED.Conversion.readback

type 'a t = 'a ED.Conversion.t =  {
  ty : ty_ast;
  pp_doc : Format.formatter -> unit -> unit;
  constants : Data.constant list;
  pp : Format.formatter -> 'a -> unit;
  embed : 'a embedding;   (* 'a -> term *)
  readback : 'a readback; (* term -> 'a *)
}

exception TypeErr = ED.Conversion.TypeErr

end

module ContextualConversion = ED.ContextualConversion

module RawOpaqueData = struct

  type name = string
  type doc = string

  type 'a declaration = {
    name : name;
    doc : doc;
    pp : Format.formatter -> 'a -> unit;
    compare : 'a -> 'a -> int;
    hash : 'a -> int;
    hconsed : bool;
    constants : (name * 'a) list; (* global constants of that type, eg "std_in" *)
  }
  type t = Util.CData.t
  type 'a cdata = {
    cin : 'a -> Data.term;
    cino : 'a -> Ast.Opaque.t;
    isc : t -> bool;
    cout: t -> 'a;
    name : string;
  }
  let conversion_of_cdata ~name ?(doc="") ~constants_map ~values_map ~constants
     ~pp ({ Util.CData.cin; isc; cout; name = c } )
  =
  let ty = Conversion.TyName name in
  let cino x = cin x in
  let cin x =
    let module R = (val !r) in
    try R.mkConst (values_map x)
    with Not_found -> ED.Term.CData (cin x) in
  let embed ~depth:_ state x =
    state, cin x, [] in
  let readback ~depth state t =
    let module R = (val !r) in let open R in
    match deref_head ~depth t with
    | ED.Term.CData c when isc c -> state, cout c, []
    | ED.Term.Const i as t when i < 0 ->
        begin try state, Util.Constants.Map.find i constants_map, []
        with Not_found -> raise (Conversion.TypeErr(ty,depth,t)) end
    | t -> raise (Conversion.TypeErr(ty,depth,t)) in
  let pp_doc fmt () =
    if doc <> "" then begin
      ED.BuiltInPredicate.pp_comment fmt ("% " ^ doc);
      Format.fprintf fmt "@\n";
    end;
    Format.fprintf fmt "@[<hov 2>data %s.@]@\n@\n" name;
    List.iter (fun (variant,(c,v)) ->
      Format.fprintf fmt "@[<hov 2>symb %s : %s%s.@]@\n" c name (ED.Global_symbols.show_variant_annotation variant))
      constants
    in
  { cin; cino; cout; isc; name = c },
  { Conversion.embed; readback; ty; pp_doc; pp;
    constants = List.map (fun (_,(_,v)) -> values_map v) constants }

  let conversion_of_cdata (type a) ~name ?doc ?(constants=[]) ?(variant="") ~compare ~pp cd =
    let module VM = Map.Make(struct type t = a let compare = compare end) in
    let constants_map, values_map, constants =
      List.fold_right (fun (n,v) (cm,vm,cl) ->
        let c = ED.Global_symbols.declare_global_symbol ~variant n in
        Util.Constants.Map.add c v cm, VM.add v c vm,(variant,(n,v)) :: cl)
      constants (Util.Constants.Map.empty,VM.empty,[]) in
    let values_map x = VM.find x values_map in
    conversion_of_cdata ~name ?doc ~constants_map ~values_map ~constants:(List.rev constants) ~pp cd

  let declare ?variant { name; doc; pp; compare; hash; hconsed; constants; } =
    let cdata = Util.CData.declare {
      data_compare = compare;
      data_pp = pp;
      data_hash = hash;
      data_name = name;
      data_hconsed = hconsed;
   } in
   conversion_of_cdata ~name ~doc ~constants ?variant ~compare ~pp cdata

   module PPX = struct
     let declare ?variant d =
       let (cd, _) = declare ?variant d in
       cd, d.doc
   end

   let conversion_of_cdata ~name ?doc ?constants ?variant ~compare ~pp cd =
     snd @@ conversion_of_cdata ~name ?doc ?constants ?variant ~compare ~pp cd

   let morph1 { cin; cout } f x = cin (f (cout x))
   let morph2 { cin; cout } f x y = cin (f (cout x) (cout y))
   let map { cout } { cin } f x = cin (f (cout x))
   let ty2 { isc } x y = isc x && isc y

   let hcons = Util.CData.hcons
   let name = Util.CData.name
   let hash = Util.CData.hash
   let compare = Util.CData.compare
   let show = Util.CData.show
   let pp = Util.CData.pp
   let equal = Util.CData.equal

   let int =
     let { Util.CData.cin; cout; isc; name } = ED.C.int in
     { cin = (fun x -> ED.mkCData (cin x)); cino = cin; cout; isc; name }
   let is_int = ED.C.is_int
   let to_int = ED.C.to_int
   let of_int = ED.C.of_int
   let float =
     let { Util.CData.cin; cout; isc; name } = ED.C.float in
     { cin = (fun x -> ED.mkCData (cin x)); cino = cin; cout; isc; name }
   let is_float = ED.C.is_float
   let to_float = ED.C.to_float
   let of_float = ED.C.of_float
   let string =
     let { Util.CData.cin; cout; isc; name } = ED.C.string in
     { cin = (fun x -> ED.mkCData (cin x)); cino = cin; cout; isc; name }
   let is_string = ED.C.is_string
   let to_string = ED.C.to_string
   let of_string = ED.C.of_string
   let loc =
     let { Util.CData.cin; cout; isc; name } = ED.C.loc in
     { cin = (fun x -> ED.mkCData (cin x)); cino = cin; cout; isc; name }
   let is_loc = ED.C.is_loc
   let to_loc = ED.C.to_loc
   let of_loc = ED.C.of_loc

end


module OpaqueData = struct

  type name = string
  type doc = string

  type 'a declaration = 'a RawOpaqueData.declaration = {
    name : name;
    doc : doc;
    pp : Format.formatter -> 'a -> unit;
    compare : 'a -> 'a -> int;
    hash : 'a -> int;
    hconsed : bool;
    constants : (name * 'a) list; (* global constants of that type, eg "std_in" *)
  }

  let declare ?variant x = snd @@ RawOpaqueData.declare ?variant x

end


module BuiltInData = struct

  let int    = RawOpaqueData.conversion_of_cdata ~name:"int"    ~compare:(fun x y -> x - y) ~pp:(fun fmt x -> Util.CData.pp fmt (ED.C.int.Util.CData.cin x)) ED.C.int
  let float  = RawOpaqueData.conversion_of_cdata ~name:"float"  ~compare:Float.compare      ~pp:(fun fmt x -> Util.CData.pp fmt (ED.C.float.Util.CData.cin x)) ED.C.float
  let string = RawOpaqueData.conversion_of_cdata ~name:"string" ~compare:String.compare     ~pp:(fun fmt x -> Util.CData.pp fmt (ED.C.string.Util.CData.cin x)) ED.C.string
  let loc    = RawOpaqueData.conversion_of_cdata ~name:"loc"    ~compare:Util.Loc.compare   ~pp:(fun fmt x -> Util.CData.pp fmt (ED.C.loc.Util.CData.cin x)) ED.C.loc
  let poly ty =
    let embed ~depth:_ state x = state, x, [] in
    let readback ~depth state t = state, t, [] in
    { Conversion.embed; readback; ty = Conversion.TyName ty;
      pp = (fun fmt _ -> Format.fprintf fmt "<poly>");
      pp_doc = (fun fmt () -> ()); constants = []; }

  let any = poly "any"

  let fresh_copy t depth =
    let module R = (val !r) in let open R in
    let open ED in
    let rec aux d t =
      match deref_head ~depth:(depth + d) t with
      | Lam t -> mkLam (aux (d+1) t)
      | Const c as x ->
          if c < 0 || c >= depth then x
          else raise Conversion.(TypeErr(TyName"closed term",depth+d,x))
      | App (c,x,xs) ->
          if c < 0 || c >= depth then mkApp c (aux d x) (List.map (aux d) xs)
          else raise Conversion.(TypeErr(TyName"closed term",depth+d,x))
      | (UVar _ | AppUVar _) as x ->
          raise Conversion.(TypeErr(TyName"closed term",depth+d,x))
      | Arg _ | AppArg _ -> assert false
      | Builtin (c,xs) -> mkBuiltin c (List.map (aux d) xs)
      | CData _ as x -> x
      | Cons (hd,tl) -> mkCons (aux d hd) (aux d tl)
      | Nil as x -> x
      | Discard as x -> x
    in
      (aux 0 t, depth)

  let closed ty =
    let ty = Conversion.(TyName ty) in
    let embed ~depth state (x,from) =
      let module R = (val !r) in let open R in
      state, hmove ~from ~to_:depth ?oc:None x, [] in
    let readback ~depth state t =
      state, fresh_copy t depth, [] in
    { Conversion.embed; readback; ty;
      pp = (fun fmt (t,d) ->
        let module R = (val !r) in let open R in
        Pp.uppterm d [] ~argsdepth:d ED.empty_env fmt t);
      pp_doc = (fun fmt () -> ()); constants = []; }
   
  let map_acc f s l =
    let rec aux acc extra s = function
    | [] -> s, List.rev acc, List.(concat (rev extra))
    | x :: xs ->
        let s, x, gls = f s x in
        aux (x :: acc) (gls :: extra) s xs
    in
      aux [] [] s l
  
  let list d =
    let embed ~depth s l =
      let module R = (val !r) in let open R in
      let s, l, eg = map_acc (d.Conversion.embed ~depth) s l in
      s, list_to_lp_list l, eg in
    let readback ~depth s t =
      let module R = (val !r) in let open R in
      map_acc (d.Conversion.readback ~depth) s
        (lp_list_to_list ~depth t)
    in
    let pp fmt l =
      Format.fprintf fmt "[%a]" (Util.pplist d.pp ~boxed:true "; ") l in
    { Conversion.embed; readback;
      ty = TyApp ("list",d.ty,[]);
      pp;
      pp_doc = (fun fmt () -> ()); constants = []; }

  let listC (d : ('a,'h,'cst) ContextualConversion.t) =
  let embed ~depth h cst s l =
    let module R = (val !r) in let open R in
    let s, l, eg = map_acc (d.ContextualConversion.embed ~depth h cst ) s l in
    s, list_to_lp_list l, eg in
  let readback ~depth h cst s t =
    let module R = (val !r) in let open R in
    map_acc (d.ContextualConversion.readback ~depth h cst) s
      (lp_list_to_list ~depth t)
  in
  let pp fmt l =
    Format.fprintf fmt "[%a]" (Util.pplist d.ContextualConversion.pp ~boxed:true "; ") l in
  { ContextualConversion.embed; readback;
    ty = TyApp ("list",d.ContextualConversion.ty,[]);
    pp;
    pp_doc = (fun fmt () -> ()); constants = []; }    

  (* Conversions that can be used in any context, as the contextual ones *)
  let intC : 'c 'csts. (int,'c,'csts) ContextualConversion.t = {
    ContextualConversion.ty = int.Conversion.ty; pp = int.Conversion.pp; pp_doc = int.Conversion.pp_doc;
    embed = (fun ~depth _ _ s x -> int.Conversion.embed ~depth s x);
    readback = (fun ~depth _ _ s x -> int.Conversion.readback ~depth s x);
    constants = int.Conversion.constants;
  }
  let floatC : 'c 'csts. (float,'c,'csts) ContextualConversion.t = {
    ContextualConversion.ty = float.Conversion.ty; pp = float.Conversion.pp; pp_doc = float.Conversion.pp_doc;
    embed = (fun ~depth _ _ s x -> float.Conversion.embed ~depth s x);
    readback = (fun ~depth _ _ s x -> float.Conversion.readback ~depth s x);
    constants = float.Conversion.constants;
  }
  let stringC : 'c 'csts. (string,'c,'csts) ContextualConversion.t = {
    ContextualConversion.ty = string.Conversion.ty; pp = string.Conversion.pp; pp_doc = string.Conversion.pp_doc;
    embed = (fun ~depth _ _ s x -> string.Conversion.embed ~depth s x);
    readback = (fun ~depth _ _ s x -> string.Conversion.readback ~depth s x);
    constants = string.Conversion.constants;
  }
  let locC : 'c 'csts. (Util.Loc.t,'c,'csts) ContextualConversion.t = {
    ContextualConversion.ty = loc.Conversion.ty; pp = loc.Conversion.pp; pp_doc = loc.Conversion.pp_doc;
    embed = (fun ~depth _ _ s x -> loc.Conversion.embed ~depth s x);
    readback = (fun ~depth _ _ s x -> loc.Conversion.readback ~depth s x);
    constants = loc.Conversion.constants;
  }

  let polyC : 'c 'csts. string -> (ED.term,'c,'csts) ContextualConversion.t =
    fun ty -> ContextualConversion.(!>) (poly ty)
  let anyC : 'c 'csts. (ED.term,'c,'csts) ContextualConversion.t =
    let embed ~depth:_ _ _ state x = state, x, [] in
    let readback ~depth _ _ state t = state, t, [] in
    { ContextualConversion.embed; readback; ty = Conversion.TyName "any";
      pp = (fun fmt _ -> Format.fprintf fmt "<any>");
      pp_doc = (fun fmt () -> ()); constants = []; }

end

module Elpi = struct

  type t = ED.uvar

  let pp = Compiler.pp_uvar_body
  let show m = Format.asprintf "%a" pp m
  let pp_raw = Compiler.pp_uvar_body_raw
  let show_raw m = Format.asprintf "%a" pp_raw m

  let equal h1 h2  = h1 == h2
  let hash = ED.uvar_id 

  let fresh_name =
    let i = ref 0 in
    fun () -> incr i; Printf.sprintf "_uvk_%d_" !i
  let fresh () = Ast.Name.from_string @@ fresh_name ()

  let alloc_Elpi name state =
    let module R = (val !r) in
    state, (ED.oref ~depth:0 ED.dummy)

  let make ?name state =
    match name with
    | None -> alloc_Elpi (fresh_name ()) state
    | Some name ->
        try state, Util.StrMap.find name (ED.State.get Compiler.uvk state)
        with Not_found ->
          let state, k = alloc_Elpi name state in
          ED.State.update Compiler.uvk state (Util.StrMap.add name k), k
    
  let get ~name state =
    try Some (Util.StrMap.find name (ED.State.get Compiler.uvk state))
    with Not_found -> None

end

module RawData = struct

  type constant = Util.constant
  type builtin = ED.builtin_predicate = Cut | And | Impl | ImplBang | RImpl | Pi | Sigma | Eq | Match | Findall | Delay | Host of constant

  type term = ED.Term.term
  type view =
    (* Pure subterms *)
    | Const of constant                   (* global constant or a bound var *)
    | Lam of term                         (* lambda abstraction, i.e. x\ *)
    | App of constant * term * term list  (* application (at least 1 arg) *)
    (* Optimizations *)
    | Cons of term * term                 (* :: *)
    | Nil                                 (* [] *)
    (* FFI *)
    | Builtin of builtin * term list      (* call to a built-in predicate *)
    | CData of RawOpaqueData.t                    (* external data *)
    (* Unassigned unification variables *)
    | UnifVar of Elpi.t * term list
  [@@warning "-37"]  
  
  let rec look ~depth t =
    let module R = (val !r) in let open R in
    match deref_head ~depth t with
    | ED.Term.Arg _ | ED.Term.AppArg _ -> assert false
    | ED.Term.AppUVar(ub,args) when ub.vardepth == 0 -> UnifVar (ub,args)
    | ED.Term.AppUVar(ub,args) -> look ~depth (R.expand_appuv ub ~depth ~args)
    | ED.Term.UVar(ub,ano) -> look ~depth (R.expand_uv ub ~depth ~ano)
    | ED.Term.Discard ->
        let ub = ED.oref ~depth:0 ED.dummy in
        UnifVar (ub,R.mkinterval 0 depth 0)
    | ED.Term.Lam _ as t ->
        begin match R.eta_contract_flex ~depth t with
        | None -> Obj.magic t (* HACK: view is a "subtype" of Term.term *)
        | Some t -> look ~depth t
        end
    | x -> Obj.magic x (* HACK: view is a "subtype" of Term.term *)

  let kool = function
    | UnifVar(ub,args) -> ED.Term.AppUVar(ub,args)
    | x -> Obj.magic x
  [@@ inline]

  let mkConst n = let module R = (val !r) in R.mkConst n
  let mkLam = ED.Term.mkLam
  let mkApp = ED.Term.mkApp
  let mkAppGlobal i x xs =
    if i >= 0 then data_anomaly "mkAppGlobal: got a bound variable";
    ED.Term.mkApp i x xs
  let mkAppBound i x xs=
    if i < 0 then data_anomaly "mkAppBound: got a global constant";
    ED.Term.mkApp i x xs
  let mkCons = ED.Term.mkCons
  let mkNil = ED.Term.mkNil
  let mkDiscard = ED.Term.mkDiscard
  let mkBuiltin c l = ED.Term.mkBuiltin c l
  let mkCData = ED.Term.mkCData
  let mkAppBoundL x l =
    if x < 0 then data_anomaly "mkAppBoundL: got a global constant";
    let module R = (val !r) in R.mkAppL x l
  let mkAppGlobalL x l =
    if x >= 0 then data_anomaly "mkAppBoundL: got a bound variable";
    let module R = (val !r) in R.mkAppL x l

  let mkGlobal i =
    if i >= 0 then data_anomaly "mkGlobal: got a bound variable";
    mkConst i
  let mkBound i =
    if i < 0 then data_anomaly "mkBound: got a global constant";
    mkConst i

  let cmp_builtin = ED.compare_builtin_predicate

  let mkAppMoreArgs ~depth hd args =
    let module R = (val !r) in let open R in
    match deref_head ~depth hd, args with
    | Const c, [] -> hd
    | Const c, x :: xs -> mkApp c x xs
    | App(c,x,xs), _ -> mkApp c x (xs@args)
    | Arg _, [] -> hd
    | Arg(i,ano), xs -> AppArg(i, mkinterval 0 ano 0 @ xs)
    | AppArg(i,args), xs -> AppArg(i,args @ xs)
    | _ -> assert false

  let isApp ~depth hd =
    let module R = (val !r) in let open R in
    match deref_head ~depth hd with
    | App _ -> true
    | _ -> false

  module Constants = struct

    let declare_global_symbol ?variant x =
      ED.Global_symbols.declare_global_symbol ?variant x

    let show c = Util.Constants.show c

    let lookup name = Compiler.lookup_global_name name

    let orc    = ED.Global_symbols.orc

    module Map = Util.Constants.Map
    module Set = Util.Constants.Set

  end

  (* Data.hyp is now the same type as hyp, hence these do nothing (they are
     kept for backward compatibility) *)
  let of_hyp x = x
  let of_hyps x = x

  type hyp = Data.hyp = {
    hdepth : int;
    hsrc : term
  }
  type hyps = hyp list
  type blockers = Elpi.t list
  type suspended_goal = ED.suspended_goal = {
    context : hyps;
    goal : int * term;
    blockers : blockers;
  }

  let constraints l =
    let module R = (val !r) in let open R in
    Util.map_filter (fun (x : ED.stuck_goal) -> get_suspended_goal x.ED.blockers x.ED.kind) l
  let no_constraints = []

  let mkUnifVar ub ~args state =
    if args = [] then ED.Term.mkUVar ub 0
    else ED.Term.mkAppUVar ub args

  type Conversion.extra_goal +=
  | RawGoal = ED.Conversion.RawGoal

  let set_extra_goals_postprocessing ?(descriptor=Setup.default_hoas_descriptor) x =
    ED.HoasHooks.set_extra_goals_postprocessing ~descriptor x

  let new_hoas_descriptor = ED.HoasHooks.new_descriptor

end

module FlexibleData = struct

  module Elpi = Elpi

  module type Host = sig
    type t
    val compare : t -> t -> int
    val pp : Format.formatter -> t -> unit
    val show : t -> string
  end

    (* Bijective map between elpi UVar and host equivalent *)
  let uvmap_no = ref 0
  module Map = functor(T : Host) -> struct
    open Util

    module H2E = Map.Make(T)

    type t = {
        h2e : Elpi.t H2E.t;
        e2h : T.t IntMap.t
    }

    let empty = {
      h2e = H2E.empty;
      e2h = IntMap.empty
    }

    let add uv v { h2e; e2h } =
      let h2e = H2E.add v uv h2e in
      { h2e; e2h = IntMap.add (ED.uvar_id uv) v e2h }

    let elpi v { h2e } = H2E.find v h2e
    let host ub { e2h } =
      IntMap.find (ED.uvar_id ub) e2h

    let remove_both ub v { h2e; e2h } = 
      let h2e = H2E.remove v h2e in
      { h2e; e2h = IntMap.remove (ED.uvar_id ub) e2h }

    let remove_elpi k m =
      let v = host k m in
      remove_both k v m

    let remove_host v m =
      let handle = elpi v m in
      remove_both handle v m

    let filter f { h2e; e2h } =
      let e2h = IntMap.filter (fun ub v -> f v (H2E.find v h2e)) e2h in
      let h2e = H2E.filter f h2e in
      { h2e; e2h }

    let fold f { h2e } acc =
      let module R = (val !r) in let open R in
      let get_val { ED.Term.contents = ub } =
         if ub != ED.dummy then Some (deref_head ~depth:0 ub)
         else None
      in
      H2E.fold (fun k uk acc -> f k uk (get_val uk) acc) h2e acc

    let uvn = incr uvmap_no; !uvmap_no

    let pp fmt (m : t) =
      let pp k uv _ () =
           Format.fprintf fmt "@[<h>%a@ <-> %a@]@ " T.pp k Elpi.pp uv
        in
      Format.fprintf fmt "@[<hov>";
      fold pp m ();
      Format.fprintf fmt "@]"
    ;;

    let show m = Format.asprintf "%a" pp m

    let uvmap =
      ED.State.declare
      ~descriptor:ED.elpi_state_descriptor
      ~name:(Printf.sprintf "elpi:uvm:%d" uvn) ~pp
      ~clause_compilation_is_over:(fun x -> empty)
      ~compilation_is_over:(fun x -> Some x)
      ~execution_is_over:(fun x -> Some x)
      ~init:(fun () -> empty)
      ()

  end

  module type Show = Util.Show
  let uvar  = {
    Conversion.ty = Conversion.TyName "uvar";
    pp_doc = (fun fmt () -> Format.fprintf fmt "Unification variable, as the uvar keyword");
    pp = (fun fmt (k,_) -> Format.fprintf fmt "%a" Elpi.pp k);
    embed = (fun ~depth s (k,args) -> s, RawData.mkUnifVar k ~args s, []);
    readback = (fun ~depth state t ->
      match RawData.look ~depth t with
      | RawData.UnifVar(k,args) ->
          state, (k,args), []
      | _ -> raise (Conversion.TypeErr (TyName "uvar",depth,t)));
    constants = [];
  }

end

module AlgebraicData = struct
  include ED.BuiltInPredicate.ADT
  type name = string
  type doc = string

  let declare ?variant x =
    let module R = (val !r) in
    ED.BuiltInPredicate.ADT.declare
      ~look:R.deref_head
      ~mkinterval:R.mkinterval
      ~mkConst:R.mkConst
      ~alloc:FlexibleData.Elpi.make
      ~mkUnifVar:RawData.mkUnifVar ?variant x

       
end

module BuiltInPredicate = struct
  type once = depth:int -> Data.term -> Data.state -> Data.state

  include ED.BuiltInPredicate
  exception No_clause = ED.No_clause

  let mkData x = Data x

  let ioargC a = let open ContextualConversion in { a with
    pp = (fun fmt -> function Data x -> a.pp fmt x | NoData -> Format.fprintf fmt "_");
    embed = (fun ~depth hyps csts state -> function
             | Data x -> a.embed ~depth hyps csts state x
             | NoData -> assert false);
    readback = (fun ~depth hyps csts state t ->
             let module R = (val !r) in let open R in
             let rec aux t =
               match deref_head ~depth t with
               | ED.Term.Arg _ | ED.Term.AppArg _ -> assert false
               | ED.Term.UVar _ | ED.Term.AppUVar _
               | ED.Term.Discard -> state, NoData, []
               | ED.Term.Lam _ ->
                   begin match R.eta_contract_flex ~depth t with
                   | None -> state, NoData, []
                   | Some t -> aux t
                   end
               | _ -> let state, x, gls = a.readback ~depth hyps csts state t in
                       state, mkData x, gls
             in
               aux t);
  }
  let ioarg a =
    let open ContextualConversion in
    !< (ioargC (!> a))

  let ioargC_flex a = let open ContextualConversion in { a with
    pp = (fun fmt -> function Data x -> a.pp fmt x | NoData -> Format.fprintf fmt "_");
    embed = (fun ~depth hyps csts state -> function
             | Data x -> a.embed ~depth hyps csts state x
             | NoData -> assert false);
    readback = (fun ~depth hyps csts state t ->
             let module R = (val !r) in let open R in
             match deref_head ~depth t with
             | ED.Term.Arg _ | ED.Term.AppArg _ -> assert false
             | ED.Term.Discard -> state, NoData, []
             | _ -> let state, x, gls = a.readback ~depth hyps csts state t in
                    state, mkData x, gls);
  }

  let ioarg_flex a =
    let open ContextualConversion in
    !< (ioargC_flex (!> a))

  let ioarg_any = let open Conversion in { BuiltInData.any with
    pp = (fun fmt -> function
             | Data x -> BuiltInData.any.pp fmt x
             | NoData -> Format.fprintf fmt "_");
    embed = (fun ~depth state -> function
             | Data x -> state, x, []
             | NoData -> assert false);
    readback = (fun ~depth state t ->
             let module R = (val !r) in
             match R.deref_head ~depth t with
             | ED.Term.Discard -> state, NoData, []
             | _ -> state, Data t, []);
  }

  module Notation = struct

    let (!:) x = (), Some x
    let (+!) a b = a, Some b
    let (?:) x = (), x
    let (+?) a b = a, b

  end

  let beta ~depth t args =
    let module R = (val !r) in let open R in
    deref_apparg ~from:depth ~to_:depth ?oc:None t args

  module HOAdaptors = struct

    type 'a func_A = Data.term * 'a Conversion.t
    type ('a,'b) func_AB = Data.term * 'a Conversion.t * 'b Conversion.t
    type ('a) func_AB_B = Data.term * 'a Conversion.t
    type ('a,'b,'c) func_AB_C = Data.term * 'a Conversion.t * 'b Conversion.t * 'c Conversion.t
    type ('a,'b) func_ABC_C = Data.term * 'a Conversion.t * 'b Conversion.t

    (* Types are rendered to match how each adaptor calls its predicate:
       - filter1/filter2: all arguments are inputs, no output   -> (func In..)
       - map1 (func_A_B): one input mapped to one output          -> (func In -> Out)
       - map2, fold1, fold2: several inputs, last is the output  -> (func In.. -> Out) *)
    let sty x = ED.Conversion.show_ty_ast x.Conversion.ty
    let func_A_ty x = Conversion.TyName (Printf.sprintf "(func %s)" (sty x))
    let func_A x = { Conversion.ty = func_A_ty x; readback = (fun ~depth state e -> state,(e,x),[]); embed = (fun ~depth state (x,_) -> state,x,[]); pp = (fun fmt (x,_) -> Format.fprintf fmt "<func_A>"); pp_doc = (fun fmt () -> ()); constants = []; }
    let func_AB_ty x y = Conversion.TyName (Printf.sprintf "(func %s, %s)" (sty x) (sty y))
    let func_AB x y = { Conversion.ty = func_AB_ty x y; readback = (fun ~depth state e -> state,(e,x,y),[]); embed = (fun ~depth state (x,_,_) -> state,x,[]); pp = (fun fmt (x,_,_) -> Format.fprintf fmt "<func_AB>"); pp_doc = (fun fmt () -> ()); constants = []; }
    let func_A_B_ty x y = Conversion.TyName (Printf.sprintf "(func %s -> %s)" (sty x) (sty y))
    let func_A_B x y = { Conversion.ty = func_A_B_ty x y; readback = (fun ~depth state e -> state,(e,x,y),[]); embed = (fun ~depth state (x,_,_) -> state,x,[]); pp = (fun fmt (x,_,_) -> Format.fprintf fmt "<func_A_B>"); pp_doc = (fun fmt () -> ()); constants = []; }
    let func_AB_C_ty x y z = Conversion.TyName (Printf.sprintf "(func %s, %s -> %s)" (sty x) (sty y) (sty z))
    let func_AB_C x y z = { Conversion.ty = func_AB_C_ty x y z; readback = (fun ~depth state e -> state,(e,x,y,z),[]); embed = (fun ~depth state (x,_,_,_) -> state,x,[]); pp = (fun fmt (x,_,_,_) -> Format.fprintf fmt "<func_AB_C>"); pp_doc = (fun fmt () -> ()); constants = []; }
    let func_AB_B_ty x a = Conversion.TyName (Printf.sprintf "(func %s, %s -> %s)" (sty x) a a)
    let func_AB_B x a = { Conversion.ty = func_AB_B_ty x a; readback = (fun ~depth state e -> state,(e,x),[]); embed = (fun ~depth state (x,_) -> state,x,[]); pp = (fun fmt (x,_) -> Format.fprintf fmt "<func_AB_B>"); pp_doc = (fun fmt () -> ()); constants = []; }
    let func_ABC_C_ty x y a = Conversion.TyName (Printf.sprintf "(func %s, %s, %s -> %s)" (sty x) (sty y) a a)
    let func_ABC_C x y a = { Conversion.ty = func_ABC_C_ty x y a; readback = (fun ~depth state e -> state,(e,x,y),[]); embed = (fun ~depth state (x,_,_) -> state,x,[]); pp = (fun fmt (x,_,_) -> Format.fprintf fmt "<func_ABC_C>"); pp_doc = (fun fmt () -> ()); constants = []; }


    let filter1 ~once ~depth ~filter (f,c1) m state =
      let gls = ref [] in
      let st = ref state in
      let m = filter (fun x ->
        try
          let state, x, gls0 = c1.Conversion.embed ~depth !st x in
          if gls0 <> [] then gls := gls0 :: !gls;
          let state = once ~depth (beta ~depth f [x]) state in
          st := state;
          true
        with No_clause -> false) m in
      !st, m, List.concat @@ List.rev !gls
    let filter2 ~once ~depth ~filter (f,c1,c2) m state =
      let gls = ref [] in
      let st = ref state in
      let m = filter (fun x y ->
        try
          let state, x, gls0 = c1.Conversion.embed ~depth !st x in
          let state, y, gls1 = c2.Conversion.embed ~depth state y in
          if gls0 <> [] || gls1 <> [] then gls := gls1 :: gls0 :: !gls;
          let state = once ~depth (beta ~depth f [x;y]) state in
          st := state;
          true
        with No_clause -> false) m in
      !st, m, List.concat @@ List.rev !gls

    let map1 ~once ~depth ~map (f,c1,c2) m state =
      let gls = ref [] in
      let st = ref state in
      let m = map (fun x ->
          let state, x, gls0 = c1.Conversion.embed ~depth !st x in
          let state, y = FlexibleData.Elpi.make state in
          let y = RawData.mkUnifVar y ~args:(List.init depth RawData.mkConst) state in
          let state = once ~depth (beta ~depth f [x;y]) state in
          let state, y, gls1 = c2.Conversion.readback ~depth state y in
          if gls0 <> [] || gls1 <> [] then gls := gls1 :: gls0 :: !gls;
          st := state;
          y
        ) m in
      !st, m, List.concat @@ List.rev !gls

    let map2 ~once ~depth ~map (f,c1,c2,c3) m state =
      let gls = ref [] in
      let st = ref state in
      let m = map (fun x y ->
          let state, x, gls0 = c1.Conversion.embed ~depth !st x in
          let state, y, gls1 = c2.Conversion.embed ~depth state y in
          let state, z = FlexibleData.Elpi.make state in
          let z = RawData.mkUnifVar z ~args:(List.init depth RawData.mkConst) state in
          let state = once ~depth (beta ~depth f [x;y;z]) state in
          let state, z, gls2 = c3.Conversion.readback ~depth state z in
          if gls0 <> [] || gls1 <> [] || gls2 <> [] then gls := gls2 :: gls1 :: gls0 :: !gls;
          st := state;
          z
        ) m in
      !st, m, List.concat @@ List.rev !gls            

      let fold1 ~once ~depth ~fold (f,c1) m a state =
        let gls = ref [] in
        let st = ref state in
        let a = fold (fun x a ->
            let state, x, gls0 = c1.Conversion.embed ~depth !st x in
            let state, y = FlexibleData.Elpi.make state in
            let y = RawData.mkUnifVar y ~args:(List.init depth RawData.mkConst) state in
            if gls0 <> [] then gls := gls0 :: !gls;
            let state = once ~depth (beta ~depth f [x;a;y]) state in
            st := state;
            y
          ) m a in
        !st, a, List.concat @@ List.rev !gls
  
      let fold2 ~once ~depth ~fold (f,c1,c2) m a state =
        let gls = ref [] in
        let st = ref state in
        let a = fold (fun x y a ->
            let state, x, gls0 = c1.Conversion.embed ~depth !st x in
            let state, y, gls1 = c2.Conversion.embed ~depth state y in
            let state, z = FlexibleData.Elpi.make state in
            let z = RawData.mkUnifVar z ~args:(List.init depth RawData.mkConst) state in
            let state = once ~depth (beta ~depth f [x;y;a;z]) state in
            if gls0 <> [] || gls1 <> [] then gls := gls1 :: gls0 :: !gls;
            st := state;
            z
          ) m a in
        !st, a, List.concat @@ List.rev !gls            
        

  end

end

module BuiltIn = struct
  include ED.BuiltInPredicate
  type calc_operations = ED.CalcHooks.operations

  let declare ~file_name l = Compiler.declare_builtins ~file_name l

  let of_file ~file_name = Compiler.declared_builtins_of_file ~file_name

  let document_fmt fmt file_name =
    Compiler.document_fmt fmt file_name
  let document_file ?header file_name =
    Compiler.document_file ?header ~file:(Compiler.file_of_declared_builtins file_name) file_name
end

module Plugin = struct
  let register ~name l =
    if String.equal name "" || String.contains name '/' || String.contains name '\\' then
      data_anomaly (Printf.sprintf "Plugin.register: %S is not a package name (no / nor \\, not empty)" name);
    BuiltIn.declare ~file_name:("+" ^ name) l
  let is_registered name = Compiler.is_declared_builtins ~file_name:("+" ^ name)
  let builtins name =
    if not (is_registered name) then begin
      let Util.ErrorFun { error; _ } = Util.error_fun ~component:"Packages" in
      error (Printf.sprintf "plugin %s is not registered" name)
    end;
    Compiler.declared_builtins_of_file ~file_name:("+" ^ name)
  let ensure_registered ~load name = Setup.ensure_plugin ~load name
end

module State = struct
  include ED.State
  let new_state_descriptor = ED.State.new_descriptor
  
  (* From now on, we pretend there is no difference between terms at
     compilation time and terms at execution time (in the API) *)
  let declare ~name ~pp ~init ~start =
    ED.State.declare ~descriptor:Setup.default_state_descriptor ~name ~pp ~init
      ~clause_compilation_is_over:(fun x -> x)
      ~goal_compilation_begins:(fun x -> start x)
      ~compilation_is_over:(fun x -> Some x)
      ~execution_is_over:(fun x -> Some x)
      ()

  let declare_component ?(descriptor=Setup.default_state_descriptor) ~name ~pp ~init ~start () =
    ED.State.declare ~descriptor ~name ~pp ~init
      ~clause_compilation_is_over:(fun x -> x)
      ~goal_compilation_begins:(fun x -> start x)
      ~compilation_is_over:(fun x -> Some x)
      ~execution_is_over:(fun x -> Some x)
      ()
    
end


module RawQuery = struct
  let compile_term p f = Compiler.query_of_scoped_term p (fun s -> let s, t = f s in s, Compiler_data.ScopedTerm.of_simple_term_loc t)
  let compile_raw_term p f = Compiler.query_of_raw_term p f
  let term_to_raw_term s p ?ctx ~depth t =
    let check = ED.State.get ED.while_compiling s in
    Compiler.compile_term_to_raw_term ~check s p ?ctx ~depth @@
    Compiler_data.ScopedTerm.of_simple_term_loc t
  let compile_ast = Compiler.query_of_ast
  (* let mk_Arg = Compiler.mk_Arg
  let is_Arg = Compiler.is_Arg *)
  let global_name_to_constant state s = Compiler.global_name_to_constant state s
end

module Quotation = struct
  type quotation = Compiler_data.QuotationHooks.quotation
  include Compiler
  let declare_backtick ?(descriptor=Setup.default_quotations_descriptor) ~name (f : quotation) =
    Compiler_data.QuotationHooks.declare_backtick_compilation ~descriptor name f

  let declare_singlequote ?(descriptor=Setup.default_quotations_descriptor) ~name f =
    Compiler_data.QuotationHooks.declare_singlequote_compilation ~descriptor name f

  let set_default_quotation ?(descriptor=Setup.default_quotations_descriptor) x = Compiler_data.QuotationHooks.set_default_quotation ~descriptor x

  let register_named_quotation ?(descriptor=Setup.default_quotations_descriptor) ~name x  = Compiler_data.QuotationHooks.register_named_quotation ~descriptor ~name x

  let new_quotations_descriptor = Compiler_data.QuotationHooks.new_descriptor

end

module Calc = struct

  type operation_declaration = {
    symbol : string;
    infix : bool;
    variant : string;
    args : string list;
    code : ED.term list -> ED.term;
  }

  (* the same symbol and variant give the same global symbol: building the
     same operations again (e.g. a plugin initialised twice) declares nothing
     new *)
  let compile_operation_declaration { symbol; infix; variant; args; code } =
    let c = ED.Global_symbols.declare_global_symbol ~variant symbol in
    let ty_decl annotation = if infix then
      Printf.sprintf "symb (%s) : %s%s. " symbol (String.concat " -> " args) annotation
    else
      Printf.sprintf "symb %s : %s%s." symbol (String.concat " -> " args) annotation in
    c, { ED.CalcHooks.ty_decl = ty_decl; code }

  (* the variants of an operation in order (int before float): the order of
     their declarations in the text *)
  let operations l = List.map compile_operation_declaration l

  (* an operation on several types has the variants std.1, std.2 ... *)
  let register_eval n (symbol,tys) code =
    let infix, n = n < 0, abs n in
    let variant i = match tys with [_] -> "" | _ -> Printf.sprintf "std.%d" (i + 1) in
    tys |> List.mapi (fun i ty ->
      { symbol; infix; variant = variant i; args = List.init (n+1) (fun _ -> ty); code })

 let register_eval_ty symbol ty code =
   let infix = false in
   [{ symbol; infix; variant = ""; args = ty; code }]


 let register_evals n l f = List.map (fun i -> register_eval n i f) l |> List.flatten
 
 let default_calc =
   let open Util in
   let open RawOpaqueData in
   List.flatten [
   register_evals ~-2 [ "-",["A"] ; "i-",["int"] ; "r-",["float"] ] (function
    | [ CData x; CData y ] when ty2 int x y -> (morph2 int (-) x y)
    | [ CData x; CData y ] when ty2 float x y -> (morph2 float (-.) x y)
    | _ -> data_type_error "Wrong arguments to -/i-/r-") ;
   register_evals ~-2 [ "+",["int";"float"] ; "i+",["int"] ; "r+",["float"] ] (function
    | [ CData x; CData y ] when ty2 int x y -> (morph2 int (+) x y)
    | [ CData x; CData y ] when ty2 float x y -> (morph2 float (+.) x y)
    | _ -> data_type_error "Wrong arguments to +/i+/r+") ;
   register_eval ~-2 ("*",["int";"float"]) (function
    | [ CData x; CData y ] when ty2 int x y -> (morph2 int ( * ) x y)
    | [ CData x; CData y] when ty2 float x y -> (morph2 float ( *.) x y)
    | _ -> data_type_error "Wrong arguments to *") ;
   register_eval ~-2 ("/",["float"]) (function
    | [ CData x; CData y] when ty2 float x y -> (morph2 float ( /.) x y)
    | _ -> data_type_error "Wrong arguments to /") ;
   register_eval ~-2 ("mod",["int"]) (function
    | [ CData x; CData y ] when ty2 int x y -> (morph2 int (mod) x y)
    | _ -> data_type_error "Wrong arguments to mod") ;
   register_eval ~-2 ("div",["int"]) (function
    | [ CData x; CData y ] when ty2 int x y -> (morph2 int (/) x y)
    | _ -> data_type_error "Wrong arguments to div") ;
   register_eval ~-2 ("^",["string"]) (function
    | [ CData x; CData y ] when ty2 string x y ->
          of_string (to_string x ^ to_string y)
    | _ -> data_type_error "Wrong arguments to ^") ;
   register_evals ~-1 [ "~",["int";"float"] ; "i~",["int"] ; "r~",["float"] ] (function
    | [ CData x ] when is_int x -> (morph1 int (~-) x)
    | [ CData x ] when is_float x -> (morph1 float (~-.) x)
    | _ -> data_type_error "Wrong arguments to ~/i~/r~") ;
   register_evals 1 [ "abs",["int";"float"] ; "iabs",["int"] ; "rabs",["float"] ] (function
    | [ CData x ] when is_int x -> (map int int abs x)
    | [ CData x ] when is_float x -> (map float float abs_float x)
    | _ -> data_type_error "Wrong arguments to abs/iabs/rabs") ;
   register_evals 2 [ "max",["int";"float"]] (function
    | [ CData x; CData y  ] when ty2 int x y -> (morph2 int max x y)
    | [ CData x; CData y  ] when ty2 float x y -> (morph2 float max x y)
    | _ -> data_type_error "Wrong arguments to abs/iabs/rabs") ;
   register_evals 2 [ "min",["int";"float"]] (function
    | [ CData x; CData y  ] when ty2 int x y -> (morph2 int min x y)
    | [ CData x; CData y  ] when ty2 float x y -> (morph2 float min x y)
    | _ -> data_type_error "Wrong arguments to abs/iabs/rabs") ;
   register_eval 1 ("sqrt",["float"]) (function
    | [ CData x ] when is_float x -> (map float float sqrt x)
    | _ -> data_type_error "Wrong arguments to sqrt") ;
   register_eval 1 ("sin",["float"]) (function
    | [ CData x ] when is_float x -> (map float float sin x)
    | _ -> data_type_error "Wrong arguments to sin") ;
   register_eval 1 ("cos",["float"]) (function
    | [ CData x ] when is_float x -> (map float float cos x)
    | _ -> data_type_error "Wrong arguments to cosin") ;
   register_eval 1 ("arctan",["float"]) (function
    | [ CData x ] when is_float x -> (map float float atan x)
    | _ -> data_type_error "Wrong arguments to arctan") ;
   register_eval 1 ("ln",["float"]) (function
    | [ CData x ] when is_float x -> (map float float log x)
    | _ -> data_type_error "Wrong arguments to ln") ;
   register_eval 1 ("exp",["float"]) (function
    | [ CData x ] when is_float x -> (map float float exp x)
    | _ -> data_type_error "Wrong arguments to exp") ;
   register_eval 1 ("tan",["float"]) (function
    | [ CData x ] when is_float x -> (map float float tan x)
    | _ -> data_type_error "Wrong arguments to tan") ;
   register_eval 1 ("arcsin",["float"]) (function
    | [ CData x ] when is_float x -> (map float float asin x)
    | _ -> data_type_error "Wrong arguments to arcsin") ;
   register_eval 1 ("arccos",["float"]) (function
    | [ CData x ] when is_float x -> (map float float acos x)
    | _ -> data_type_error "Wrong arguments to arccos") ;
   register_eval 2 ("arctan2",["float"]) (function
    | [ CData y; CData x ] when ty2 float y x -> (morph2 float atan2 y x)
    | _ -> data_type_error "Wrong arguments to arctan2") ;
   register_eval 2 ("pow",["float"]) (function
    | [ CData x; CData y ] when ty2 float x y -> (morph2 float Float.pow x y)
    | _ -> data_type_error "Wrong arguments to pow") ;
   register_eval_ty "int_to_real" ["int";"float"] (function
    | [ CData x ] when is_int x -> (map int float float_of_int x)
    | _ -> data_type_error "Wrong arguments to int_to_real") ;
   register_eval_ty "floor" ["float";"int"] (function
    | [ CData x ] when is_float x ->
          (map float int (fun x -> int_of_float (floor x)) x)
    | _ -> data_type_error "Wrong arguments to floor") ;
   register_eval_ty "ceil" ["float";"int"] (function
    | [ CData x ] when is_float x ->
          (map float int (fun x -> int_of_float (ceil x)) x)
    | _ -> data_type_error "Wrong arguments to ceil") ;
   register_eval_ty "truncate" ["float";"int"] (function
    | [ CData x ] when is_float x -> (map float int truncate x)
    | _ -> data_type_error "Wrong arguments to truncate") ;
   register_eval_ty "size" ["string";"int"] (function
    | [ CData x ] when is_string x ->
          of_int (String.length (to_string x))
    | _ -> data_type_error "Wrong arguments to size") ;
   register_eval_ty "chr" ["int";"string"] (function
    | [ CData x ] when is_int x ->
          of_string (String.make 1 (char_of_int (to_int x)))
    | _ -> data_type_error "Wrong arguments to chr") ;
   register_eval_ty "rhc" ["string";"int"] (function
    | [ CData x ] when is_string x && String.length (to_string x) = 1 ->
        of_int (int_of_char (to_string x).[0])
    | _ -> data_type_error "Wrong arguments to rhc") ;
   register_eval_ty "string_to_int" ["string";"int"] (function
    | [ CData x ] when is_string x -> of_int (int_of_string (to_string x))
    | _ -> data_type_error "Wrong arguments to string_to_int") ;
   register_eval_ty "int_to_string" ["int";"string"] (function
    | [ CData x ] when is_int x ->
          of_string (string_of_int (to_int x))
    | _ -> data_type_error "Wrong arguments to int_to_string") ;
   register_eval_ty "substring" ["string";"int";"int";"string"] (function
    | [ CData x ; CData i ; CData j ] when is_string x && ty2 int i j ->
        let x = to_string x and i = to_int i and j = to_int j in
        if i >= 0 && j >= 0 && String.length x >= i+j then
          of_string (String.sub x i j)
        else data_type_error "Wrong arguments to substring"
    | _ -> data_type_error "Wrong argument type to substring") ;
   register_eval_ty "real_to_string" ["float";"string"] (function
    | [ CData x ] when is_float x ->
          of_string (string_of_float (to_float x))
    | _ -> data_type_error "Wrong arguments to real_to_string") ;
   register_eval_ty "string_to_real" ["string";"float"] (function
    | [ CData x ] when is_string x ->
        (match float_of_string_opt (to_string x) with
         | Some f -> of_float f
         | None -> data_type_error ("string_to_real: not a float: " ^ to_string x))
    | _ -> data_type_error "Wrong arguments to string_to_real")
  ]


  let eval ~depth state x =
   let table = ED.State.get ED.CalcHooks.eval state in
   let lookup_eval c = Util.Constants.Map.find c table in
   let module R = (val !r) in let open R in
   let rec eval depth t =
     match deref_head ~depth t with
     | Lam _ -> data_type_error "Evaluation of a lambda abstraction"
     | Builtin _ -> data_type_error "Evaluation of built-in predicate"
     | App (hd,arg,args) ->
       let f =
         try lookup_eval hd
         with Not_found ->
           function
           | [] -> assert false
           | x::xs -> ED.mkApp hd x xs in
       let args = List.map (fun x -> eval depth x) (arg::args) in
       f args
     | AppUVar _ | UVar _ | Discard -> data_error "Evaluation of a non closed term. Maybe delay this predicate call and declare a constraint."
     | Arg _ | AppArg _ -> data_anomaly "Evaluation of a stack term"
     | Const hd as x ->
       let f =
         try lookup_eval hd
         with Not_found -> fun _ -> x in
       f []
     | (Nil | Cons _ as x) -> data_type_error ("Lists cannot be evaluated: " ^ ED.show_term x)
     | CData _ as x -> x
 in
   eval depth x

 let calc =
   let open BuiltIn in
   let open ContextualConversion in
   let open BuiltInPredicate.Notation in
    [
    LPDoc " -- Evaluation --";

    LPCode ":functional pred (is) o:A, i:A.";
    LPCode "X is Y :- calc Y X.";
  
    MLCode(Pred("calc",
      In(BuiltInData.poly "A",  "Expr",
      Out(BuiltInData.poly "A", "Out",
      Read(unit_ctx, "unifies Out with the value of Expr. It can be used in tandem with spilling, eg [f {calc (N + 1)}]"))),
        (fun t _ ~depth _ _ state -> !: (eval ~depth state t))),
    DocAbove);

    LPDoc " --- Operators ---";
    MLCalc (operations default_calc);
    ]

end


module Utils = struct
  let normalize_path = Elpi_util.Util.normalize_path
  let filename_dirsep = Elpi_util.Util.filename_dirsep
  let filename_concat = Elpi_util.Util.filename_concat

  let string_literal s =
    let b = Buffer.create (String.length s + 2) in
    Buffer.add_char b '"';
    String.iter (function
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | c -> Buffer.add_char b c) s;
    Buffer.add_char b '"';
    Buffer.contents b

  let accumulate_text l =
    String.concat "" (List.map (fun s -> "accumulate " ^ string_literal s ^ ".\n") l)

  let lp_list_to_list ~depth t =
    let module R = (val !r) in let open R in
    lp_list_to_list ~depth t

  let list_to_lp_list tl =
    let module R = (val !r) in let open R in
    list_to_lp_list tl

  let get_assignment { ED.contents = t } =
    let module R = (val !r) in
    if t == ED.dummy then None
    else Some t

  let move ~from ~to_ t =
    let module R = (val !r) in let open R in
    hmove ~from ~to_ ?oc:None t

  let beta = BuiltInPredicate.beta

  let clause_of_term ?pp_ctx ?name ?graft ~depth loc term =
    let open EA in
    let module Data = ED.Term in
    let module R = (val !r) in let open R in
    let show i = Format.asprintf "%a" (R.Pp.pp_constant ?pp_ctx) i in
    let buggy_loc = loc in
    (* Format.eprintf "clause: %a\n" ( Pp.uppterm depth [] ~argsdepth:0 ED.empty_env ) term; *)
    let rec aux d ctx t =
      match deref_head ~depth:d t with
      | Data.Const i when i >= 0 && i < depth ->
          data_error "program_of_term: the term is not closed"
      | Data.Const i when i < 0 ->
          Term.mkCon buggy_loc (show i)
      | Data.Const i -> Util.IntMap.find i ctx
      | Data.Lam t ->
          let s = "x" ^ string_of_int d in
          let ctx = Util.IntMap.add d (Term.mkCon buggy_loc s) ctx in
          Term.mkLam buggy_loc s buggy_loc None (aux (d+1) ctx t)
      | Data.App(c,x,xs) ->
          let c = aux d ctx (R.mkConst c) in
          let x = aux d ctx x in
          let xs = List.map (aux d ctx) xs in
          Term.mkApp loc (c :: x :: xs)
      | (Data.Arg _ | Data.AppArg _) -> assert false
      | Data.Cons(hd,tl) ->
          let hd = aux d ctx hd in
          let tl = aux d ctx tl in
          Term.mkSeq [hd;tl]
      | Data.Nil -> Term.mkNil buggy_loc
      | Data.Builtin(c,xs) ->
          let c = Term.mkCon buggy_loc (ED.show_builtin_predicate (fun ?table -> show) c) in
          let xs = List.map (aux d ctx) xs in
          Term.mkApp loc (c :: xs)
      | Data.CData x -> Term.mkC buggy_loc x
      | (Data.UVar _ | Data.AppUVar _) ->
          data_error "program_of_term: the term contains uvars"
      | Data.Discard -> Term.mkCon buggy_loc "_"
    in
    let attributes =
      (match name with Some x -> [Name x] | None -> []) @
      (match graft with
        | Some (`After,x) -> [After x]
        | Some (`Before,x) -> [Before x]
        | Some (`Replace,x) -> [Replace x]
        | Some (`Remove,x) -> [Remove x]
        | None -> []) in
    let body = aux depth Util.IntMap.empty term in
    let ast = [Program.Clause {
          Clause.loc = loc;
          attributes;
          body;
          needs_spilling = ();
        }] in
    let digest = Digest.string (Marshal.to_string ast [Marshal.Closures]) in
    { ast;
      file_name = loc.Util.Loc.source_name;
      deps = [];
      digest ;
    }

  let term_to_raw_term s p ?ctx ~depth t =
    Compiler.runtime_hack_term_to_raw_term s p ?ctx ~depth @@
    Compiler_data.ScopedTerm.of_simple_term_loc t

  let map_acc = BuiltInData.map_acc

  module type Show = Util.Show
  module type ShowKey = Util.ShowKey
  module type Show1 = Util.Show1
  module Map = Util.Map
  module Set = Util.Set
  module IntSet = Util.IntSet
  module LocSet : Util.Set.S with type elt = Ast.Loc.t = Util.Set.Make(Ast.Loc)

  let version_parser = Util.version_parser

  let error_cmp_flex ~depth t1 t2 = data_error "cmp_term on non-ground terms"

let rec cmp_term ~depth t1 t2 =
  let open RawData in
  match look ~depth t1, look ~depth t2 with
  | Nil, Nil -> 0
  | Nil, (Cons _ | Const _ | App _ | Lam _ | Builtin _ | CData _ | UnifVar _) -> -1

  | Cons(x,xs), Cons(y,ys) ->
      let cmp_x = cmp_term ~depth x y in
      if cmp_x == 0 then cmp_term ~depth xs ys
      else cmp_x
  | Cons _, (Const _ | App _ | Lam _ | Builtin _ | CData _ | UnifVar _) -> -1
  | Cons _, Nil -> 1

  | Const c1, Const c2 -> c1 - c2
  | Const _, (App _ | Lam _ | Builtin _ | CData _ | UnifVar _) -> -1
  | Const _, (Cons _ | Nil) -> 1

  | Lam t1, Lam t2 -> cmp_term ~depth:(depth+1) t1 t2
  | Lam _, (App _ | Builtin _ | CData _ | UnifVar _) -> -1
  | Lam _, (Const _ | Cons _ | Nil) -> 1

  | App(c1,x,xs), App(c2,y,ys) ->
      let cmp_c1 = c1 - c2 in
      if cmp_c1 == 0 then
        let cmp_x = cmp_term ~depth x y in
        if cmp_x == 0 then cmp_terms ~depth xs ys else cmp_x
      else cmp_c1
  | App _, (Builtin _ | CData _ | UnifVar _) -> -1
  | App _, (Lam _ | Const _ | Cons _ | Nil) -> 1

  | Builtin(c1,xs), Builtin(c2,ys) ->
      let cmp_c1 = cmp_builtin c1 c2 in
      if cmp_c1 == 0 then cmp_terms ~depth xs ys else cmp_c1
  | Builtin _, (CData _ | UnifVar _) -> -1
  | Builtin _, (App _ | Lam _ | Const _ | Cons _ | Nil) -> 1

  | CData d1, CData d2 -> RawOpaqueData.compare d1 d2
  | CData _, UnifVar _ -> -1
  | CData _, (Builtin _ | App _ | Lam _ | Const _ | Cons _ | Nil) -> 1

  | UnifVar(b1,xs), UnifVar(b2,ys) ->
      if FlexibleData.Elpi.equal b1 b2 then
        if cmp_terms ~depth xs ys == 0 then 0
        else error_cmp_flex ~depth t1 t2
      else error_cmp_flex ~depth t1 t2
  | UnifVar _, (CData _ | Builtin _ | App _ | Lam _ | Const _ | Cons _ | Nil) -> 1

and cmp_terms ~depth l1 l2 =
  match l1, l2 with
  | [], [] -> 0
  | [], _ :: _ -> -1
  | _ :: _, [] -> 1
  | x :: xs, y :: ys ->
      let cmp_x = cmp_term ~depth x y in
      if cmp_x == 0 then cmp_terms ~depth xs ys else cmp_x

let rec check_ground ~depth t =
  let open RawData in
  match look ~depth t with
  | Nil | Const _ | CData _ -> ()
  | Lam t -> check_ground ~depth:(depth + 1) t
  | Cons(x,xs) -> check_ground ~depth x; check_ground ~depth xs
  | Builtin(_,l) -> List.iter (check_ground ~depth) l
  | App(_,x,xs) -> check_ground ~depth x; List.iter (check_ground ~depth) xs
  | UnifVar _ -> raise BuiltInPredicate.No_clause



end

module RawPp = struct
  let term depth fmt t =
    let module R = (val !r) in let open R in
    Pp.uppterm depth [] ~argsdepth:0 ED.empty_env fmt t

  let constraints f c = 
    let module R = (val !r) in let open R in
    Util.pplist ~boxed:true (pp_stuck_goal ?pp_ctx:None) "" f c

  let list = Util.pplist

  module Debug = struct
    let term depth fmt t =
      let module R = (val !r) in let open R in
       Pp.ppterm depth [] ~argsdepth:0 ED.empty_env fmt t
    let show_term = ED.show_term
  end
end

module PPX = struct
  module Doc = struct
    let comment = ED.BuiltInPredicate.pp_comment
    let kind fmt ty ~doc =
      if doc <> "" then begin
        ED.BuiltInPredicate.pp_comment fmt ("% " ^ doc);
        Format.fprintf fmt "@\n"
      end;
      ED.BuiltInPredicate.ADT.document_kind fmt ty
    (* builtin func name Key -> Field1, ..., FieldN, the declaration of an entry of a
       context, a predicate about a bound variable of type Key *)
    let context_entry fmt ~variant:_ ~name ~doc ~key ~args =
      let show = ED.Conversion.show_ty_ast ~prec:ED.Conversion.Arrow in
      let outs =
        if args = [] then ""
        else " -> " ^ String.concat ", " (List.map show args) in
      Format.fprintf fmt "%% context items for %s%s@\n"
        (show key) (if doc = "" then "" else " (" ^ doc ^ ")");
      Format.fprintf fmt "@[<hov2>func %s %s%s.@]@\n@\n" name (ED.Conversion.show_ty_ast ~prec:ED.Conversion.AppArg key) outs

    let constructor fmt ~max_name_len ~variant ~name ~doc ~ty ~args =
      ED.BuiltInPredicate.ADT.document_constructor
        fmt max_name_len name variant doc (List.map (fun x -> (false,ED.Conversion.show_ty_ast ~prec:Arrow x,"")) (args @ [ty]))

    (* a constructor with the type given by [@elpi.code name code] *)
    let custom_constructor fmt ~variant ~name ~doc ~code =
      Format.fprintf fmt "@[<hov2>symb %s :@[<hov> %s@]%s. %% %s@]@\n" name code
        (ED.Global_symbols.show_variant_annotation variant) doc
    type prec_level = ED.Conversion.prec_level = Arrow | AppArg
    let show_ty_ast = ED.Conversion.show_ty_ast
          
  end
  
  (* The contexts of the data derived by the ppx are objects *)
  class ctx (h : Data.hyps) =
    object
      method raw = h
    end

  type 'a ctx_entry = { entry : 'a; depth : int }
  [@@deriving show]

  type 'a ctx_field = 'a ctx_entry Data.Constants.Map.t

  (* The declarations derived by the ppx. A mutable list that is extended from
     the head, to_list reverses it *)
  type declaration = BuiltIn.declaration list ref
  let empty_declaration () = ref []
  let add_declarations r l = List.iter (fun x -> r := x :: !r) l
  let to_list r = List.rev !r

  type ('a,'k,'c,'csts) context = {
    is_entry_for_bound_var : Data.hyp -> Data.constant option;
    to_key : depth:int -> 'a -> 'k;
    push : depth:int -> Data.state -> 'k -> 'a ctx_entry -> Data.state;
    pop : depth:int -> Data.state -> 'k -> Data.state;
    conv : (Data.constant * 'a, 'c, 'csts) ContextualConversion.t;
    init : Data.state -> Data.state;
    get : Data.state -> 'a ctx_field
  }

  let readback_context { conv; to_key; push; is_entry_for_bound_var; init} ctx ~depth hyps constraints state =
    let module CMap = RawData.Constants.Map in
    let filtered_hyps =
      List.fold_left (fun m hyp ->
          match is_entry_for_bound_var hyp with
          | None -> m
          | Some idx ->
              if CMap.mem idx m then
                  data_type_error "more than one context entry for the same bound variable";
              CMap.add idx hyp m) CMap.empty
        hyps in
    let rec aux state gls i =
      if i = depth then state, List.concat (List.rev gls)
      else
        if not (CMap.mem i filtered_hyps) then aux state gls (i + 1)
        else
          let hyp = CMap.find i filtered_hyps in
          let hyp_depth = hyp.Data.hdepth in
          let state, (bound_var, t), gls_t =
            conv.ContextualConversion.readback
                ~depth:hyp_depth ctx constraints state hyp.Data.hsrc in
          assert (bound_var = i);
          let s = to_key ~depth:hyp_depth t in
          let state =
            push ~depth:i state s { entry = t; depth = hyp_depth } in
          aux state (gls_t :: gls) (i + 1) in
    let state = init state in
    aux state [] 0
end
