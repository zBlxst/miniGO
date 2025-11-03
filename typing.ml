open Format
open Lib
open Ast
open Tast
open Seq

let debug = ref false
let file_name = ref ""

let dummy_loc = Lexing.dummy_pos, Lexing.dummy_pos

exception Error of Ast.location * string

let error loc e = raise (Error (loc, e))

module Envstructs = struct
  module M = Map.Make(String)
  type t = structure M.t
  let empty = M.empty
  let find = M.find
  let add env struc = M.add struc.s_name struc env
  let mem = M.mem
  let cardinal = M.cardinal

end

let envstructs = ref Envstructs.empty


module Envfuns = struct
  module M = Map.Make(String)
  type t = function_ M.t
  let empty = M.empty
  let find = M.find
  let add env f = M.add f.fn_name f env
  let mem = M.mem

end

let envfuns = ref Envfuns.empty

let binop_to_string op = match op with
  | Badd -> "+"
  | Bsub -> "-"
  | Bmul -> "*"
  | Bdiv -> "/"
  | Bmod -> "%"
  | Beq -> "=="
  | Bne -> "!="
  | Blt -> "<="
  | Ble -> "<"
  | Bgt -> ">="
  | Bge -> ">"
  | Band -> "&&"
  | Bor -> "||"
  
let unop_to_string op = match op with
  | Uneg -> "-"
  | Unot -> "!"
  | Uamp -> "&"
  | Ustar -> "*"
  
let incdec_to_string op = match op with
  | Inc -> "++"
  | Dec -> "--" 

let rec typ_to_string ty = match ty with
  | Tint -> "int"
  | Tbool -> "bool"
  | Tstring -> "string"
  | Tstruct s -> s.s_name
  | Tptr p -> "*" ^ typ_to_string p
  | Tmany [] -> "void"
  | Tmany [x] -> typ_to_string x
  | Tmany (x :: q) -> (typ_to_string x) ^ ", " ^ typ_to_string (Tmany q)

let pexpr_to_string pex = match pex with
  | PEskip -> "Skip"
  | PEconstant _ -> "Constant"
  | PEbinop _ -> "Binop"
  | PEunop _ -> "Unop"
  | PEnil -> "Nil"
  | PEcall _ -> "Call"
  | PEident _ -> "Ident"
  | PEdot _ -> "Dot"
  | PEassign _ -> "Assign"
  | PEvars _ -> "Vars"
  | PEif _ -> "If" 
  | PEreturn _ -> "Return"
  | PEblock _ -> "Block"
  | PEfor _ -> "For"
  | PEincdec _ -> "IncDec"
  
let rec type_type = function
  | PTident { id = "int" } -> Tint
  | PTident { id = "bool" } -> Tbool
  | PTident { id = "string" } -> Tstring
  | PTident { id } when Envstructs.mem id !envstructs -> Tstruct (Envstructs.find id !envstructs)
  | PTptr ty -> Tptr (type_type ty)
  | _ -> error dummy_loc ("unknown struct ") (* TODO type structure *)



let rec eq_type ty1 ty2 = match ty1, ty2 with
  | Tint, Tint | Tbool, Tbool | Tstring, Tstring -> true
  | Tstruct s1, Tstruct s2 -> s1.s_name = s2.s_name
  | Tptr ty1, Tptr ty2 -> eq_type ty1 ty2
  | Tmany [], Tmany [] -> true
  | Tmany (x :: q), Tmany (y :: r) -> (eq_type x y) && eq_type (Tmany q) (Tmany r)
  | _ -> false

let rec eq_type_ ty1 ty2 = match ty1, ty2 with
  | Tint, Tint | Tbool, Tbool | Tstring, Tstring -> true
  | Tstruct s1, Tstruct s2 -> s1.s_name = s2.s_name
  | Tptr ty1, Tptr ty2 -> eq_type ty1 ty2
  | Tmany [], _ | _, Tmany [] -> true
  | Tmany (x :: q), Tmany (y :: r) -> (eq_type x y) && eq_type (Tmany q) (Tmany r)
  | _ -> false



let rec eq_taille_type ty1 ty2 = match ty1, ty2 with
  | Tmany [], Tmany [] -> true
  | Tmany [], _ | _, Tmany [] -> false
  | Tmany (x :: q), Tmany (y :: r) -> eq_taille_type (Tmany q) (Tmany r)
  | _ -> true


let fmt_used = ref false
let fmt_imported = ref false
let id_global = ref 0
let id_global2 = ref 0


let evar v = { expr_desc = TEident v; expr_typ = v.v_typ }

let new_var =
  let id = ref 0 in
  fun x loc ?(used=false) ty ->
    incr id; id_global := !id;
    { v_name = x; v_id = !id; v_loc = loc; v_typ = ty; v_used = used; v_addr = false }

module Env = struct
  module M = Map.Make(String)
  type t = var M.t
  let find = M.find
  let _added = ref false
  let add env v = if (v.v_name <> "_" || not !_added) then (_added := true; M.add v.v_name v env) else env
  let mem x env = M.mem x env
  let all_vars = ref []
  let check_unused () =
    let check v =
      if v.v_name <> "_" && not v.v_used then error v.v_loc ("Unused variable " ^ v.v_name) in
    List.iter check !all_vars

  let map = M.map


  let var x loc ?used ty env =
    let v = new_var x loc ?used ty in
    all_vars := v :: !all_vars;
    add env v, v

  let var_param x loc ?used ty env =
    let v = new_var x loc ?used ty in
    add env v, v

  let empty = let en = M.empty in let a, _ = var_param "_" dummy_loc (Tmany []) en in a

  (* TODO type () et vecteur de types *)
end

let tvoid = Tmany []
let make d ty = { expr_desc = d; expr_typ = ty }
let stmt d = make d tvoid
let ret_type = ref tvoid
let fun_loc = ref dummy_loc


let rec expr env e = 
 let e, ty, rt = expr_desc env e.pexpr_loc e.pexpr_desc in
  { expr_desc = e; expr_typ = ty }, rt

and expr_desc env loc ex = eprintf "Je fais un %s\n" (pexpr_to_string ex); match ex with
  | PEskip ->
     TEskip, tvoid, false
  | PEconstant c -> (match c with 
      | Cbool _ -> TEconstant c, Tbool, false
      | Cint _ -> TEconstant c, Tint, false
      | Cstring _ -> TEconstant c, Tstring, false)
  | PEbinop (op, e1, e2) -> let a, _ = expr env e1 in let b, _ = expr env e2 in (match a, b, op with
      | ({ expr_desc = ex1; expr_typ = ty1 }), ({ expr_desc = ex2; expr_typ = ty2 }), op when not (eq_type ty1 ty2) -> let pos1, _ = e1.pexpr_loc in let _, pos2 = e2.pexpr_loc in 
  						    	eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot apply \"%s\" on \"%s\" and \"%s\"\n" !file_name pos1.pos_lnum 
  						    	(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (binop_to_string op) (typ_to_string ty1) (typ_to_string ty2); exit 1
      | ({ expr_desc = ex1; expr_typ = ty1 }), ({ expr_desc = ex2; expr_typ = ty2 }), op -> (match op, ty1 with
							|_, Tmany _ -> let pos1, _ = e1.pexpr_loc in let _, pos2 = e2.pexpr_loc in 
  						    		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot apply %s on this amount of elements\n" !file_name pos1.pos_lnum 
  						    		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (binop_to_string op); exit 1
  						        | Beq, _ | Bne, _ | Blt, Tint | Ble, Tint | Bgt, Tint | Bge, Tint -> 
  						        	let r1 = { expr_desc = ex1; expr_typ = ty1 } in let r2 = { expr_desc = ex2; expr_typ = ty2 } in TEbinop(op, r1, r2), Tbool, false
  						    	| Badd, Tint | Bsub, Tint | Bmul, Tint | Bdiv, Tint | Bmod, Tint | Band, Tbool | Bor, Tbool ->
  						    		let r1 = { expr_desc = ex1; expr_typ = ty1 } in let r2 = { expr_desc = ex2; expr_typ = ty2 } in TEbinop(op, r1, r2), ty1, false
  						    	| _, _ -> let pos1, _ = e1.pexpr_loc in let _, pos2 = e2.pexpr_loc in 
  						    		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot apply \"%s\" on \"%s\", please define and use your own function\n" !file_name pos1.pos_lnum 
  						    		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (binop_to_string op) (typ_to_string ty1); exit 1))
    
  | PEunop (Uamp as op, e1) -> let a, _ = expr env e1 in (match a.expr_desc with
      | TEident x -> x.v_used <- true; TEunop(Uamp, a), Tptr x.v_typ, false
      | TEdot (ex, fi) -> TEunop(Uamp, a), Tptr a.expr_typ, false
      | TEunop(Uamp as op2, e1) | TEunop(Ustar as op2, e1) -> TEunop(op2, e1), a.expr_typ, false
      | _ -> let pos1, pos2 = e1.pexpr_loc in 
  		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot apply \"%s\" on anything else than a variable, here it's \"%s\"\n" !file_name pos1.pos_lnum 
  		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (unop_to_string op) (pexpr_to_string e1.pexpr_desc); exit 1)
  
  | PEunop (Uneg | Unot | Ustar as op, e1) -> let ({ expr_desc = ex; expr_typ = ty }, _) = expr env e1 in (match op, ty with
      | Uneg, Tint | Unot, Tbool -> let r1 = { expr_desc = ex; expr_typ = ty } in (match r1.expr_desc with
      	| TEnil -> let pos1, pos2 = e1.pexpr_loc in 
  			eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot apply \"%s\" on the NULL pointer\n" !file_name pos1.pos_lnum 
  			(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (unop_to_string op); exit 1
        | _ -> TEunop(op, r1), ty, false)
      | Ustar, Tptr p -> let r1 = { expr_desc = ex; expr_typ = ty } in TEunop(op, r1), p, false
      | _ -> let pos1, pos2 = e1.pexpr_loc in 
  		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot apply \"%s\" on \"%s\"\n" !file_name pos1.pos_lnum 
  		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (unop_to_string op) (typ_to_string ty); exit 1)
  | PEcall ({id = "fmt.Print"; loc = loc}, el) -> fmt_used := true; (match !fmt_imported with
      |false -> let pos1, pos2 = loc in 
  		  eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot use \"fmt.Print\" when fmt is not imported\n" !file_name pos1.pos_lnum 
  		  (pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
      |true -> let li_expr = ref [] in
     	       let li_typ = ref [] in
               let rec evalue_liste l = (match l with
                 | [] -> ()
                 | x :: q -> let a, _ = expr env x in match a.expr_typ with
                 		| Tbool | Tstring | Tint | Tmany _ | Tptr _ -> (li_expr := a :: !li_expr; li_typ := a.expr_typ :: !li_typ; evalue_liste q)
                 		| _ -> let pos1, pos2 = loc in 
  		  			eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot print objects\n" !file_name pos1.pos_lnum 
  		  			(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1)
               in evalue_liste el; (match !li_expr, !li_typ with 
                 | [x], [y] -> TEprint([x]), y, false
                 | _ -> TEprint(List.rev !li_expr), Tmany (List.rev !li_typ), false))
  | PEcall ({id="new"}, [{pexpr_desc=PEident {id; loc}}]) ->
     let ty = match id with
      | "int" -> Tint | "bool" -> Tbool | "string" -> Tstring
      | id when Envstructs.mem id !envstructs -> Tstruct(Envstructs.find id !envstructs)
      | _ -> error loc ("No such type " ^ id) in
     TEnew ty, Tptr ty, false
  | PEcall ({id="new"}, _) ->
     error loc "New expects a type"
  | PEcall (id, el) ->
      (match Envfuns.mem id.id !envfuns with
        |false -> let pos1, pos2 = id.loc in 
  		  eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe function \"%s\" is not defined\n" !file_name pos1.pos_lnum 
  		  (pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) id.id; exit 1
  	|true -> let f = Envfuns.find id.id !envfuns in let li_res = ref [] in
  			let rec remplir_res li = match li with
  				| [] -> li_res := List.rev !li_res
  				| x :: q -> (let a, _ = expr env x in li_res := a :: !li_res; remplir_res q)
  			in remplir_res el; match f.fn_typ with
  				| li when List.length el <> List.length f.fn_params -> 
  				let pos1, pos2 = id.loc in 
  		  		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe function \"%s\" take %d arguments, %d were given\n" !file_name pos1.pos_lnum 
  		  		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) id.id (List.length f.fn_params) (List.length el); exit 1
  				| [x] -> TEcall(f, !li_res), x, false
  				| _ -> TEcall(f, !li_res), Tmany(f.fn_typ), false)
  			
  | PEfor (e, b) ->
     let ({ expr_desc = ex1; expr_typ = ty1 }, _) = expr env e in
     let ({ expr_desc = ex2; expr_typ = ty2 }, rt2) = expr env b in
     let () = (match ty1 with
      | Tbool -> ()
      | _ ->  let pos1, pos2 = e.pexpr_loc in 
  		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe condition must have the \"bool\" type but has type \"%s\"\n" !file_name pos1.pos_lnum 
  		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string ty1); exit 1)
     in let r1 = { expr_desc = ex1; expr_typ = ty1 } in let r2 = { expr_desc = ex2; expr_typ = ty2 } in TEfor(r1, r2), tvoid, false
  
  | PEif (e1, e2, e3) ->
     let ({ expr_desc = ex1; expr_typ = ty1 }, _) = expr env e1 in
     let ({ expr_desc = ex2; expr_typ = ty2 }, rt2) = expr env e2 in
     let ({ expr_desc = ex3; expr_typ = ty3 }, rt3) = expr env e3 in
     let () = (match ty1 with
      | Tbool -> ()
      | _ ->  let pos1, pos2 = e1.pexpr_loc in 
  		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe condition must have the \"bool\" type but has type \"%s\"\n" !file_name pos1.pos_lnum 
  		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string ty1); exit 1)
     in (match rt2, rt3 with
      | false, false | false, true | true, false -> let a = { expr_desc = ex1; expr_typ = ty1 } in let b = { expr_desc = ex2; expr_typ = ty2 } in let c = { expr_desc = ex3; expr_typ = ty3 } in TEif(a, b, c), tvoid, false
      | true, true -> let a = { expr_desc = ex1; expr_typ = ty1 } in let b = { expr_desc = ex2; expr_typ = ty2 } in let c = { expr_desc = ex3; expr_typ = ty3 } in TEif(a, b, c), tvoid, true)
  | PEnil ->
     TEnil, tvoid, false
  | PEident {id=id} ->
     (try let v = Env.find id !env in v.v_used <- true; TEident v, v.v_typ, false
      with Not_found -> error loc ("Unbound variable " ^ id))
  | PEdot (e, id) ->
     let ({ expr_desc = ex1; expr_typ = ty1 }, _) = expr env e in (match ty1 with
      | Tstruct st when Hashtbl.mem st.s_fields id.id -> let fi = Hashtbl.find st.s_fields id.id in let a = { expr_desc = ex1; expr_typ = ty1 } in TEdot(a, fi), fi.f_typ, false
      | Tptr (Tstruct st) when Hashtbl.mem st.s_fields id.id -> let fi = Hashtbl.find st.s_fields id.id in let a, _ = expr env ({pexpr_desc = PEunop(Ustar, e); pexpr_loc = e.pexpr_loc}) in TEdot(a, fi), fi.f_typ, false
      | Tstruct st | Tptr (Tstruct st) -> let pos1, pos2 = id.loc in 
  			eprintf "Error in file \"%s\", line %d, characters %d-%d :\nStructure \"%s\" doesn't have a field called \"%s\"\n" !file_name pos1.pos_lnum 
  			(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) st.s_name id.id; exit 1
      | _ -> let pos1, pos2 = id.loc in 
  		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe dot operator should be used on a object, not a \"%s\"\n" !file_name pos1.pos_lnum 
  		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string ty1); exit 1)
  | PEassign (lvl, el) -> 
     (match el with 
     | [] -> TEskip, tvoid, false
     | _ ->
     let identity x = x in
     let copy = Env.map identity !env in (match el with 
      | [{pexpr_desc = PEcall (id, pexprli); pexpr_loc = loc} as pecall] ->
       	      let f, _ = expr env pecall in 
       	      let li_ge = ref [] in
       	      let li_typ = ref [] in
       	      let rec rempli_listes li = (match li with
       	      	| [] -> ()
       	      	| x :: q -> let a, _ = expr env x in (match a.expr_desc with
       	      		| TEident v -> v.v_used <- (Env.find v.v_name copy).v_used; li_ge := a :: !li_ge; li_typ := a.expr_typ :: !li_typ; rempli_listes q
       	      		| TEdot _ | TEunop(Ustar, _) -> li_ge := a :: !li_ge; li_typ := a.expr_typ :: !li_typ; rempli_listes q
       	      		| _ -> let pos1, pos2 = x.pexpr_loc in 
  					eprintf "Error in file \"%s\", line %d, characters %d-%d :\nValues on the left hand side is not a l-value, here it's \"%s\"\n" !file_name pos1.pos_lnum 
  					(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (pexpr_to_string x.pexpr_desc); exit 1)) in rempli_listes lvl; eprintf "%d" (List.length lvl); 
  	      let typ_li_typ = ref tvoid in (match !li_typ with 
  	        | [x] -> typ_li_typ := x
  	        | _ -> typ_li_typ := Tmany !li_typ);
  	      (match eq_type_ !typ_li_typ f.expr_typ with
  	      	| false -> let pos1, pos2 = loc in 
  				eprintf "Error in file \"%s\", line %d, characters %d-%d :\nType \"%s\" doesn't match with the type \"%s\"\n" !file_name pos1.pos_lnum 
  				(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string !typ_li_typ) (typ_to_string f.expr_typ); exit 1
  		| true -> TEassign(!li_ge, [f]), f.expr_typ, false)
      | _ -> let li_ge = ref [] in
             let li_d = ref [] in 
             let li_typ = ref [] in 
             let rec rempli_listes li1 li2 = (match li1, li2 with
     	      	| [], [] -> ()
     	      	| x :: q, [] | [], x :: q -> let pos1, pos2 = x.pexpr_loc in 
  						eprintf "Error in file \"%s\", line %d, characters %d-%d :\nYou need as many variables as values\n" !file_name pos1.pos_lnum 
  						(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
  		| x :: q, y :: r -> let a, _ = expr env x in let b, _ = expr env y in (match a.expr_desc with 
  					| TEident v when not (eq_type b.expr_typ tvoid) -> if not (eq_type_ a.expr_typ b.expr_typ) then
  					      			(let pos1, pos2 = x.pexpr_loc in 
  								eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe types don't match : \"%s\" and \"%s\"\n" !file_name pos1.pos_lnum 
  								(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string a.expr_typ) (typ_to_string b.expr_typ); exit 1)
  					      		else (v.v_used <- (Env.find v.v_name copy).v_used; li_ge := a :: !li_ge; li_d := b :: !li_d; li_typ := a.expr_typ :: !li_typ; rempli_listes q r)
  					| TEident v -> (match a.expr_typ with
  							| Tptr _ -> v.v_used <- (Env.find v.v_name copy).v_used; li_ge := a :: !li_ge; li_d := b :: !li_d; li_typ := a.expr_typ :: !li_typ; rempli_listes q r
  							| _ -> let pos1, pos2 = x.pexpr_loc in 
  								eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe variable must be a pointer if you want to set it to nil\n" !file_name pos1.pos_lnum 
  								(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1)
  					| TEdot _ -> if not (eq_type a.expr_typ b.expr_typ) then
  					      			(let pos1, pos2 = x.pexpr_loc in 
  								eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe types don't match : \"%s\" and \"%s\"\n" !file_name pos1.pos_lnum 
  								(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string a.expr_typ) (typ_to_string b.expr_typ); exit 1)
  					      		else (li_ge := a :: !li_ge; li_d := b :: !li_d; li_typ := a.expr_typ :: !li_typ; rempli_listes q r)
  					| TEunop(Ustar, _) -> if not (eq_type a.expr_typ b.expr_typ) then
  					      				(let pos1, pos2 = x.pexpr_loc in 
  									eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe types don't match : \"%s\" and \"%s\"\n" !file_name pos1.pos_lnum 
  									(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string a.expr_typ) (typ_to_string b.expr_typ); exit 1)
  					      			else (li_ge := a :: !li_ge; li_d := b :: !li_d; li_typ := a.expr_typ :: !li_typ; rempli_listes q r)
  					
  					| _ -> let pos1, pos2 = x.pexpr_loc in 
  						eprintf "Error in file \"%s\", line %d, characters %d-%d :\nValues on the left hand side of an assign must be variables\n" !file_name pos1.pos_lnum 
  						(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1))
  	      in rempli_listes lvl el; 
  	      (match !li_typ with
  	      	|[x] -> TEassign(!li_ge, !li_d), x, false
  	      	| _ -> TEassign(!li_ge, !li_d), Tmany !li_typ, false)))
  | PEreturn el ->
     let li_expr = ref [] in
     let li_typ = ref [] in
     let rec evalue_liste l = (match l with
      | [] -> ()
      | x :: q -> let a, _ = expr env x in li_expr := a :: !li_expr; li_typ := a.expr_typ :: !li_typ; evalue_liste q)
     in evalue_liste el; (match !li_expr, !li_typ with 
      | [x], [y] when eq_type y !ret_type -> TEreturn([x]), y, true
      | li1, li2 when eq_type (Tmany li2) !ret_type -> TEreturn(List.rev li1), Tmany (List.rev li2), true
      | _ -> (match el with 
      	|[] -> let pos1, pos2 = !fun_loc in 
  		 eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThis function should return something of type \"%s\"\n" !file_name pos1.pos_lnum 
  		 (pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string !ret_type); exit 1
  	|x :: q when !ret_type = tvoid -> let pos1, pos2 = x.pexpr_loc in 
  						eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThis function returns \"%s\" but should not return any value\n" !file_name pos1.pos_lnum 
  						(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string (Tmany (List.rev !li_typ))); exit 1
      	|x :: q -> let pos1, pos2 = x.pexpr_loc in 
  			eprintf "Error in file \"%s\", line %d, characters %d-%d :\nReturn type is \"%s\" and should be \"%s\"\n" !file_name pos1.pos_lnum 
  			(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string (Tmany (List.rev !li_typ))) (typ_to_string !ret_type); exit 1))
  | PEblock el ->
     let identity x = x in
     let copy = Env.map identity !env in
     let li = ref [] in
     let is_return = ref false in id_global2 := !id_global; let id = !id_global in 
     let rec evalue_liste l = match l with
      | [] -> ()
      | x :: q -> let a, b = expr env x in li := a :: !li; is_return := b; evalue_liste q
       in evalue_liste el; id_global2 := id; env := copy; (match !li, !is_return with
       			   	| _, false -> TEblock(List.rev !li), tvoid, false
       				| { expr_desc = e; expr_typ = ty } :: q, _ -> TEblock(List.rev !li), ty, true
       				| _, _ -> eprintf "This error should not even exist, so it won't appear on anyone's screen, I hope\n"; exit 1)
  | PEincdec (e, op) -> let ({ expr_desc = ex; expr_typ = ty }, _) = expr env e in (match ex, ty with
      | TEident _, Tint -> let r = { expr_desc = ex; expr_typ = ty } in TEincdec(r, op), Tint, false
      | _ -> let pos1, pos2 = e.pexpr_loc in 
  		eprintf "Error in file \"%s\", line %d, characters %d-%d :\nCannot apply \"%s\" on something which is not an int variable. Here it's \"%s\"\n" !file_name pos1.pos_lnum 
  		(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (incdec_to_string op) (typ_to_string ty); exit 1)
     
  | PEvars (ids, ptp, pes) ->
     let () = (match ids, ptp, pes with
      | x :: q, None, [] -> let pos1, pos2 = x.loc in 
  				eprintf "Error in file \"%s\", line %d, characters %d-%d :\nWhen declaring variables you should at least precise the type or a value\n" !file_name pos1.pos_lnum 
  				(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
      | _ -> ()) in 
      (match ptp with
      	| None -> (match pes with
      		| [{pexpr_desc = PEcall (id, pexprli); pexpr_loc = loc} as pecall] -> 
      			let f, _ = expr env pecall in
      		    	let li_vars = ref [] in
      		    	let li_exprs = ref [] in
      		    	let rec traite_ids ids ty = (match ids, ty with
      		    		| [], Tmany [] -> ()
      		    		| [], _ -> let pos1, pos2 = loc in 
  					eprintf "Error in file \"%s\", line %d, characters %d-%d :\nYour function returns to many values, please consider using the \"_\" to throw the values\n" !file_name pos1.pos_lnum 
  					(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
  				| x :: q, Tmany [] -> let pos1, pos2 = loc in 
  					eprintf "Error in file \"%s\", line %d, characters %d-%d :\nToo much variables to assign\n" !file_name pos1.pos_lnum 
  					(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
  				| x :: q, Tint | x :: q, Tbool | x :: q, Tstring | x :: q, Tstruct _ | x :: q, Tptr _ -> 
  					if (Env.mem x.id !env && (Env.find x.id !env).v_id > !id_global2) then 
  					(let pos1, pos2 = loc in 
  						eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe variable \"%s\" already exists\n" !file_name pos1.pos_lnum 
  						(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) x.id; exit 1) else (let a, b = Env.var x.id x.loc ty !env in env := a; li_vars := b :: !li_vars; traite_ids q tvoid)
  				| x :: q, Tmany([y]) -> traite_ids (x :: q) y
  				| x :: q, Tmany (y :: r) ->
					if (Env.mem x.id !env && (Env.find x.id !env).v_id > !id_global2) then 
  					(let pos1, pos2 = loc in 
  						eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe variable \"%s\" already exists\n" !file_name pos1.pos_lnum 
  						(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) x.id; exit 1) 
  					else (let a, b = Env.var x.id x.loc y !env in env := a; li_vars := b :: !li_vars; li_exprs := ({pexpr_desc = PEident x; pexpr_loc = x.loc}) :: !li_exprs; 
  					traite_ids q (Tmany r))) in traite_ids ids f.expr_typ; 
  					let ex, _ = expr env ({pexpr_desc = PEassign ((List.rev !li_exprs), pes); pexpr_loc = loc}) 
  						in TEblock ([{expr_desc = TEvars (List.rev !li_vars); expr_typ = tvoid}; ex]), tvoid, false

  		| _ -> let li_vars = ref [] in
  		       let li_typs = ref [] in 
  		       let li_exprs = ref [] in
  		       let rec traite_ids ids pes = (match ids, pes with
  		       	| [], [] -> ()
  		       	| [], _ -> let pos1, pos2 = loc in 
  					eprintf "Error in file \"%s\", line %d, characters %d-%d :\nToo few variables to assign\n" !file_name pos1.pos_lnum 
  					(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
  			| _, [] -> let pos1, pos2 = loc in 
  					eprintf "Error in file \"%s\", line %d, characters %d-%d :\nToo much variables to assign\n" !file_name pos1.pos_lnum 
  					(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
  			| x :: q, y :: r -> 
  				if (Env.mem x.id !env && (Env.find x.id !env).v_id > !id_global2 && x.id <> "_") then 
  					(let pos1, pos2 = loc in 
  						eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe variable \"%s\" already exists\n" !file_name pos1.pos_lnum 
  						(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) x.id; exit 1) 
  				else (let z, _ = expr env y in let a, b = Env.var x.id x.loc z.expr_typ !env in env := a; li_vars := b :: !li_vars; li_typs := z.expr_typ :: !li_typs;
  				li_exprs := ({pexpr_desc = PEident x; pexpr_loc = x.loc}) :: !li_exprs; traite_ids q r)) in traite_ids ids pes; 
  			let ex, _ = expr env ({pexpr_desc = PEassign ((List.rev !li_exprs), pes); pexpr_loc = loc}) 
  						in TEblock ([{expr_desc = TEvars (List.rev !li_vars); expr_typ = tvoid}; ex]), tvoid, false)
  			
  	| Some ty -> (match type_type ty with
  		     | Tmany _ -> let li_vars = ref [] in
  		     		  let li_typs = ref [] in
  		     		  let li_exprs = ref [] in
  		     		  let rec traite_ids ids ty = match ids, ty with
  		     			| [], Tmany [] -> ()
  		     			| [], _ | _, Tmany [] -> let pos1, pos2 = dummy_loc in 
  						eprintf "Error in file \"%s\", line %d, characters %d-%d :\nFeels like something's wrong\n" !file_name pos1.pos_lnum 
  						(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol); exit 1
  					| x :: q, Tmany (y :: r) when (Env.mem x.id !env && x.id <> "_")-> let pos1, pos2 = x.loc in 
  									eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe variable \"%s\" is already defined \n" !file_name pos1.pos_lnum 
  									(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) x.id; exit 1
  					| x :: q, Tmany (y :: r) -> let a, b = Env.var x.id x.loc y !env in env := a; li_vars := b :: !li_vars; li_typs := y :: !li_typs; 
  									li_exprs := ({pexpr_desc = PEident x; pexpr_loc = x.loc}) :: !li_exprs; traite_ids q (Tmany r)
  					| _ -> failwith "This case is just to remove the warning and has no other use" 
  					in traite_ids ids (type_type ty); (match pes with
  								| [] -> TEvars(List.rev !li_vars), Tmany (List.rev !li_typs), false
  								| x :: q -> let ex, _ = expr env ({pexpr_desc = PEassign ((List.rev !li_exprs), pes); pexpr_loc = x.pexpr_loc}) 
  										in TEblock ([{expr_desc = TEvars (List.rev !li_vars); expr_typ = Tmany(List.rev !li_typs)}; ex]), Tmany (List.rev !li_typs), false) 
  		     | ty2 -> let li_vars = ref [] in
  		     		  let li_typs = ref [] in
  		     		  let li_exprs = ref [] in
  		     		  let rec traite_ids ids = match ids with
  		     			| [] -> ()
  					| x :: q when (Env.mem x.id !env && x.id <> "_") -> let pos1, pos2 = x.loc in 
  									eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThe variable \"%s\" is already defined \n" !file_name pos1.pos_lnum 
  									(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) x.id; exit 1
  					| x :: q -> let a, b = Env.var x.id x.loc ty2 !env in env := a; li_vars := b :: !li_vars; li_typs := ty2 :: !li_typs; 
  									li_exprs := ({pexpr_desc = PEident x; pexpr_loc = x.loc}) :: !li_exprs; traite_ids q
  					in traite_ids ids; (match pes with
  								| [] -> TEvars(List.rev !li_vars), Tmany (List.rev !li_typs), false
  								| x :: q -> let ex, _ = expr env ({pexpr_desc = PEassign ((List.rev !li_exprs), pes); pexpr_loc = x.pexpr_loc}) 
  										in TEblock ([{expr_desc = TEvars (List.rev !li_vars); expr_typ = Tmany(List.rev !li_typs)}; ex]), Tmany (List.rev !li_typs), false)))
  					
  						




let found_main = ref false

(* 1. declare structures *)

let () = 
  let ts = {s_name = "int"; s_fields = Hashtbl.create 1} in envstructs := Envstructs.add !envstructs ts;
  let ts = {s_name = "string"; s_fields = Hashtbl.create 1} in envstructs := Envstructs.add !envstructs ts;
  let ts = {s_name = "bool"; s_fields = Hashtbl.create 1} in envstructs := Envstructs.add !envstructs ts

let phase1 = function
  | PDstruct { ps_name = { id = id; loc = loc }} -> if not (Envstructs.mem id !envstructs) then (let ps = { s_name = id; s_fields = Hashtbl.create 1} in envstructs := Envstructs.add !envstructs ps)
  						    else (let pos1, pos2 = loc in 
  						    	eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s is already a structure\n" !file_name pos1.pos_lnum (pos1.pos_cnum - pos1.pos_bol) 
  						    	(pos2.pos_cnum - pos2.pos_bol) id; exit 1)  
  | PDfunction _ -> ()

	

let rec sizeof = function
  | Tint | Tbool | Tstring | Tptr _ -> 8
  | Tmany [] -> 0
  | Tmany (x :: q) -> sizeof x + sizeof (Tmany (q))
  | Tstruct { s_fields = fields } -> Hashtbl.fold sum_for_hashtbl fields 0

and sum_for_hashtbl a b c = c + sizeof b.f_typ + 16

(* 2. declare functions and type fields *)

let rec in_liste el li = match li with
  |[] -> false
  |x :: q when x = el -> true
  |x :: q -> in_liste el q

let verif_unicite_params li =
  let valeurs = ref [] in
  let rec verif li = match li with
    |[] -> true
    |(x, y) :: q when in_liste x.id !valeurs -> let pos1, pos2 = x.loc in 
  						  (eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s is already an argument\n" !file_name pos1.pos_lnum (pos1.pos_cnum - pos1.pos_bol) 
  						  (pos2.pos_cnum - pos2.pos_bol) x.id; exit 1)
    |(x, y) :: q -> (valeurs := x.id :: !valeurs; verif q)
  in verif li

let rec verif_type_params li = match li with
  |[] -> true
  |(x, PTident i) :: q when Envstructs.mem i.id !envstructs -> verif_type_params q 
  |(x, PTident i) :: q -> let pos1, pos2 = i.loc in 
  			    eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s is not a correct type\n" !file_name pos1.pos_lnum (pos1.pos_cnum - pos1.pos_bol) 
  			    (pos2.pos_cnum - pos2.pos_bol) i.id; exit 1
  |(x, PTptr p) :: q -> verif_type_params ((x, p) :: q)
  
let rec verif_pf_typ tyl = match tyl with
  |[] -> true
  |(PTident {id}) :: q when Envstructs.mem id !envstructs -> verif_pf_typ q
  |(PTident {id; loc}) :: _ -> let pos1, pos2 = loc in 
  				eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s is not defined\n" !file_name pos1.pos_lnum (pos1.pos_cnum - pos1.pos_bol) 
  				(pos2.pos_cnum - pos2.pos_bol) id; exit 1
  |(PTptr p) :: q -> verif_pf_typ (p :: q)
  
let verif_unicite_attrib li =
  let valeurs = ref [] in
  let rec verif li = match li with
    |[] -> true
    |(x, y) :: q when in_liste x.id !valeurs -> let pos1, pos2 = x.loc in 
  						  eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s is already an attribute\n" !file_name pos1.pos_lnum (pos1.pos_cnum - pos1.pos_bol) 
  						  (pos2.pos_cnum - pos2.pos_bol) x.id; exit 1
    |(x, y) :: q -> (valeurs := x.id :: !valeurs; verif q)
  in verif li


let rec verif_type_attrib li = match li with
  |[] -> true
  |(x, PTident i) :: q when Envstructs.mem i.id !envstructs -> verif_type_attrib q 
  |(x, PTident i) :: q -> let pos1, pos2 = i.loc in 
  			    eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s is not a correct type\n" !file_name pos1.pos_lnum (pos1.pos_cnum - pos1.pos_bol) 
 			    (pos2.pos_cnum - pos2.pos_bol) i.id; exit 1
  |(x, PTptr p) :: q -> verif_type_attrib ((x, p) :: q)

let f_ofs_glob = ref 0

let pfield_to_str_field pf = incr f_ofs_glob; let i, pty = pf in i.id, {f_name=i.id; f_typ=type_type pty; f_ofs= !f_ofs_glob}

let pstruct_to_tstruct ps = let {ps_name; ps_fields} = ps in
  let st = Envstructs.find ps_name.id !envstructs in 
  let rec traite_liste li = match li with
    | [] -> ()
    | x :: q -> let a, b = pfield_to_str_field x in Hashtbl.add st.s_fields a b; traite_liste q in traite_liste ps_fields; f_ofs_glob := 0

let pfparams_to_fnparams li = 
  let env = Env.empty in 
  let li_res = ref [] in 
  let rec rempli_res li = (match li with
    | [] -> li_res := List.rev !li_res
    | (x, y) :: q -> let _, v = Env.var_param x.id x.loc (type_type y) env in (li_res := v :: !li_res; rempli_res q))
  in rempli_res li; !li_res
  
let type_type_ret li = 
  let li_res = ref [] in
  let rec rempli_res li = (match li with
    | [] -> li_res := List.rev !li_res
    | x :: q -> li_res := (type_type x) :: !li_res; rempli_res q) 
  in rempli_res li; !li_res   
   
let pfun_to_tfun pf = 
  let id = pf.pf_name.id in 
  let params = pf.pf_params in
  let ret_typs = pf.pf_typ in
  {fn_name = id; fn_params = pfparams_to_fnparams params; fn_typ = type_type_ret ret_typs}
  


let phase2 = function
  | PDfunction { pf_name={id; loc}; pf_params=(x :: q); pf_typ=tyl; } when id = "main"-> let pos1, pos2 = loc in 
  						    					eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s function does not take any argument\n" !file_name pos1.pos_lnum 
  						    					(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) id; exit 1
  | PDfunction { pf_name={id; loc}; pf_params=pl; pf_typ=(x :: q); } when id = "main"-> let pos1, pos2 = loc in 
  						    					eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s function does not return any value\n" !file_name pos1.pos_lnum 
  						    					(pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) id; exit 1
  | PDfunction { pf_name={id; loc}; pf_params=pl; pf_typ=tyl; } when id = "main" -> let f = { pf_name={id = id; loc = loc}; pf_params=pl; pf_typ=tyl; pf_body = {pexpr_desc = PEskip; pexpr_loc = loc} } 
  						    		   			in (envfuns := Envfuns.add !envfuns (pfun_to_tfun f); found_main := true)					    					
  						    			
  | PDfunction { pf_name={id; loc}; pf_params=pl; pf_typ=tyl; } -> if Envfuns.mem id !envfuns then (let pos1, pos2 = loc in 
  						    			eprintf "Error in file \"%s\", line %d, characters %d-%d :\n%s is already a function\n" !file_name pos1.pos_lnum (pos1.pos_cnum - pos1.pos_bol) 
  						    			(pos2.pos_cnum - pos2.pos_bol) id; exit 1)
  						    		   else if not (verif_unicite_params pl) then ()
  						    		   else if not (verif_type_params pl) then ()
  						    		   else if (verif_pf_typ tyl) then (let f = { pf_name={id = id; loc = loc}; pf_params=pl; pf_typ=tyl; pf_body = {pexpr_desc = PEskip; pexpr_loc = loc} } 
  						    		   					in envfuns := Envfuns.add !envfuns (pfun_to_tfun f)) 
  						    			
  | PDstruct { ps_name = {id; loc}; ps_fields = fl } -> if (verif_unicite_attrib fl) && (verif_type_attrib fl) then (let ps = { ps_name = {id = id; loc = loc}; ps_fields = fl } in pstruct_to_tstruct ps)

(* 3. type check function bodies *)
let li_typ = ref []

let seq_to_list s = 
  let res = ref [] in
  let add a = res := a :: !res in
  iter add s; !res

let decl = function
  | PDfunction { pf_name={id; loc}; pf_params = pparams; pf_body = e; pf_typ=tyl } ->
    let f = Envfuns.find id !envfuns in
    li_typ := []; fun_loc := loc; 
    let rec rempli_li_typ li = match li with
    	| [] -> li_typ := List.rev !li_typ
    	| x :: q -> li_typ := (type_type x) :: !li_typ; rempli_li_typ q in rempli_li_typ tyl; 
    (match !li_typ with
    	 |[x] -> ret_type := x
    	 |_ -> ret_type := Tmany(!li_typ));
    let env = ref Env.empty in 
    let rec rempli_env li = match li with
      | [] -> ()
      | x :: q -> let a = Env.add !env x in env := a; rempli_env q in rempli_env f.fn_params;
    let e, rt = expr env e in if (not rt && !li_typ <> []) then (let pos1, pos2 = !fun_loc in 
  						    		   eprintf "Error in file \"%s\", line %d, characters %d-%d :\nThis function must return something of type \"%s\" but doesn't even return\n" !file_name pos1.pos_lnum 
  						    		   (pos1.pos_cnum - pos1.pos_bol) (pos2.pos_cnum - pos2.pos_bol) (typ_to_string !ret_type); exit 1) 
    							   else (TDfunction (f, e))
  | PDstruct {ps_name={id}} ->
     let s = Envstructs.find id !envstructs in
     let n = (Envstructs.cardinal !envstructs - 1) in
     let rec parcours st n = let sqa = seq_to_list (Hashtbl.to_seq_keys s.s_fields) in let sqb = seq_to_list (Hashtbl.to_seq_values s.s_fields) in
     	let rec parcours_listes sqa sqb n = (match sqa, sqb, n with
     	|[], _, n | _, [], n -> true
     	|x :: q, y :: r, 0 -> x <> id
     	|x :: q, y :: r, n -> (match y.f_typ with
     				|Tint | Tbool | Tstring | Tmany _ | Tptr _ -> parcours_listes q r n
     				|Tstruct s -> (parcours s (n-1)) && (parcours_listes q r n))) in parcours_listes sqa sqb n in if not (parcours s n) then error dummy_loc "Recursive structures detected" else TDstruct s

let file ~debug:b (imp, dl) file_n =
  file_name := file_n;
  debug := b;
  fmt_imported := imp;
  List.iter phase1 dl;
  List.iter phase2 dl;
  if not !found_main then error dummy_loc "Missing method main";
  let dl = List.map decl dl in
  Env.check_unused ();
  if imp && not !fmt_used then error dummy_loc "Fmt imported but not used";
  dl
