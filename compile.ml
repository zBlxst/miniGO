(* étiquettes
     F_function      entrée fonction
     E_function      sortie fonction
     L_xxx           sauts
     S_xxx           chaîne

   expression calculée avec la pile si besoin, résultat final dans %rdi

   fonction : arguments sur la pile, résultat dans %rax ou sur la pile

            res k
            ...
            res 1
            arg n
            ...
            arg 1
            adr. retour
   rbp ---> ancien rbp
            ...
            var locales
            ...
            calculs
   rsp ---> ...

*)

open Format
open Ast
open Tast
open X86_64

let debug = ref false

let strings = Hashtbl.create 32
let alloc_string =
  let r = ref 0 in
  fun s ->
    incr r;
    let l = "S_" ^ string_of_int !r in
    Hashtbl.add strings l s;
    l

let malloc n = movq (imm n) (reg rdi) ++ call "malloc"
let allocz n = movq (imm n) (reg rdi) ++ call "allocz"

let sizeof = Typing.sizeof
let tvoid = Tmany []


let new_label =
  let r = ref 0 in fun () -> incr r; "L_" ^ string_of_int !r

type env = {
  exit_label: string;
  ofs_this: int;
  nb_locals: int ref; (* maximum *)
  next_local: int; (* 0, 1, ... *)
  size_malloc : int;
}

let empty_env =
  { exit_label = ""; ofs_this = -1; nb_locals = ref 0; next_local = 0; size_malloc = 0 }

let mk_bool d = { expr_desc = d; expr_typ = Tbool }

(* f reçoit le label correspondant à ``renvoyer vrai'' *)
let compile_bool f =
  let l_true = new_label () and l_end = new_label () in
  f l_true ++
  movq (imm 0) (reg rdi) ++ jmp l_end ++
  label l_true ++ movq (imm 1) (reg rdi) ++ label l_end

let rec expr env e = match e.expr_desc with
  | TEskip ->
    nop
  | TEconstant (Cbool true) ->
    movq (imm 1) (reg rdi)
  | TEconstant (Cbool false) ->
    movq (imm 0) (reg rdi)
  | TEconstant (Cint x) ->
    movq (imm64 x) (reg rdi)
  | TEnil ->
    xorq (reg rdi) (reg rdi)
  | TEconstant (Cstring s) -> (match s with
      | "\n" -> movq (ilab "S_new_line") (reg rdi)
      | " " -> movq (ilab "S_space") (reg rdi)
      | "true" -> movq (ilab "S_true") (reg rdi)
      | "false" -> movq (ilab "S_false") (reg rdi)
      | _-> let l = alloc_string s in movq (ilab l) (reg rdi))
  | TEbinop (Band, e1, e2) ->
    let l1 = new_label () in let l2 = new_label () in
    expr env e1 ++ testq (reg rdi) (reg rdi) ++ jz l1 ++ expr env e2 ++ testq (reg rdi) (reg rdi) ++ jz l1 ++ movq (imm 1) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 0) (reg rdi) ++ label l2
  | TEbinop (Bor, e1, e2) ->
    let l1 = new_label () in let l2 = new_label () in
    expr env e1 ++ testq (reg rdi) (reg rdi) ++ jnz l1 ++ expr env e2 ++ testq (reg rdi) (reg rdi) ++ jnz l1 ++ movq (imm 0) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 1) (reg rdi) ++ label l2
  | TEbinop (Blt | Ble | Bgt | Bge | Beq | Bne as op, e1, e2) ->
    let l1 = new_label () in let l2 = new_label () in
    (match op with
      | Blt -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ cmpq (reg rdi) (reg rsi) ++ jl  l1 ++ movq (imm 0) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 1) (reg rdi) ++ label l2
      | Ble -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ cmpq (reg rdi) (reg rsi) ++ jle l1 ++ movq (imm 0) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 1) (reg rdi) ++ label l2
      | Bgt -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ cmpq (reg rdi) (reg rsi) ++ jg  l1 ++ movq (imm 0) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 1) (reg rdi) ++ label l2
      | Bge -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ cmpq (reg rdi) (reg rsi) ++ jge l1 ++ movq (imm 0) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 1) (reg rdi) ++ label l2
      | Beq -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ cmpq (reg rdi) (reg rsi) ++ je  l1 ++ movq (imm 0) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 1) (reg rdi) ++ label l2 
      | _   -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ cmpq (reg rdi) (reg rsi) ++ jne l1 ++ movq (imm 0) (reg rdi) ++ jmp l2 ++ label l1 ++ movq (imm 1) (reg rdi) ++ label l2)
  | TEbinop (Badd | Bsub | Bmul | Bdiv | Bmod as op, e1, e2) ->
    (match op with
      | Badd -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ addq (reg rsi) (reg rdi)
      | Bsub -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ subq (reg rsi) (reg rdi)
      | Bmul -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ imulq (reg rsi) (reg rdi)
      | Bdiv -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ xorq (reg rdx) (reg rdx) ++ movq (reg rsi) (reg rax) ++ idivq (reg rsi) ++ movq (reg rax) (reg rdi)
      | _    -> expr env e1 ++ pushq (reg rdi) ++ expr env e2 ++ popq rsi ++ xorq (reg rdx) (reg rdx) ++ movq (reg rsi) (reg rax) ++ idivq (reg rsi) ++ movq (reg rdx) (reg rdi))
  | TEunop (Uneg, e1) ->
    expr env e1 ++ negq (reg rdi)
  | TEunop (Unot, e1) ->
    expr env e1 ++ notq (reg rdi)
  | TEunop (Uamp, e1) ->
    (match e1.expr_desc with 
      | TEident x -> expr env e1 ++ movq (reg rbp) (reg rdi) ++ let ofse = if x.v_id >= env.ofs_this then (x.v_id - env.ofs_this + 1) else (x.v_id - env.ofs_this) in subq (imm (8 * ofse)) (reg rdi)
      | _ -> assert false) 
  | TEunop (Ustar, e1) ->
    expr env e1 ++ movq (ind rdi) (reg rdi) 
  | TEprint el ->
    (match el with
       | [] -> nop
       | [x] -> (match x.expr_typ with 
       		  | Tint -> expr env x ++ call "print_int"
       		  | Tbool -> expr env x ++ call "print_bool"
       		  | Tstring -> expr env x ++ call "print_string"
       		  | Tptr _ -> expr env x ++ call "print_ptr"
       		  | Tmany _ -> assert false
       		  | _ -> assert false)
       | x :: y :: q when x.expr_typ <> Tstring && y.expr_typ <> Tstring -> expr env {expr_desc = TEprint [x]; expr_typ = tvoid} ++ 
       		movq (ilab "S_space") (reg rdi) ++ call "print_string" ++ expr env ({expr_desc = TEprint (y :: q); expr_typ = tvoid})
       | x :: y :: q -> expr env {expr_desc = TEprint [x]; expr_typ = tvoid} ++ expr env ({expr_desc = TEprint (y :: q); expr_typ = tvoid}))
  | TEident x ->
    let ofse = if x.v_id >= env.ofs_this then (x.v_id - env.ofs_this + 1) else (x.v_id - env.ofs_this - 1) in eprintf "		id %s \noffset -> %d\nid -> %d\n" x.v_name ofse x.v_id; movq (ind ~ofs:(-8 * ofse) rbp) (reg rdi)
  | TEassign ([{expr_desc=TEident x}], [e1]) ->
    expr env e1 ++ let ofse = if x.v_id >= env.ofs_this then (x.v_id - env.ofs_this + 1) else (x.v_id - env.ofs_this - 1) in movq (reg rdi) (ind ~ofs:(-8 * ofse) rbp)
  | TEassign ([lv], [e1]) ->
    (match lv.expr_desc with 
      | TEunop(Ustar, e) -> expr env e ++ pushq (reg rdi) ++ expr env e1 ++ popq rsi ++ movq (reg rdi) (ind rsi)
      | _ -> assert false)
  | TEassign (_, _) ->
     assert false
  | TEblock el ->
     (match el with
       | [] -> nop
       | x :: q -> expr env x ++ expr env ({expr_desc = TEblock q; expr_typ = tvoid}))
  | TEif (e1, e2, e3) ->
     let l1 = new_label () in let l2 = new_label () in
     expr env e1 ++ testq (reg rdi) (reg rdi) ++ jnz l1 ++ expr env e2 ++ jmp l2 ++ label l1 ++ expr env e3 ++ label l2
  | TEfor (e1, e2) ->
     let l1 = new_label () in let l2 = new_label () in
     label l1 ++ expr env e1 ++ testq (reg rdi) (reg rdi) ++ jz l2 ++ expr env e2 ++ jmp l1 ++ label l2
  | TEnew ty ->
     (* TODO code pour new S *) assert false
  | TEcall (f, el) ->
     let rec pushs el = match el with
       | [] -> nop
       | x :: q -> expr env x ++ pushq (reg rdi) ++ pushs q in pushs el ++ call ("F_" ^ f.fn_name)
  | TEdot (e1, {f_ofs=ofs}) ->
     (* TODO code pour e.f *) assert false
  | TEvars _ ->
     nop
  | TEreturn [] ->
    jmp ("E_" ^ env.exit_label)
  | TEreturn [e1] ->
    expr env e1 ++ jmp ("E_" ^ env.exit_label)
  | TEreturn _ ->
     assert false
  | TEincdec (e1, op) ->
    (match e1.expr_desc with
      | TEident v -> expr env e1 ++ addq (imm 1) (reg rdi) ++ let ofse = v.v_id - env.ofs_this + 1 in movq (reg rdi) (ind ~ofs:(-8 * ofse) rbp)
      | _ -> assert false)

let ofs_id_vars = ref (-1)
let ofs_id_params = ref (-1)
 
let calcul_malloc f e =
  let a = List.length f.fn_params in 
  let rec nb_vars ex = match ex.expr_desc with
    | TEvars [v] -> 1
    | TEblock (x :: q) -> nb_vars x + nb_vars {expr_desc = TEblock q; expr_typ = tvoid}
    | _ -> 0 in let b = nb_vars e in a+b  

let calcul_ofs f e = 
  ofs_id_vars := -1;
  ofs_id_params := -1;
  let rec check_params li = match li with
    | [] -> ()
    | x :: q when x.v_id > !ofs_id_vars-1 || !ofs_id_vars < 0 -> ofs_id_vars := x.v_id+1; check_params li
    | x :: q when x.v_id < !ofs_id_params || !ofs_id_params < 0 -> ofs_id_params := x.v_id; check_params q
    | x :: q -> check_params q in
  
  let rec check_vars ex = match ex.expr_desc with
    | TEvars [x] when x.v_id < !ofs_id_vars || !ofs_id_vars < 0 -> ofs_id_vars := x.v_id
    | TEblock (x :: q) -> check_vars x; check_vars {expr_desc = TEblock q; expr_typ = tvoid}
    | _ -> () in check_vars e; check_params f.fn_params

let function_ f e =
  if !debug then eprintf "function %s:@." f.fn_name;
  (* TODO code pour fonction *) 
  		
  let n_mal = calcul_malloc f e in calcul_ofs f e;
  let s = f.fn_name in let env = { exit_label = s; ofs_this = !ofs_id_vars; nb_locals = ref 0; next_local = 0; size_malloc = 8*(n_mal+2) } in
  let rec pops li = match li with
    | [] -> nop
    | x :: q -> popq rcx ++ pops q in
    
  label ("F_" ^ s) ++ pushq (reg rbp) ++ movq (reg rsp) (reg rbp) ++  
  subq (imm env.size_malloc) (reg rsp) ++ expr env e ++ label ("E_" ^ s) ++ 
  addq (imm env.size_malloc) (reg rsp) ++ xorq (reg rax) (reg rax) ++ movq (reg rbp) (reg rsp) ++ popq rbp ++ popq rax ++ pops f.fn_params ++ pushq (reg rax) ++ ret ++ inline "\n"

let decl code = function
  | TDfunction (f, e) -> code ++ function_ f e
  | TDstruct _ -> code

let file ?debug:(b=false) dl =
  debug := b;
  (* TODO calcul offset champs *)
  (* TODO code fonctions *) let funs = List.fold_left decl nop dl in
  { text =
      globl "main" ++ label "main" ++
      call "F_main" ++
      xorq (reg rax) (reg rax) ++ 
      ret ++
      funs ++
      inline "
print_int:
        movq    %rdi, %rsi
        movq    $S_int, %rdi
        xorq    %rax, %rax
        call    printf
        ret
        
print_string:
	movq    %rdi, %rsi
        movq    $S_string, %rdi
        xorq    %rax, %rax
        call    printf
        ret
        
print_bool:
	test    %rdi, %rdi
	jnz     L_true
        movq    $S_false, %rdi
        call    print_string
        xorq    %rax, %rax
	ret
L_true:
	movq    $S_true, %rdi
        call    print_string
        xorq    %rax, %rax
	ret

print_ptr:
        movq    %rdi, %rsi
        movq    $S_ptr, %rdi
        xorq    %rax, %rax
        call    printf
        ret

        
"; (* TODO print pour d'autres valeurs *)
   (* TODO appel malloc de stdlib *)
    data =
      label "S_int" ++ string "%ld" ++
      label "S_string" ++ string "%s" ++
      label "S_ptr" ++ string "%p" ++
      label "S_true" ++ string "true" ++
      label "S_false" ++ string "false" ++
      label "S_new_line" ++ string "\n" ++
      label "S_space" ++ string " " ++
      (Hashtbl.fold (fun l s d -> label l ++ string s ++ d) strings nop)
    ;
  }
