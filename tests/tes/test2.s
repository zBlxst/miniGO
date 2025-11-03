	.text
	.globl	main
main:
	call    F_main
	xorq    %rax, %rax
	ret
F_foo:
	pushq   %rbp
	movq    %rsp, %rbp
	subq    $32, %rsp
	movq    16(%rbp), %rdi
	movq    %rdi, -8(%rbp)
	movq    -8(%rbp), %rdi
	pushq   %rdi
	movq    $1, %rdi
	popq    %rsi
	addq    %rsi, %rdi
	jmp     E_foo
E_foo:
	addq    $32, %rsp
	xorq    %rax, %rax
	movq    %rbp, %rsp
	popq    %rbp
	popq    %rax
	popq    %rcx
	pushq   %rax
	ret

F_main:
	pushq   %rbp
	movq    %rsp, %rbp
	subq    $16, %rsp
	movq    $1, %rdi
	pushq   %rdi
	call    F_foo
E_main:
	addq    $16, %rsp
	xorq    %rax, %rax
	movq    %rbp, %rsp
	popq    %rbp
	popq    %rax
	pushq   %rax
	ret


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

        
	.data
S_int:
	.string "%ld"
S_string:
	.string "%s"
S_ptr:
	.string "%p"
S_true:
	.string "true"
S_false:
	.string "false"
S_new_line:
	.string "\n"
S_space:
	.string " "
