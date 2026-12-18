.text
.globl sample
.type sample,@function
sample:
    movzbl (%rdi), %eax
    cmpq $0, %rax
    je .Lstore
    addq $9, %rax
.Lstore:
    movb %al, (%rsi)
    ret
.size sample,.-sample
.section .note.GNU-stack,"",@progbits
