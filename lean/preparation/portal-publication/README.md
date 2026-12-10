# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wu–Zhou’s Frobenius-equivariant rank-preserving Cholesky bijection

## Original statement

    For each $e,n$, construct an $n\times n$ matrix of finite arithmetic expressions in the entries of an input matrix. Over every field $F$ of order $2^e$, evaluating the same expressions gives a bijection $\Phi\colon B_n(F)\to C_n(F)$ such that for every $X\in B_n(F)$,
    
    $$\operatorname{rank}\Phi(X)=\operatorname{rank}X,\qquad \Phi(X^{[2]})=\Phi(X)^{[2]}.$$
    
    The expressions may use input entries, $0$, $1$, addition, multiplication, inversion with $0^{-1}=0$, and branching on whether an expression is zero. Fixed coordinate indices are allowed. These operations take the place of the RREF–lexicographic choice of field vectors.

## Source or original work

    Hongfeng Wu and Kai Zhou, Singular Cholesky Fibers over Finite Fields, arXiv:2609.00533v1 (1 September 2026), §8(iv), p. 43.

## Definitions and assumptions

    Let $e,n$ be integers with $e\ge 1$ and $n\ge 0$. For any field $F$ of order $2^e$, let $T_n(F)$ be the set of upper triangular $n\times n$ matrices, and put
    
    $$B_n(F)=\{X\in T_n(F)\mid X^2=0\},\qquad C_n(F)=\{U\in T_n(F)\mid U^{\mathsf T}U=0\}.$$
    
    Here $X^2$ is the matrix product $XX$, $U^{\mathsf T}$ is the ordinary transpose, and $A^{[2]}$ denotes entrywise squaring. The size $n=0$ includes the empty matrix.
