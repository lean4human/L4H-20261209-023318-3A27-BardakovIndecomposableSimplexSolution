# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bardakov et al., Question 4.15(1) on indecomposable simple solutions of the n-simplex equation

## Original statement

    Does there exist a set $X$, a positive integer $n$, and an indecomposable simple set-theoretic solution $R:X^n\to X^n$ of the $n$-simplex equation distinct from each of the five maps of the corresponding arity in Example 4.12? The excluded maps are the unary identity, the three binary maps $(x,y)\mapsto(y,x),(x,x),(y,y)$, and the ternary map $(x,y,z)\mapsto(y,y,y)$.

## Source or original work

    V. Bardakov, B. Chuzinov, I. Emel’yanenkov, M. Ivanov, T. Kozlovskaya, V. Leshkov, Set-Theoretical Solutions of Simplex Equations, arXiv:2206.08906v1 (2022). Section 4.2, Question 4.15(1), p. 20. Proposition 10.12, p. 48, supplies the witness by specialization.

## Definitions and assumptions

    Index the coordinates of $X^{n(n+1)/2}$ by the edges of the complete graph on the ordered vertices $1,\ldots,n+1$. For each vertex $v$, let $R_v$ apply $R$ to the incident edges ordered by their other endpoint, and act as the identity on the other coordinates. The equation is $R_1\cdots R_{n+1}=R_{n+1}\cdots R_1$. A simple map has the form $R(x_1,\ldots,x_n)=(x_{s(1)},\ldots,x_{s(n)})$ for a function $s:\{1,\ldots,n\}\to\{1,\ldots,n\}$ that may repeat coordinates. Indecomposability excludes a direct product $R=A\times B$ at any cut $n=a+b$ with $a,b>0$, where $A:X^a\to X^a$ and $B:X^b\to X^b$ are solutions of their respective simplex equations and act separately on the initial and final blocks.
