# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barry’s Conjecture Eight on Rueppel Hankel determinants and binary runs

## Original statement

    Let $r(x)=\sum_{k\ge 0}x^{2^k-1}$ be the Rueppel series and let $a_j=[x^j](1+xr(x))^{-1}$. For every integer $n\ge 0$, set $h_n=\det(a_{i+j})_{0\le i,j\le n}$. Let $b(n)$ be the parity of the number of maximal runs of ones in the binary expansion of $n$, with $b(0)=0$. Barry conjectures that for every $n\ge 0$,
    $$
    \left|\frac{(-1)^{\binom{n}{2}}-h_n}{2}\right|=b(n).
    $$

## Source or original work

    Paul Barry, Conjectures and results on some generalized Rueppel sequences, arXiv version two, 2021. Section Three, Conjecture Eight, page six.

## Definitions and assumptions

    The reciprocal is taken in $\mathbb{Z}[[x]]$. The Hankel matrix has size $n+1$ and its determinant is taken over $\mathbb{Z}$. The fraction is interpreted in $\mathbb{Q}$. The sequence $b(n)$ is OEIS $\mathrm{A268411}$, indexed from zero.
