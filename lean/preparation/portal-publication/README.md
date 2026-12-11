# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jediná and Jelínek’s admissible-overlap probabilities

## Original statement

    For a uniformly random permutation $A\in S_n$, determine the probability that $AO(A)=\{0,1,n\}$ and its limit as $n\to\infty$. More generally, for each fixed finite $X\subseteq\mathbb N$ containing $0$ and $1$, determine the limit of the probability that $AO(A)=X\cup\{n\}$.
    
    Write $\ell=\max X$ and set
    $$
    a_n=\#\{A\in S_n: AO(A)=X\cup\{n\}\},\qquad
    B_{n,j}=\sum_{m\in X\cup\{j\}}\binom{n-j}{j-m}^{2}(n-j-(j-m))!.
    $$
    Here $B_{n,j}$ is used for $\ell\le j\le n$, and a summand is zero when $j-m>n-j$. The probability at size $n$ is $a_n/n!$.
    
    Prove that the counts can be computed from the finite base count $a_\ell=\#\{A\in S_\ell: AO(A)=X\}$ by the recurrence
    $$
    a_n+\sum_{\ell<j<n}a_j B_{n,j}=a_\ell B_{n,\ell}\qquad(n\ge\ell).
    $$
    Prove also that the probabilities converge to the following value:
    $$
    \lim_{n\to\infty}\frac{a_n}{n!}
    =\frac{a_\ell}{(\ell!)^2}-\sum_{j>\ell}\frac{a_j}{(j!)^2}.
    $$
    Taking $X=\{0,1\}$ gives $a_1=1$ and answers the finite-size and limiting questions for the basic case.

## Source or original work

    Karolína Jediná and Vít Jelínek, Avoiding All Patterns Except One, arXiv preprint, December 2026. Section Five, Concluding Remarks, second paragraph.

## Definitions and assumptions

    Let $\mathbb N$ include zero and let $S_n$ be the permutations of size $n$. A size $0\le j\le n$ belongs to $AO(A)$ if the first $j$ entries and the $j$ smallest entries, each read in position order, have the same relative order. The random permutation is uniform on $S_n$. The finite set $X$ is held fixed as $n$ increases. Its maximum is $\ell\ge 1$; when $n<\ell$ the exact event has probability zero. The finite sum is empty at $n=\ell$. The infinite sum ranges over the natural numbers strictly greater than $\ell$.
