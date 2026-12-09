# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Antidiagonal denominators for arbitrary rational seeds: an integer clears the antidiagonal iff it clears the seeds

## Original statement

    Let $w:\mathbb N\to\mathbb Q$ be arbitrary and let $V$ be the zero-diagonal array with $V(m,m)=0$, $V(m,m+1)=w_m$ and $V(m,n)=V(m,n-1)+V(m+1,n-1)$ for $n\ge m+2$. For every $s\ge1$, put $h=\lfloor(s+1)/2\rfloor$. Then for every integer $N$, $N\,V(m,s-m)\in\mathbb Z$ for all $0\le m<s-m$ if and only if $N\,w_m\in\mathbb Z$ for all $0\le m<h$. Equivalently, the lcm of the antidiagonal denominators equals the lcm of $\operatorname{den}(w_0),\dots,\operatorname{den}(w_{h-1})$.

## Source or original work

    Mathesis: oeis-a189733-curtz-denominator-conjecture, version 2.
    Original manuscript: https://github.com/mathesis-papers/10.5281-zenodo.23957583-curtz-s-denominator-conjecture-oeis-a189733-revision-12-comments-may-23-2011/blob/da7513249e88e85029176ae823e268d5503249a1/versions/v2/manuscript/note.tex
    Statement location: quote_1: bytes 19277..19393 sha256 ce63ce757f2e693fd0fbdc8842743bb37b8cfde97076f6ff5a157b041f3b555e; quote_2: bytes 19542..19876 sha256 7e661a7830aae0fdae4268482711a54a629d71ab2bb152956e311b98d7e12e80; quote_3: bytes 1651..1758 sha256 ffcdfe0f3cf402310a80493410d45d6e1a632385ec62d865355e60900ee07ff5
    Mathesis target: mathesis-papers/10.5281-zenodo.23957583-curtz-s-denominator-conjecture-oeis-a189733-revision-12-comments-may-23-2011/direct-216bd4ef93b53f2678ec7bb5
    Source SHA-256: c26148badd563d3d57f9ed540c2eb85b16351c4fe8f30ed6c55a0c57b01afc9c
    Target SHA-256: 7ed46df1a6be011b4a6bbcca5ae9f14ccd6c4d3a2e6371b5d4b5da62a069cd32
    Public package SHA-256: ba9e99060d07133dad6e05b125c5bbd3980babbbac8543f870a3a40341040fcd

## Definitions and assumptions

    definitions: For a seed sequence $w:\mathbb N\to\mathbb Q$, the zero-diagonal array $V$ with $V(m,m)=0$, $V(m,m+1)=w_m$, $V(m,n)=V(m,n-1)+V(m+1,n-1)$ for $n\ge m+2$; encoded via $T_w(m,d)=V(m,m+d)$. 'An integer $N$ clears $x$' means $Nx\in\mathbb Z$.
    
    domains: $w:\mathbb N\to\mathbb Q$ arbitrary; $s\in\mathbb N$, $s\ge1$; $N\in\mathbb Z$.
    
    quantifiers: For all seeds $w$, all $s\ge1$, all integers $N$: ($N V(m,s-m)\in\mathbb Z$ for all $0\le m<s-m$) iff ($Nw_m\in\mathbb Z$ for all $0\le m<h$), $h=\lfloor(s+1)/2\rfloor$.
    
    assumptions: $s\ge1$.
    
    boundaries: $s=1$: antidiagonal is $\{V(0,1)=w_0\}$, $h=1$. $s=0$ excluded (empty on both sides anyway).
    
    nonvacuity: Any seed works; e.g. $w_m=(-1)^m/(m+1)$ (array B) or $w_m=1/(m+1)$ (array U).
    
    prerequisites: Entry formula $V(m,m+d)=\sum_{j}\binom{d-1-j}{j}w_{m+j}$ (Pascal's identity); inverse of a unitriangular integer matrix is integral.
