# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Asgarli–Ghioca Conjecture 2.6 on Colliding Orbits in Positive Characteristic

## Original statement

    Let $L$ be a field of prime characteristic $p>0$ with a fixed algebraic closure $\overline L$. Let $d\ge2$ and take $c_0,\ldots,c_{d-2},\alpha_1,\alpha_2,\beta\in L[z]$. For every $\lambda\in\overline L$ set
    
    $$f_\lambda(x)=x^d+\sum_{i=0}^{d-2}c_i(\lambda)x^i.$$
    
    Write $f^{\circ n}$ for the $n$th compositional iterate, with $f^{\circ0}=\mathrm{id}$. The common-target parameter set is
    
    $$C(\alpha_1,\alpha_2;\beta)=\{\lambda\in\overline L:\exists m,n\ge 1,\ f_\lambda^{\circ m}(\alpha_1(\lambda))=f_\lambda^{\circ n}(\alpha_2(\lambda))=\beta(\lambda)\}.$$
    
    Conjecture 2.6 asserts that if $C(\alpha_1,\alpha_2;\beta)$ is infinite, at least one of the following four conclusions holds.
    
    **(1)** There is a polynomial family $g_\lambda(x)$ with coefficients polynomial in $\lambda$ over $L$, and there are fixed integers $k>0$ and $m,n\ge0$, such that for every $\lambda\in\overline L$
    
    $$f_\lambda^{\circ k}\circ g_\lambda=g_\lambda\circ f_\lambda^{\circ k}.$$
    
    and
    
    $$f_\lambda^{\circ m}(\alpha_1(\lambda))=g_\lambda(f_\lambda^{\circ n}(\alpha_2(\lambda)))\quad\text{or}\quad f_\lambda^{\circ m}(\alpha_2(\lambda))=g_\lambda(f_\lambda^{\circ n}(\alpha_1(\lambda))).$$
    
    The family $g_\lambda$ may be unnormalized. One can choose the orientation globally because each equality is polynomial in $\lambda$ and $\overline L$ is infinite.
    
    **(2)** There are a positive integer $k$ and a fixed index $j\in\{1,2\}$ such that
    
    $$f_\lambda^{\circ k}(\alpha_j(\lambda))=\beta(\lambda)\qquad(\lambda\in\overline L).$$
    
    **(3)** For each $\lambda\in\overline L$, the polynomial $\widetilde f_\lambda$ satisfies
    
    $$\widetilde f_\lambda(x)=f_\lambda(x)-c_0(\lambda),\qquad \widetilde f_\lambda(x+y)=\widetilde f_\lambda(x)+\widetilde f_\lambda(y)\quad(x,y\in\overline L).$$
    
    Both points
    
    $$\delta_1(\lambda)=\alpha_2(\lambda)-\alpha_1(\lambda),\qquad \delta_2(\lambda)=\beta(\lambda)-\alpha_1(\lambda).$$
    
    are preperiodic under $\widetilde f_\lambda$. For each of the two points $u$, this means
    
    $$\exists\,0\le r<s,\qquad \widetilde f_\lambda^{\circ r}(u)=\widetilde f_\lambda^{\circ s}(u).$$
    
    The witnessing times may depend on $u$ and $\lambda$.
    
    **(4)** Every coefficient of each of the indicated polynomials lies in the algebraic closure $\overline{\mathbb F}_p$ of the prime field inside $\overline L$.
    
    $$c_i(z)\in\overline{\mathbb F}_p[z]\quad(0\le i\le d-2),\qquad \alpha_1(z),\alpha_2(z),\beta(z)\in\overline{\mathbb F}_p[z].$$

## Source or original work

    Shamil Asgarli, Dragos Ghioca, Collision of orbits for families of polynomials defined over fields of positive characteristic, arXiv:2508.06279v2, 1 April 2026. §2.3, Conjecture 2.6, eqs. (2.3.1)–(2.3.2), pp. 6–7. Iteration and prime-field closure notation in §1.1, p. 1. First posted 8 August 2025. Shamil Asgarli, Dragos Ghioca, Collision of orbits for families of polynomials defined over fields of positive characteristic, Math. Z. 313(2), article 29 (2026). DOI 10.1007/s00209-026-04043-2.

## Definitions and assumptions

    $L$ is arbitrary of prime characteristic $p>0$. The coefficients and marked sections are in $L[z]$ and the parameters are in $\overline L$. The family is monic of fixed degree $d\ge2$ and the $x^{d-1}$ coefficient vanishes. Each common-target hit has positive time. Condition (1) allows time zero for the marked points.
