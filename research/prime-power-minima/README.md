# Which prime eventually wins for a polynomial?

**Research note by Aiden Sidny (@s1dny), prepared with Codex.**

For Robert Israel’s sequence A372457, 7 is the only winning prime at all sufficiently large exponents, and the least input grows as $7^{n+o(n)}$. The argument applies to every nonconstant integer polynomial without a nonnegative integer root. The threshold is ineffective, so the conjecture for every exponent $n>1$ remains open.

## Statement

Let $f$ be a nonconstant polynomial in $\mathbb Z[X]$ with no nonnegative integer root. Let $a_n$ be the least nonnegative integer $x$ such that $p^n$ divides $f(x)$ for some prime $p$. For a prime $p$ at which $f$ has a root in $\mathbb Z_p$, let $m_p$ be the largest multiplicity of a root there. The numbers $p^{1/m_p}$ have a unique minimum, attained at a prime $q$. Then

$$\lim_{n\to\infty}a_n^{1/n}=q^{1/m_q}.$$

For all sufficiently large $n$, the only prime $p$ with $p^n\mid f(a_n)$ is $q$. For separable $f$, this is the smallest prime at which $f$ has a $p$-adic integer root.

## Proof

Factor $f=c\prod_i g_i^{e_i}$ over the integers, where the $g_i$ are distinct primitive irreducible polynomials. By Schur's theorem infinitely many primes divide nonzero values of $g_1$. Apart from the finitely many divisors of its leading coefficient or discriminant, these give simple roots of $g_1$ modulo $p$. Hensel lifting then gives roots in $\mathbb Z_p$. Every $m_p$ is at most $\deg f$, so only finitely many $p$ have $p^{1/m_p}\le A$ for any fixed $A$. Different primes give different values by unique factorization. This proves existence and uniqueness of $q$.

Fix a prime $p$ having a root and let $b_n(p)$ be the least nonnegative $x$ with $p^n\mid f(x)$. If $\alpha\in\mathbb Z_p$ is a root of multiplicity $m_p$, monic division gives $f(X)=(X-\alpha)^{m_p}h(X)$ with $h\in\mathbb Z_p[X]$. The least residue of $\alpha$ modulo $p^{\lceil n/m_p\rceil}$ gives

$$b_n(p)<p^{\lceil n/m_p\rceil}.$$

For a factor $g_i$ of degree $d_i\ge2$, Theorem 2.1(i) of Bugeaud, Evertse and Győry applied to $S=\{p\}$ gives, for every $\delta>0$,

$$p^{v_p(g_i(x))}\ll_{p,g_i,\delta}(1+x)^{1+\delta}.$$

Their exponent on $|g_i(x)|$ is $1/d_i+\epsilon$. Take $\epsilon=\delta/d_i$ and use polynomial growth. Linear factors satisfy the same inequality directly. This is the ineffective input. [Bugeaud, Evertse and Győry, Acta Arithmetica 184 (2018), Theorem 2.1(i)](https://irma.math.unistra.fr/~bugeaud/travaux/BuEvGy-AAdef.pdf)

A factor $g_i$ with no root in $\mathbb Z_p$ has bounded valuation on $\mathbb Z_p$ by compactness and continuity. The nonzero resultant of each pair $g_i,g_j$ has an integer polynomial Bézout identity that bounds $\min(v_p(g_i(x)),v_p(g_j(x)))$ uniformly in $x$. Thus all but at most one factor have uniformly bounded valuation. Any exceptional factor has a $p$-adic root and exponent $e_i\le m_p$. Consequently

$$p^{v_p(f(x))}\ll_{p,f,\delta}(1+x)^{m_p(1+\delta)}.$$

At $x=b_n(p)$, this gives $\liminf (1+b_n(p))^{1/n}\ge p^{1/(m_p(1+\delta))}$. Let $\delta$ decrease to zero and use the residue upper bound. Since $f$ has no nonnegative integer root, $b_n(p)$ tends to infinity. Therefore $b_n(p)^{1/n}\to p^{1/m_p}$.

For the global comparison, $a_n\le b_n(q)<q^{\lceil n/m_q\rceil}$. If $p^n\mid f(a_n)$, then $p^n\le |f(a_n)|\le C(1+a_n)^{\deg f}$. Taking $n$-th roots bounds $p$ independently of $n$. Each prime in this finite set at which $f$ has no root has uniformly bounded valuation. For every remaining $p\ne q$, the strict inequality $p^{1/m_p}>q^{1/m_q}$ and the fixed-prime limits give $b_n(p)>b_n(q)$ for all sufficiently large $n$. The maximum of the finitely many thresholds gives $a_n=b_n(q)$ and the stated uniqueness.

## Application to Israel's A372457 conjecture

The polynomial $f(X)=X^2+X+1$ has no real root and is separable. There is no root modulo 2 or 5. The only root modulo 3 is 1, and $f(1+3u)=3(1+3u+3u^2)$ has valuation exactly one. Meanwhile $f(2)=7$ and $f'(2)=5$ give a simple root modulo 7. Hence $q=7$. For every sufficiently large $n$, the only prime whose $n$-th power divides $a_n^2+a_n+1$ is 7. We also obtain $a_n=7^{n+o(n)}$.

Israel conjectured this divisibility for every $n>1$. The proof gives an ineffective threshold, leaving possible exceptions beyond the published computations. [OEIS A372457](https://oeis.org/A372457)

## Closely related literature and formal check

Moreschi's work already uses the largest multiplicity of a $p$-adic root to study the distribution of large normalized $S$-parts. This local parameter and the $S$-part estimates are prior work. The claim investigated here is the eventual *global minimum* over all primes and its consequence for Israel's conjecture. [Moreschi, *S-parts of values of univariate polynomials*](https://arxiv.org/abs/1907.08239)

The accompanying Lean file kernel-checks the elementary implication for A372457. Its exact external hypothesis is the existence of $C$ such that $p^{5n}\le C(k+1)^6$ whenever $13\le p\le49$ is prime and $p^n\mid k^2+k+1$. Bugeaud–Evertse–Győry 2.1(i), with $\epsilon=1/10$ and $|k^2+k+1|\le(k+1)^2$, gives this bound by taking fifth powers and a maximum across the finitely many primes. The estimate remains an explicit hypothesis in the Lean theorem. Its proof in the paper cited above makes the written argument unconditional. The compiler reported only the standard axioms `propext`, `Classical.choice` and `Quot.sound` for this implication. [Lean source](PrimeMinima.lean)

A prior Left to Solve submission identified the five competing primes and checked exponents through 128. The two elementary Hensel lemmas in the Lean file are reproduced from that submission by @ordinarybob. [Prior submission](https://github.com/lefttosolve2/open-math-agents/pull/138542)

## Reproducing the formal check

From this repository root, with the project's pinned formal-conjectures checkout already built at `.oma/formal-conjectures`, run

```sh
artifact="$PWD/research/prime-power-minima/PrimeMinima.lean"
(cd .oma/formal-conjectures && lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$artifact")
```

The check used Lean and Mathlib v4.33.1, formal-conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
