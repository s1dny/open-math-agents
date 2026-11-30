# When a radial Bergman weight gives a strict angular gap

Aiden Sidny with Codex. Research note, 30 November 2026.

For normalized disk area $dA$, put $d\mu=\omega(|z|)\,dA(z)$ and $W(r)=\int_r^1\omega(s)\,ds$. Assume $\omega\ge0$ is Lebesgue integrable on $[0,1)$, $W(r)>0$ throughout that interval, and $W(r)\le D W((1+r)/2)$ there for some finite $D$. For holomorphic $h$ with $h(0)=0$ and $0<E=\int|h|^2\,d\mu<\infty$, set

$$
R(h)=\frac{\sqrt2}{E}\int |h|\,|\operatorname{Re}h|\,d\mu,
\qquad S(\omega)=\sup_h R(h).
$$

**Theorem.** $S(\omega)<1$ if and only if there exist $C,K>1$ such that $W(r)\ge C W(1-(1-r)/K)$ for every $0\le r<1$. If this reverse doubling condition fails, $S(\omega)=1$ and no admissible function attains it. In particular, ordinary area has a strict gap, answering the unweighted question of user67184 in the negative. [MathOverflow question 506221](https://mathoverflow.net/questions/506221/an-inequality-for-holomorphic-functions-defined-in-the-unit-disk)

## Proof

Write $a=|h|$, $b=\sqrt2|\operatorname{Re}h|$ and $L=\int|\operatorname{Re}(h^2)|\,d\mu$. The analytic function $h^2$ has circular mean zero at every radius below one. Since $b^2-a^2=\operatorname{Re}(h^2)$, radial integration gives $\int b^2\,d\mu=E$. All terms are integrable by the energy hypothesis. Cauchy–Schwarz gives $R\le1$, and $h(z)=z$ shows that the admissible class is nonempty. Factoring $|a^2-b^2|$ gives

$$
2E(1-R)=\int(a-b)^2\,d\mu\le L
\le\|a-b\|_2\|a+b\|_2=2E\sqrt{1-R^2}.
$$

With both doubling conditions, Peláez and Rättyä's real-part estimate applied to $f=h^2$ yields $E\le C_\omega L$, since $f(0)=0$. Thus $S(\omega)\le\sqrt{1-1/(4C_\omega^2)}<1$, taking $C_\omega\ge1$. For ordinary area $W(r)=1-r$, so both conditions hold. [Peláez and Rättyä, equation (1.10)](https://arxiv.org/html/1907.10563v1)

For the converse let $w_x=\int_0^1r^x\omega(r)\,dr$. Theorem 3(iv)–(v) of Peláez and Rättyä identifies reverse doubling, under the standing upper doubling hypothesis, with the existence of $K,C>1$ such that $w_x\ge Cw_{Kx}$ for all $x\ge1$. Suppose reverse doubling fails. Given $0<\delta<1$, use $K=8$ and $C=(1-\delta)^{-1}$ to find $w_{8x}>(1-\delta)w_x$ at some $x\ge1$. Set $n=\lceil x/2\rceil$. Then $x\le2n+1\le4n+1\le8x$, using $4n+1<2x+5\le8x$. Every moment is positive. By monotonicity, the probability measure $d\nu_n=r^{2n+1}\omega(r)\,dr/w_{2n+1}$ satisfies $\int(1-r^{2n})\,d\nu_n<\delta$. [Peláez and Rättyä, Theorem 3 and the definition of the moment class](https://arxiv.org/html/1902.09837v3)

Fix $0<t<1$ and take $h(z)=z^n(1-tz^{2n})^{-1/2}$. The principal branch is analytic because the argument of the square root has positive real part. The function vanishes at zero, is bounded by $(1-t)^{-1/2}$ and has positive energy. At radius $r$, put $u=r^{2n}$, $q=tu$, and let $K(q)$ be the circular mean of $|1-qe^{i\theta}|^{-1}$. The mean of $|h|^2$ is $uK(q)$ by invariance under the integer winding $2n$. The real part of $h^2$ has mean zero and is bounded below by $-u$. Indeed, for $c=\cos(2n\theta)$ its value is $u(c-q)/(1-2qc+q^2)$, an increasing function of $c$ whose minimum is $-u/(1+q)$. Hence the mean of its absolute value, twice the mean of its negative part, is at most $2u$. Polar integration gives

$$
\frac{L}{E}\le \frac{2}{\int K(t r^{2n})\,d\nu_n}.
$$

For fixed $t$, the function $v\mapsto K(tv)$ on $[0,1]$ is Lipschitz with constant $t/(1-t)^2$, by the reverse triangle inequality applied to the two denominators. The last denominator therefore differs from $K(t)$ by at most $t\delta/(1-t)^2$. Moreover $|1-te^{i\theta}|\le 1-t+\theta$ for $0\le\theta\le1$, giving

$$
K(t)\ge (2\pi)^{-1}\log\!\left(\frac{2-t}{1-t}\right)\longrightarrow\infty.
$$

Choose $t$ first so that $K(t)$ is arbitrarily large, then $\delta$ so that the Lipschitz error is below one. This makes $1-R\le L/(2E)$ arbitrarily small.

Finally, if $R=1$, the upper deficit estimate forces $L=0$. Positive radial mass away from zero and polar integration give some $0<r<1$ where the circular integral of $|\operatorname{Re}(h^2)|$ is zero. The integrand is continuous, so it vanishes everywhere on the circle. Harmonic uniqueness gives the same conclusion in its interior. There $h^2$ is a purely imaginary analytic function and hence constant, with value zero at the origin. The identity theorem now contradicts $E>0$.

## Relation to earlier results and verification

The two cited weight theorems supply the positive estimate and the moment characterization. Section 2 of the harmonic-conjugates paper also discusses growth examples for general analytic functions. Failure of a lower real-part estimate over that class alone leaves open failure on its subclass of analytic squares vanishing at zero. The bounded square witnesses above establish failure within that subclass. Earlier angular-distribution theorems of Marshall–Smith and Ramos Fernández–Pérez-González estimate mass in inverse images of sectors for univalent functions. [Marshall and Smith](https://doi.org/10.4171/RMI/251) · [Ramos Fernández and Pérez-González](https://www.emis.de/journals/DM/v12-1/art5.pdf)

The full classification and nonattainment are proved in writing above. The companion file checks the square identity, two integrated deficit inequalities (the upper one in a weaker quadratic form), integer moment selection, the analytic witness and its square, the real-part lower bound, and the circular mean identity. The weighted disk integration, cited theorems, limiting argument and final supremum conclusions are outside the Lean file. Run `lake env lean -DautoImplicit=false /absolute/path/to/BergmanAngularGap.lean` in the project's pinned formal-conjectures checkout (Lean 4.33.1, commit 9097e2f90e66). The eight axiom queries use only propext, Classical.choice and Quot.sound.
