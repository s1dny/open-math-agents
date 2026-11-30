# Even-order local neighborliness of the symmetric moment curve

**Result for review.** For every even k≥2 the local-neighborliness threshold of the symmetric moment curve in dimension 2k satisfies φk=2αk, where αk is the first positive root of

    cos α + 1 + Σ_{j=1}^{k−1} (−1)^j (2j−1)!!/(2j)!! · tan^(2j) α = 0.

Among the two-endpoint multiplicity patterns, the unique minimizing split, up to exchange of endpoints, is k,k. This is the conjecture in the introduction of Barvinok, Lee and Novik. Their Proposition 7.6 identifies the balanced contact with this scalar root. Their paper appeared in Mathematika in 2013. [Original paper](https://sites.math.washington.edu/~novik/publications/neighb-cs-moment.pdf)

Paata Ivanisvili's unrefereed October 27, 2026 draft establishes the two-integral criterion (Theorem 3) and verifies the unique balanced minimizer for **both parities** through k=440 (Theorem 8, §8). Its proof for all sufficiently large k (Theorem 9) already excludes the outer splits asymptotically (Lemma 28) and proves strict concavity near the balanced split using a moving frame (Propositions 35–37). It gives no numerical starting order for Theorem 9. [Draft](https://paatai.github.io/ai-proofs/barvinok-lee-novik/barvinok-lee-novik.pdf) · [Author's status listing](https://paatai.github.io/ai-proofs/#18)

The contribution here is an explicit starting order for the even case. The outer estimates and central curvature bounds below apply to every even k≥442. We also give an independent interval implementation of the even finite checks in §8, using its separating-length sign method. This replay covers the previously verified range. The odd intermediate orders and the monotonicity question lie outside this result.

## Reduction to positive integrals

For p+q=k take a=2p−1 and b=2q−1. For ℓ<π put Aℓ(u)=sin(u)^a sin(ℓ−u)^b on (0,ℓ). Write s=arg ∫₀ᴸ A_L(u)exp(iu)du. At arc length L the two quantities to compare are

    Iin = ∫₀ˢ A_L(u) sin(s−u)du = (1/2)∫₀ᴸ A_L(u)|sin(u−s)|du,
    Iout = ∫₀^(π−L) A_(π−L)(v) sin(v+s)dv.

In fact the endpoint polynomial with constant term one and roots of multiplicities 2p,2q has derivative proportional to sin(t)^a sin(t−L)^b sin(t−s). The endpoint roots force the first two factors; Rolle's theorem gives the last root, the odd harmonic degree exhausts the factors, and equal endpoint values identify the last root with the angular mean s. For the primitive F with F(0)=0 and the sign selected by the displayed product, F(s)=Iin and F(π)=Iout. The derivative changes sign only at s on the first arc and is positive on (L,π). On the second semicircle F(t+π)=F(π)−F(t). Thus Iin<Iout gives strict positivity of the endpoint polynomial off its endpoint roots, and equality gives the extra antipodal contact. Write Δ(L)=Iout−Iin. For a fixed split let L(p,q) be its first extra contact in (0,π), with L(p,q)=π if the split stays safe for every L<π. BLN Theorem 5.1(3) gives the one-time sign transition conditional on contact. If Δ(y)=0 for y<π, then Δ(L)>0 for every L<y in this domain and Δ(L)<0 for y<L<π. Without an earlier contact, continuity and initial positivity give Δ>0 throughout (0,π). The convention makes no assertion about the polynomial at π.

BLN Theorem 5.1(1–2) defines the maximal safe arc length ψk and gives an extremal two-endpoint split with extra contact there. All splits are safe at shorter lengths, so min L(p,q)=ψk. BLN Lemma 5.7 identifies ψk=φk. These are the BLN ingredients in Ivanisvili’s Theorem 3.

## Effective comparison

1. [Outer estimate](outer.md). For p≤.41k the integral ratio is strictly below one at the explicit upper bound on the balanced length. An elementary beta bound covers p≤.07k. The remainder uses the geometric mean at equal displacements on either side of the outer mode, which removes the cubic term. A one-dimensional interval calculation gives log(Iin/Iout)<−.02 on that moderate range.
2. [Central estimate](central.md). With N=2k−2, x=a/N and fixed balanced length L, center the inner and outer integrals at their respective modes and scale the displacement by √N. The modal log-height difference has x-curvature ≤−4N(L−π/2)cos(L−π/2)<−7.99. The residual curvature is <6.724 uniformly. Thus the log ratio is strictly concave in x on [.4,.6] and symmetry gives its unique maximum at x=1/2, where it vanishes.
3. [Finite verification](small.py). For each even 2≤k≤440, the script chooses a rational decimal L slightly above the floating estimate for the balanced root. Arb certifies the negative balanced sign by the exact recurrence for Jk. For each competitor it encloses the angular mean and integrates the original entire trigonometric integrands using acb.integral, checking Iout>Iin. The floating point seed contributes no assumption to any sign. The raw output for each k is the order and the number of checked nonbalanced splits. The first order has no competitor.

## Independent team checks

An isolated rerun reproduced all 220 output rows and all 24,090 strict competitor comparisons. A separate check bracketed each balanced contact with opposite signs, including the known value 2π/3 at k=2. Reflection exchanges p and q, so one representative of each nonbalanced pair suffices.

For k≥442 a second team audit independently enclosed all six central moment bounds using direct series coefficients and Gaussian power moments. The tail bound was below 1.952×10⁻¹¹ and the residual curvature cost below 6.723128. A different subdivision of the moderate range gave a uniform upper bound below −.02450 for the log ratio. In the extreme range the endpoint bounds for h were below −.59544 and −.54446 before adding .35.

## Reproduction and scope

The checks were run with CPython 3.13.13, python-flint 0.9.0, SciPy 1.18.1 and NumPy 2.5.5. All three scripts use Arb interval arithmetic through python-flint. SciPy supplies the floating-point seed for the finite replay. Run the following from this directory with Python assertions enabled (ordinary interpreter settings).

    python3.13 -m venv .venv
    . .venv/bin/activate
    python -m pip install python-flint==0.9.0 scipy==1.18.1 numpy==2.5.5

    python central.py
    python outer.py
    python small.py 2 440

The first two scripts certify the interval bounds used in the written estimates. The last prints one row per even k, with k and the number of distinct nonbalanced competitors checked. A complete run prints 220 rows and checks 24,090 competitors. The argument combines a written proof and Arb computations. The checks described above are internal. Lean verification and external peer review are outstanding.
