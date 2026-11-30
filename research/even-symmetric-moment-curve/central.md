# Uniform central curvature

This proof uses the integral criterion (Theorem 3) in Paata Ivanisvili's October 27 draft. Fix even k≥442, N=2k−2, t=1/√N≤.03368, and x=a/N. The interpolation in x keeps N fixed. We work on [.4,.5], which contains the exponents of the splits .41k<p≤k/2. Reflection covers the other side. Put L=π/2+d equal to the balanced first contact. The draft's elementary Theorem 4(i) gives d<.0053. Also Nd>2. Indeed for c=cos(Ltest/2), D=1−c² and Ltest=π/2+2/N, the substitution z=u²−c² gives Jk(c)≤D^k/(2kc). By Proposition 15 the balanced split is safe there if 2k log tan(Ltest/2)<log(2k B(1/2,k)). The left side is ≤(4k/N) sec(2/N)<2.01 by integrating the derivative sec(d) of log tan(π/4+d/2). The right side exceeds log(2√(πk))>4 by Wendel's inequality. Hence 2/N<d.

Write ℓ=π/2±d. With F(u)=x log sin u+(1−x) log sin(ℓ−u), let m maximize F, and Hℓ=NF(m). In scaled coordinates u=m+ty set W(y)=exp(N(F(m+ty)−F(m))), extended by zero. A subscript + or − denotes the respective arc. All derivatives below are in x with ℓ and N fixed. The mode is

    m=(ℓ+arcsin((2x−1)sin ℓ))/2.

This follows by expanding x cos(m) sin(ℓ−m)=(1−x) sin(m) cos(ℓ−m) and choosing the root continuous from x=1/2. In particular |m'|≤1.021, |m''|≤.427; sin(m),sin(ℓ−m)≥√.4−.0053>.627, since at π/2 the two sines are √x,√(1−x), and both angles vary at rate at most 1 in ℓ. Both mode-to-endpoint distances are <1.

Let s be the argument of the inner first circular moment. Set b=(s−m+)/t, B=m−+m++tb. The inner integral divided by exp(H+)t²/2 is

    H=∫ W+(y) |sin(t(y−b))|/t dy.

The outer integral divided by exp(H−)t is O=∫W−(y)sin(B+ty)dy by reflection on the outer arc. Thus the x-curvature of log(Iin/Iout) is (H+−H−)''+(log H)''−(log O)'', with H± denoting the modal log heights.

From the mode formula for the derivative of the height in ℓ (outer.md),

    H+−H− = N ∫₀ᵈ √(4x(1−x)+tan²v) dv.

The second x derivative of the integrand is −4(1+tan²v)/(4x(1−x)+tan²v)^(3/2) ≤−4 cos d. Hence the height contribution is less than −8 cos(.0053)<−7.99.

## Uniform moment bounds

For either scaled density let J1=(log W)' and J2=(log W)'' on the interior. Integrating over y gives the following bounds, with the two columns weighted by 1 and |y| respectively.

| Integrand | No extra factor | With factor abs(y) |
|---|---:|---:|
| W | 1.81 | 1.04 |
| W abs(J1) | .061 | .082 |
| W (abs(J2)+J1²) | .13 | .179 |

The bounds include both tails and all N≥882. Here are details of the short Arb verification central.py. Define A=cot m, D=cot(ℓ−m), X=x(1−x), e=cot(ℓ)/(2√X), z=e+√(1+e²). Write Cj=x A^j+(1−x)(−D)^j. The mode equation gives C0=1, C1=0, C2=AD=z², A−D=(1−2x)z/√X, and Cj=(A−D)C(j−1)+C2 C(j−2). These formulae avoid subtracting large nearly equal first and second derivatives.

Write h=ty. For |y|≤8, |h|≤.27, and with T=tan h one obtains

    log W = N log cos h + N Σ_{j≥2} (−1)^(j−1) Cj T^j/j,

by factoring each rotated sine as cos(h) times (1+A T) or (1−D T) relative to its value at the mode. The first term has zero x derivatives. Since |tan h/h|≤1.026, the absolute derivatives of orders i=1,2 of the sum are bounded by y² (1.026)² Σ |Cj^(i)| u^(j−2)/j where u=.03368·1.026·|y|. For j≥23 use |Cj^(i)|≤100 j²·1.3^j. Indeed A,D≤1.25 from sin m,sin(ℓ−m)>.627, and their first and second derivatives have absolute values <3 and <11 respectively by the two mode derivative bounds. Twice applying the product rule to Cj gives the stated loose bound. The differentiated series converge absolutely. For j=2,...,22 central.py bounds the coefficients by interval arithmetic on 100 closed x intervals of width .001, allowing |cot ℓ|≤.00531. The recurrence is evaluated with the ordinary product, reciprocal, and square-root rules through the second derivative. The geometric majorant for j≥23 is summed exactly.

Globally W≤exp(−.98 y²), since −NF''≥N(1+2√X)/(1+sin(.0053))>1.96N by Cauchy–Schwarz. On each of 800 bins between 0 and 8, central.py uses the Gaussian at the left endpoint, the polynomial and geometric derivative majorants at the right endpoint, and a factor 2 for the two sides. The following tail proof justifies the additive 10^(−8) in each entry (also with up to three powers of |y|).

* For |y|>8, |h|≤.27, use log W=−y²∫₀¹(1−v)Q(x,m+vh)dv, where Q=x csc²(m+vh)+(1−x)csc²(ℓ−m−vh). Both sines exceed .35. Differentiating with |m'|≤1.021 and |m''|≤.427 gives |Q'|<70 and |Q''|<1000. For example |(csc²)'|≤2/.35³, |(csc²)''|≤6/.35⁴ before composing with the mode. Hence |J1|≤35y² and |J2|≤500y².
* For |h|>.27 let P=sin(u)sin(ℓ−u). Direct differentiation of NF(m+h)−NF(m) gives |J1|≤10N/P and |J2|≤25N/P². In detail, the first derivative divided by N is the difference between F_x+m' F_u at u and at m. The second is the difference between 2m' F_xu+(m')² F_uu +m'' F_u at the same points. Use |F_x|≤2/P, |F_u|≤1/P, |F_xu|≤2/P, |F_uu|≤1/P², and the bounds at m where each sine exceeds .627. To estimate W/P⁴, reduce each exponent by four. At the original mode this changes the normalized value to P(m)^(−4)<45 and the absolute log slope to at most 11. The reduced negative log density has curvature ≥1.94N because both exponents are ≥.4N and removing 4 retains a fraction ≥1−4/(.4N) of each. Therefore W/P⁴ ≤45 exp(11−.97 y²). Here |h|<1 and N≤14y² in this region.
* In either region the contribution of both tails to each tabulated entry (and the additional moments computed by the script) is below 2·50 exp(11)·21000 ∫₈^∞ y⁷ exp(−.97y²)dy <10^(−8). The last integral equals exp(−q)(q³+3q²+6q+6)/(2·.97⁴) with q=.97·64. Vanishing of the density with exponents ≥.4N permits two differentiations through the moving endpoints after extension by zero.

## Normalized curvature

On |y|≤2 both rotated sines exceed .55, so Q≤1/.55²<3.32 and W≥exp(−1.66y²). On the entire domain cos(ty)>0. Integrating just the central interval thus gives C=∫W+ cos(ty)>1.30. In fact on that interval cos(ty)>.997. As b is the scaled argument of ∫W+ exp(ity), |b|≤1.04/C<.81. The denominator ∫ W+ cos(t(y−b)) equals the modulus of the same moment and is at least C. Differentiate ∫W+ sin(t(y−b))/t=0 twice. Using its vanishing to cancel the term proportional to (b')² gives

    |b'| ≤ (.082+.81·.061)/1.30 =: b1,
    |b''| ≤ (.179+.81·.13+2 b1·.061)/1.30 =: b2.

For H, integrating just |y|≤2 gives H≥.998(1−exp(−6.64))/1.66>.58 using sinc(t(y−b))>.998 and the fact that the integral of |y−b| against a symmetric measure is minimized at b=0. Differentiating the absolute sine twice contributes the boundary term 2(b')² W+(b), since its scaled slope jumps by two. Discarding the nonpositive terms in (log H)'' then gives the upper bound

    [ .179+.81·.13+2 b1·.061+b2·1.81+2 b1² ]/.58.

For the outer integral, m−+m+ differs from 2 arcsin √x by at most d, by the opposite signs of the mode shifts on the two arcs. The sine is positive throughout the outer integration domain. On |y|≤2 it is ≥cos(arcsin(.2)+.0053+.03368·2.81). Multiplying by the central mass lower bound gives O>1.23. Furthermore ∫W− |cos(B+ty)|≤c0=(.2+.0053+.03368·.81)1.81+.03368·1.04. Write A1=2·1.021+.03368 b1, A2=2·.427+.03368 b2 to bound |B'|, |B''|. Two differentiations of O give the upper bound

    −(log O)'' ≤ A1² + (.13+2 A1·.061+A2 c0)/1.23 + ((.061+A1 c0)/1.23)².

The two costs sum to less than 6.724 (central.py), whereas the height contributes less than −7.99. Thus G is strictly concave as a function of x throughout the central range. It is symmetric about x=1/2, and G(1/2)=0 by the definition of L. Every distinct central split consequently has G<0. Together with outer.md this proves unique optimality of the balanced split at every even k≥442.
