# Effective outer range

For even k ≥ 442, every split p ≤ 0.41k is safe at the published upper bound L = π/2 + d for the balanced length, where d = log(8π(k+1/2))/(4(k−1)). This is a written estimate with a one-dimensional Arb verification in outer.py. The notation for Iin, Iout and Φ follows Theorem 3 and Proposition 25 in Ivanisvili's October 27 draft.

## Splits with 0.07k < p ≤ 0.41k

Write a=2p−1, b=2(k−p)−1, N=a+b, x=a/N, r=2√(ab)/N. Then x>.069 and .5≤r≤.984. For ℓ=π/2±d write Aℓ(u)=sin(u)^a sin(ℓ−u)^b, mℓ for its mode, Hℓ=log Aℓ(mℓ) and V=−log Aℓ. Write m+, m− for the two modes and m0=arcsin √x. We have 0<dmℓ/dℓ<1 by differentiation of the mode equation. Put d0=.0053≥d. By the draft's Lemma 22, V''≥κ=N c on the plus arc with c=(1+r)/(1+sin d0).

The two portions defining the inner integral on either side of the angular mean s are equal. Select the portion on the side of s away from m+. On that portion |sin(u−s)|≤|u−m+|. Therefore Iin ≤ exp(H+)/κ by integrating the half-Gaussian times |u−m+|.

Writing z=a cot mℓ=b cot(ℓ−mℓ), the mode equation gives z=N(cot ℓ+√(cot²ℓ+r²))/2, and Hℓ'=z. The odd cot term cancels in integration about π/2. Thus H+−H− ≤ Nd [r+tan²(d0)/(2r)]. Also V''(m−)=N+Nz²/(ab) ≤ N K, where K=1+(√(1+t²)+t)² and t=tan(d0)/r. In the following let Kactual=V''(m−), which is at least 2N and at most 2.023N.

For the inner normalized measure integration by parts gives E[(u−m+)V'(u)]=1, hence E[(u−m+)²]≤1/κ. Taking the argument of E exp(i(u−m+)) gives |s−m+|≤κ^(−1/2)/(1−1/(2κ)) since its real part is positive. The two mode displacements from m0 have opposite signs and magnitudes at most d. It follows that sin(m−+s)≥w=r(1−e²/2)−√(1−r²)e, where e=d0+(882c)^(−1/2)/(1−1/(1764c)). This uses sin(2m0)=r and N≥882.

On the minus arc pair the integrands at m−±y for 0≤y≤3/√N. Both points lie on the arc since sin(m−),sin(ℓ−m−)≥√.069−d0>√.06. The geometric mean of their densities divided by exp(H−) is

    (1−sin²y/sin²m−)^(a/2) (1−sin²y/sin²(ℓ−m−))^(b/2).

Using log(1−v)≥−v−v²/[2(1−v)], its logarithm is ≥−Kactual y²/2−11Ny⁴. Indeed the quartic coefficient is ≤2.023N/[4·.06(1−9/(882·.06))]<11N. The geometric mean of the sine factors is √(sin²(m−+s)−sin²y)≥w(1−y²/w²). Put A=y²/w² and B=11Ny⁴. The bound w>3/√N gives 0≤A≤1. Since B≥0, (1−A)exp(−B)≥(1−A)(1−B)≥1−A−B. This also holds at N=882 and y=3/√N, where 1−B=−1/98. Pairing by AM–GM therefore gives a lower integrand exp(H−) w exp(−Kactual y²/2)(1−y²/w²−11Ny⁴), counting both sides. Extending the Gaussian to the whole line costs at most .00003 of its mass since erfc(3)<.00003. Its second and fourth moments are ≤1/(2N) and ≤3/(4N²). Therefore Iout ≥ exp(H−) w √(2π/(NK)) (1−loss), with loss=.00003+1/(1764 w²)+33/3528. The interval evaluation checks w>3/√N and 1−loss>0 over the stated range.

Together these give the upper bound U in outer.py. In its dependence on k, the only terms are (r+tan²(d0)/(2r)) log(8π(k+.5))/2 − log(2k−2)/2, decreasing since the first coefficient before division by two is <1. Evaluate at k=442. The script encloses U on all 4840 closed intervals of width .0001 covering [.5,.984], with U<−.02 throughout.

## Splits with p ≤ 0.07k

Put q=k−p, y=√(pq)/k ≤ .256, A=log(8π(k+.5)), and

    h(y)=−log y + A y − (log k)/2 − (3 log 2)/2 − log(1+2y)/2.

Here Φ≤h(y)+.35. Details for the error budget follow. The normalizing beta integral over [.49,.50] alone gives τ≤100·(.8/.49)^(p−.5) (.2/.5)^(q−.5)·.2 ≤100·(.5)^k. In particular tan(d)/[(1−2tan d)(1−τ)] ≤ d(1+2.1d), by tan d≤d/(1−d²/2), d<.0053 and τ<.001d². Wendel's bounds give D1≤2√pq, D2≤2√pq(1+1/(4p))(1+1/(4q)). Compared to A y, the two D terms in Φ together cost at most

    .256 A/(k−1) + 4.2·.256 k d²
    + (1+2.1d)d[(√k+1)/2+1/8] < .085.

Here 4dk=A k/(k−1), q/p≤k and p/q≤1. The quantities A/(k−1), √k d and k d² decrease from k=442 by differentiation. The cos term costs at most 2k d²<.025, the τ term <.001, and log(1+sin d)/2<.003. The ratio of beta functions costs at most −log y + log((1+1/(2p))(1+1/(2q)))/2, with the correction <.205 because q≥k/2. Finally (√a+√b)² ≥2k(1+2y)−2−2/y, using √(1−v)≥1−v on (2p−1)(2q−1)/(4pq). Thus the correction to the logarithm in the curvature factor is at most −log(1−(1+k/√(k−1))/k)/2<.027. These errors sum to less than .35.

The convex h attains its maximum over [√(k−1)/k,.256] at an endpoint. At the left endpoint h≤−log(1−1/k)/2+A/√k−(3 log 2)/2<−.59 as A/√k decreases. At .256 it decreases in k and is <−.54 at k=442. Hence Φ<0 for all the extreme splits. Proposition 25 implies safety there. This completes the outer comparison.
