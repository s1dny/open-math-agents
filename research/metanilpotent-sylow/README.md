# Prescribing Sylow intersections in finite metanilpotent groups

Aiden Sidny

Write $P^x=x^{-1}Px$ and $a^x=x^{-1}ax$. For a group $L$ acting on a set, $C_L(v)$ denotes the stabilizer of $v$.

**Theorem.** Suppose $G$ is finite, $F$ is a nilpotent normal subgroup, and $G/F$ is nilpotent. Fix pairwise distinct primes $p_i$, Sylow $p_i$-subgroups $P_i$ of $G$, and elements $g_i$ of $G$. There is an $x\in F$ such that, for every $i$,
$$
 P_i\cap P_i^x\ \leq\ P_i\cap P_i^{g_i}.
$$

Consequently one can attain any individually prescribed inclusion-minimal intersections simultaneously. Indeed, choose each $g_i$ realizing the prescribed intersection. Minimality forces each containment in the theorem to be equality. This proves Conjecture A of Lisi and Sabatini for finite groups of Fitting height at most two. Their odd-order metanilpotent theorem, and the subsequent solvable-group theorem of Huang, Lisi, Rizzoli and Sabatini under a condition on all quotients, are important antecedents. [Lisi–Sabatini](https://arxiv.org/abs/2505.21222) · [Huang–Lisi–Rizzoli–Sabatini (HLRS)](https://arxiv.org/abs/2609.28403)

## The linear input

Let $K$ be finite nilpotent and act linearly on a finite vector space $E$ in characteristic $s$ coprime to $|K|$. Let $K_i$ be its Sylow factors for distinct primes. For arbitrary $a_i,b_i\in E$ there is a single $e\in E$ such that
$$
 C_{K_i}(e+a_i)\leq C_{K_i}(b_i)\qquad\text{for all }i. \tag{1}
$$

We use the argument for (2.1)–(2.3) in the proof of HLRS Proposition 2.3. The proposition itself assumes the existence of regular orbits. Here is why the intermediate containment holds for arbitrary witnesses. Pass to the faithful image of $K$ and decompose $E$ into isotypic components by Maschke's theorem. On each component the authors use a tensor decomposition in which each active Sylow factor acts on its own factor. Its stabilizer at a tensor consists of the elements fixing every column in the corresponding matrix flattening. In their first case every shifted flattening can be made surjective, so its stabilizer acts trivially on the component. In their second case there is a single factor with more rows than columns. The construction chooses the column space of that shifted flattening to contain the column space of the corresponding witness. Its pointwise stabilizer therefore fixes the witness. For the remaining factors the shifted matrices are surjective. This proves the componentwise containment for all choices of witness, including zero. Stabilizers intersect over the components. Pulling back along the Sylow images gives (1), and unused factors can be given zero witnesses. [HLRS, proof of Proposition 2.3](https://arxiv.org/html/2609.28403v1#S2.SS2)

## A lift for nonabelian kernels

**Lemma.** Let a finite nilpotent $s'$-group $K$ act by automorphisms on a finite $s$-group $S$. Let $K_i$ be Sylow factors of $K$ at distinct primes, allowing a trivial factor. For arbitrary $u_i,w_i\in S$, there is a $z\in S$ with
$$
 C_{K_i}(z^{u_i})\leq C_{K_i}(w_i)\qquad\text{for all }i. \tag{2}
$$

Induct on $|S|$. The assertion holds for $S=1$. Otherwise let $E=\{e\in Z(S):e^s=1\}$. This nontrivial characteristic elementary abelian subgroup gives a smaller quotient $Q=S/E$. Use bars for images in $Q$. By induction we can choose $q\in Q$ such that
$$
 H_i:= C_{K_i}(q^{\bar u_i})\leq C_{K_i}(\bar w_i)
$$
for each $i$. Choose **one** lift $t$ of $q$. The two fibers over $q^{\bar u_i}$ and $\bar w_i$ are invariant under $H_i$. Each is an affine space over $E$ via multiplication by central elements. Each $h\in H_i$ acts affinely on each of these spaces with linear part its restriction to $E$.

Each fiber has an $H_i$-fixed point. Indeed, the affine average of the $|H_i|$ translates of any point, indexed with multiplicity by $H_i$, is defined since $s\nmid |H_i|$. Its coefficients sum to one, and $H_i$ permutes the summands. Choose such origins $o_i$ and $v_i$ in the two fibers. Define $a_i,b_i\in E$ by
$$
 t^{u_i}=o_i a_i,\qquad w_i=v_i b_i.
$$
The $H_i$ lie in distinct Sylow factors of $K$ and their product is their internal direct product. Apply (1) to this product acting on $E$, with its Sylow factors $H_i$; trivial factors impose no condition. Obtain $e$ as in (1), using additive notation within $E$.

Set $z=te$. Centrality gives $z^{u_i}=o_i(a_i+e)$ in the first fiber. Any element of $K_i$ fixing $z^{u_i}$ induces a stabilizer of $q^{\bar u_i}$, so lies in $H_i$. Since it fixes $o_i$, it fixes $a_i+e$. By (1) it fixes $b_i$, and it fixes $v_i$ by construction. It therefore fixes $w_i$. This proves (2).

## From the kernel to Sylow intersections

Choose $K\leq G$ inclusion-minimal among subgroups mapping onto $G/F$. Every maximal subgroup $M$ of $K$ has proper image in $G/F$. Put this image in a maximal subgroup $U$ of $G/F$. Nilpotence makes $U$ normal. Its preimage in $K$ is proper and contains $M$, hence equals $M$. Thus every maximal subgroup of $K$ is normal, so the finite group $K$ is nilpotent. In particular $G=KF=FK$. The intersection $K\cap F$ can be nontrivial.

For each prime $p$ write $F_p,K_p$ for the Sylow factors of $F,K$, taking the trivial subgroup when necessary. Each $F_p$ is characteristic in $F$ and normal in $G$. The product $T_p=F_p K_p$ is a Sylow $p$-subgroup of $G$. Indeed, $F_p\cap K_p$ is the Sylow $p$-subgroup of $F\cap K$, since the $p$-elements in each nilpotent group form its Sylow factor. Taking $p$-parts in $|G|=|F||K|/|F\cap K|$ now gives $|T_p|=|G|_p$. The group $K$ normalizes $T_p$. Since $G=KF$, the group $F$ acts transitively on the Sylow $p$-subgroups. In fact $F_{p'}=\prod_{s\ne p} F_s$ acts transitively, since $F_p$ is contained in every Sylow $p$-subgroup.

Fix $i$ and put $p=p_i$. Choose $u_i,y_i\in F_{p'}$ with $P_i=T_p^{u_i}$ and $P_i^{g_i}=P_i^{y_i}$. For $x\in F$ let $x_{p'}$ be its $F_{p'}$-coordinate. We claim
$$
 P_i\cap P_i^x=C_{P_i}(x_{p'}). \tag{3}
$$
The $p$-coordinate belongs to $P_i$, so $P_i^x=P_i^{x_{p'}}$. If $b\in P_i$ and $b^{x_{p'}}\in P_i$, the two have the same image modulo the normal subgroup $F_{p'}$. The quotient map is injective on $P_i$, so $b^{x_{p'}}=b$. Conversely any element of $P_i$ centralizing $x_{p'}$ belongs to both Sylow subgroups.

We now choose $x_s\in F_s$ one prime $s\mid |F|$ at a time. On $F_s$ the group $K_{s'}=\prod_{p\ne s}K_p$ acts by conjugation and has order coprime to $s$. For indices with $p_i\ne s$, let $u_{i,s},y_{i,s}$ denote the $F_s$-coordinates of $u_i,y_i$. Apply (2) to $S=F_s$, with twists $u_{i,s}^{-1}$ and witnesses $y_{i,s}^{u_{i,s}^{-1}}$. This produces a common $x_s$ such that
$$
 C_{K_{p_i}}(x_s^{u_{i,s}^{-1}})\leq C_{K_{p_i}}(y_{i,s}^{u_{i,s}^{-1}}).
$$

For $h\in P_i$ centralizing $x_s$, write $h^{u_i^{-1}}=dk$ with $d\in F_{p_i}$ and $k\in K_{p_i}$. Then $dk$ centralizes $x_s^{u_i^{-1}}=x_s^{u_{i,s}^{-1}}$. Since $s\ne p_i$, $d$ centralizes all of $F_s$. Thus $k$ fixes the same element, and the displayed containment forces $k$ to centralize $y_{i,s}^{u_{i,s}^{-1}}$. So does $dk$. Conjugating back, $h$ centralizes $y_{i,s}$. This holds for every $s\ne p_i$.

Finally set $x=\prod_s x_s\in F$. Conjugation preserves each $F_s$, so any $h\in P_i$ centralizing $x_{p_i'}$ centralizes each of its primary components. The preceding paragraph then gives $h\in C_{P_i}(y_i)$, as $y_i$ has trivial $p_i$-component. Applying (3) to both $x$ and $y_i$ proves the theorem.

## Range of the result

For example, let $V=\mathbf F_3^2$ and let $D_8$ act by signed permutation matrices. Every vector has a nontrivial stabilizer: a vector on a coordinate axis is fixed by changing the sign of the other coordinate, and a vector with both coordinates nonzero is fixed by a signed transposition. Since the action is faithful, the $2$-core of $V\rtimes D_8$ is trivial (a normal $2$-subgroup centralizes $V$ and meets it trivially). Formula (3) shows that no pair of Sylow $2$-subgroups meets in this core. This example already appears in the literature. It explains why the all-quotients core hypothesis cannot supply the theorem above. The unrestricted finite-group conjecture remains open. [HLRS, Example 2.2 and Theorem 1.1](https://arxiv.org/html/2609.28403v1)

One can see the three-prime, nonabelian-kernel and nonsplit features in one extension. Let $S$ be the Heisenberg group on $V\times\mathbf F_3$ with law $(v,t)(w,u)=(v+w,t+u+\frac12\det(v,w))$. The signed permutation matrices act on $S$ by $(v,t)\mapsto(Av,\det(A)t)$. Let the generalized quaternion group $Q_{16}$ act through $Q_{16}/Z(Q_{16})\cong D_8$, and let $C_3$ act trivially on $S$. On the additive group $C_7$, let $Q_{16}$ act through the signed determinant $\{1,-1\}$ and a generator of $C_3$ act by multiplication by $2$. Form
$$
 G=(S\times C_7)\rtimes(Q_{16}\times C_3),\qquad
 F=S\times C_7\times Z(Q_{16}).
$$
Then $F$ is nonabelian nilpotent and $G/F\cong D_8\times C_3$. A section of $G\to G/F$, restricted to $D_8$ and projected to $Q_{16}$, would embed $D_8$ in $Q_{16}$, which has only one involution. Thus the extension by this $F$ is nonsplit. Projection onto the $V$ and $D_8$ coordinates gives the preceding bad-core quotient. This puts the example outside both the two-prime transitivity theorem and the all-quotients core theorem.

## Checking the formal components

[Supplement.lean](Supplement.lean) proves that every epimorphism of finite groups onto a nilpotent group restricts to an epimorphism on a nilpotent subgroup of its domain. [FiberLift.lean](FiberLift.lean) proves the affine fixed-point lemma and the simultaneous two-fiber implication given (1) as an explicit hypothesis. [Intersection.lean](Intersection.lean) proves the disjoint-normal-subgroup identity used in (3), states the manuscript claim as a predicate, and derives Conjecture A for the specified kernel from that predicate as a hypothesis. The tensor argument, the construction of the fibers from the group quotient, the induction on the kernel, and the final Sylow argument are verified in the manuscript. The full theorem has no end-to-end Lean proof here.

To reproduce, use a Lean project with Lean 4.33.1 and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From that project's root, with `proof_dir` set to the absolute path of this directory, run

```sh
lake env lean "$proof_dir/Supplement.lean"
lake env lean "$proof_dir/FiberLift.lean"
lake env lean "$proof_dir/Intersection.lean"
```
