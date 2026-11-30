# Linear block lengths for antipowers in Sturmian words

Fix an irrational slope α in (0,1) and a real intercept b. Use either the lower mechanical word (successive differences of floors of b+nα) or the upper mechanical word (successive differences of ceilings). Then the following conditions are equivalent.

- There is a natural number C such that, for every order k ≥ 1 and every starting index n ≥ 0, some integer L between 1 and Ck gives k consecutive, pairwise distinct length-L blocks starting at n.
- There is a real c > 0 such that every reduced rational p/q with q > 0 satisfies q |qα − p| ≥ c.

The Lean theorems are `MechanicalAntipowers.lower_classification` and `MechanicalAntipowers.upper_classification`. The intercept stays fixed throughout each equivalence. The passage from mechanical words to Sturmian words uses the classical representation theorem, and the passage from the rational inequality to bounded continued-fraction digits uses the classical criterion for bad approximability. Both identifications are external to the Lean file. [Lothaire, Theorem 2.1.13](https://ii.uni.wroc.pl/~aje/WordEq2017/papers/Lothaire_Algebraic.pdf) · [Diophantine approximation criterion](https://assets.cambridge.org/97811075/52371/excerpt/9781107552371_excerpt.pdf)

## Proof

For sufficiency, a reduced Dirichlet approximant p/q gives a length L that is a fixed multiple of q. The first q rotation points cover the circle to within 2/q. Bad approximability keeps each of the first k−1 block shifts far enough from an integer that two blocks separated by that shift differ. The same L works at every start and intercept for that order.

For necessity, suppose a constant C works. A reduced p/q with q |qα−p| < 1/(72(C+1)) would defeat it at order k = 8q+1. From the given intercept, choose a start n whose phase is near the midpoint of a rational grid cell. For each candidate L ≤ Ck, Dirichlet approximation gives a shift s between 1 and 8q with sLα close to an integer. The small approximation error keeps the phases for blocks 0 and s in the same cells at all prefix lengths through L. Their letters therefore coincide. The start n works against every candidate L, even though s can depend on L. Reflection and letter complementation transfer the lower classification to the upper coding, including at discontinuities.

## Prior work and scope

Garg's Theorem 6 gives the all-start linear bound for the Fibonacci word. Fici, Restivo, Silva and Zamboni give qualitative existence at every start for aperiodic uniformly recurrent words. The classification here treats ordinary antipowers for all irrational mechanical slopes. Related work characterizes bounded partial quotients via the abelian critical exponent. The general morphic-word conjecture of Berger and Defant remains open beyond the cases covered in the literature. [Garg](https://doi.org/10.46298/dmtcs.7134) · [Fici et al.](https://arxiv.org/abs/1606.02868) · [Abelian powers and repetitions in Sturmian words](https://arxiv.org/abs/1506.02797) · [Berger and Defant](https://doi.org/10.1016/j.aam.2020.102104)

## Replay

From the root of this PR checkout, with Git and Elan installed, run the following in a POSIX shell. The pinned formal-conjectures manifest selects Mathlib and Lean 4.33.1.

```sh
proof="$PWD/research/sturmian-antipowers/Antipowers.lean"
deps=$(mktemp -d)
git clone https://github.com/google-deepmind/formal-conjectures "$deps/fc"
cd "$deps/fc"
git checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
lake env lean "$proof"
```

With that dependency checkout already populated, only the final Lean command is needed from its root, using the absolute proof path. The file ends with an axiom report for each classification. Each reports exactly `propext`, `Classical.choice`, and `Quot.sound`.
