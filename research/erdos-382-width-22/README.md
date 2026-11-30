# A maximal bad interval of width 22 for Erdős 382(ii)

Aiden Sidny (@s1dny), with Codex, 30 November 2026.

The 23 consecutive integers from 51595058839758583230 to 51595058839758583252 form a maximal run in OEIS A388654. Their product has largest prime factor 7182970057, whose square occurs at offset 19 from the left endpoint. The run gives the upper bound **0 < A388850(22) ≤ 51595058839758583230**. The least starting point is unknown. Erdős 382(ii) asks for unbounded widths and remains open. [A388850](https://oeis.org/A388850) · [Erdős 382](https://www.erdosproblems.com/382)

The Lean certificate bounds the prime factors of all 23 integers. To prove maximality in the union of *all* bad intervals, it excludes each adjacent integer using the prime barriers 51595058839758583159 and 51595058839758583469. Any bad interval through a neighbor would be confined strictly between these two primes. Each neighbor has a prime divisor larger than the gap whose square exceeds the upper barrier. A repeated largest prime in the interval product would either divide two distinct terms, placing them farther apart than the gap, or have its square divide one term, placing that term above the upper barrier.

The numerical search examined neighborhoods of prime squares. The accompanying Python checker recovers the endpoints from this prime using GNU coreutils and independently checks the arithmetic in the maximality argument. Run it with `python3 verify.py`.

## Kernel verification

Use Lean 4.33.1, formal-conjectures at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and its pinned Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Run these commands from the formal-conjectures checkout, with the absolute path to the certificate.

```sh
lake exe cache get
lake build 'FormalConjectures.ErdosProblems.«382»'
lake env lean /path/to/Erdos382Width22.lean
```

The final two declarations report only `propext`, `Classical.choice`, and `Quot.sound`. The proof adapts certificate and prime-barrier methods developed by @smrivero, @dogaozden, @drdedge and @GiridhariPradeep. Earlier work in the same project discussion includes widths 19 and 20. [Earlier certificates and discussion](https://github.com/lefttosolve2/open-math-agents/pull/120078)
