import FormalConjectures.ErdosProblems.«382»
import Mathlib

/-!
# A maximal interval of width 22 for Erdős problem 382(ii)

Aiden Sidny (@s1dny), with Codex (gpt-6.2-astra), 30 November 2026.

The 23 consecutive integers from 51595058839758583230 to
51595058839758583252 contain the square of the largest prime factor of their
product, 7182970057. Both adjacent integers belong to no such interval, giving
0 < A388850(22) ≤ 51595058839758583230. The least starting point and the
existence of arbitrarily large widths remain open.

The smoothness checker, modular primality certificates and prime-barrier
argument use the methods and supporting Lean code of @smrivero, @dogaozden,
@drdedge and @GiridhariPradeep in lefttosolve2/open-math-agents, especially
https://github.com/lefttosolve2/open-math-agents/pull/120078.
That discussion includes earlier maximal widths 19 and 20. The numerical
witness here comes from a search of prime squares above (6 × 10^9)^2.

Reproduce with Lean 4.33.1 and google-deepmind/formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53. From that checkout, run
  lake build 'FormalConjectures.ErdosProblems.«382»'
  lake env lean /path/to/Erdos382Width22.lean
-/

namespace Erdos382.Width22

open Finset

/-- The factor-list certificate method is also used by @dogaozden in PR #70318. -/
private theorem bounded_factors {q n p : ℕ} (hq : q.Prime) (hd : q ∣ n)
    (l : List ℕ) (prod_eq : n = l.prod) (small : ∀ a ∈ l, 0 < a ∧ a ≤ p) : q ≤ p := by
  obtain ⟨a,ha,hdvd⟩ := hq.prime.dvd_prod_iff.mp (prod_eq ▸ hd)
  exact (Nat.le_of_dvd (small a ha).1 hdvd).trans (small a ha).2

private theorem from_square {u v p : ℕ} (hu : 0 < u) (hv : 2 ≤ v) (hp : p.Prime)
    (base : p^2 ∈ Finset.Icc u v)
    (bounded : ∀ n ∈ Finset.Icc u v, ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) :
    Erdos382.LargestPrimeRepeated u v := by
  let P := ∏ n ∈ Finset.Icc u v, n
  have hP : 0 < P := Finset.prod_pos fun n hn => hu.trans_le (Finset.mem_Icc.mp hn).1
  have hsq : p^2 ∣ P := Finset.dvd_prod_of_mem _ base
  have hdiv : p ∣ P := (dvd_pow_self p two_ne_zero).trans hsq
  have hlarge : 1 < P := hp.one_lt.trans_le (Nat.le_of_dvd hP hdiv)
  have heq : P.maxPrimeFac = p := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le P p hP hp hdiv
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hlarge
    obtain ⟨n, hn, hd⟩ := (hq.prime.dvd_finsetProd_iff (fun z : ℕ => z)).mp Nat.maxPrimeFac_dvd
    exact bounded n hn _ hq hd
  refine ⟨hu,(Finset.mem_Icc.mp base).1.trans (Finset.mem_Icc.mp base).2,hv,?_⟩
  change P.maxPrimeFac^2 ∣ P
  rwa [heq]

/-- The modular exponent verification is adapted from @drdedge’s Erdos1052 R2.H2.R11.H1.R1. -/
private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | k + 1, b, e, p =>
    let half := powModFuel k ((b * b) % p) (e / 2) p
    if e % 2 = 1 then (b * half) % p else half

private theorem powModFuel_zmod (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k →
    ((powModFuel k b e p : ℕ) : ZMod p) = (b : ZMod p) ^ e
  | 0, b, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModFuel]
  | k + 1, b, e, he => by
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := powModFuel_zmod p k ((b * b) % p) (e / 2) he2
    have hbb : (((b * b) % p : ℕ) : ZMod p) = (b : ZMod p) ^ 2 := by simp [sq]
    rw [hbb, ← pow_mul] at ih
    dsimp [powModFuel]
    split_ifs with hodd
    · simp only [ZMod.natCast_mod, Nat.cast_mul, ih]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, mul_comm]
    · rw [ih]
      congr 1
      omega

private theorem pow_mod_eq_one {p g k : ℕ} (hlt : p - 1 < 2 ^ k)
    (hmod : powModFuel k g (p - 1) p = 1 % p) : (g : ZMod p) ^ (p - 1) = 1 := by
  have hz := powModFuel_zmod p k g (p - 1) hlt
  rw [hmod] at hz
  simpa using hz.symm

private theorem pow_mod_ne_one {p g e k : ℕ} (hlt : e < 2 ^ k)
    (hmod : powModFuel k g e p % p ≠ 1 % p) : (g : ZMod p) ^ e ≠ 1 := by
  intro heq
  apply hmod
  have hz := (powModFuel_zmod p k g e hlt).trans heq
  have hz' : ((powModFuel k g e p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hz
  exact (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hz'

private theorem prime4993 : Nat.Prime 4993 := by
  refine lucas_primality 4993 ((5 : ℕ) : ZMod 4993) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 4993) (g := 5) (k := 13) (by decide) (by decide +kernel)
  · have e : 4993 - 1 = ([2^7, 3^1, 13^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4993) (g := 5) (e := (4993-1)/2) (k := 13) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4993) (g := 5) (e := (4993-1)/3) (k := 13) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4993) (g := 5) (e := (4993-1)/13) (k := 13) (by decide) (by decide +kernel)

private theorem prime29959 : Nat.Prime 29959 := by
  refine lucas_primality 29959 ((6 : ℕ) : ZMod 29959) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 29959) (g := 6) (k := 15) (by decide) (by decide +kernel)
  · have e : 29959 - 1 = ([2^1, 3^1, 4993^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 29959) (g := 6) (e := (29959-1)/2) (k := 15) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 29959) (g := 6) (e := (29959-1)/3) (k := 15) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime4993).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 29959) (g := 6) (e := (29959-1)/4993) (k := 15) (by decide) (by decide +kernel)

private theorem prime33254491 : Nat.Prime 33254491 := by
  refine lucas_primality 33254491 ((3 : ℕ) : ZMod 33254491) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 33254491) (g := 3) (k := 25) (by decide) (by decide +kernel)
  · have e : 33254491 - 1 = ([2^1, 3^1, 5^1, 37^1, 29959^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33254491) (g := 3) (e := (33254491-1)/2) (k := 25) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33254491) (g := 3) (e := (33254491-1)/3) (k := 25) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33254491) (g := 3) (e := (33254491-1)/5) (k := 25) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33254491) (g := 3) (e := (33254491-1)/37) (k := 25) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime29959).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33254491) (g := 3) (e := (33254491-1)/29959) (k := 25) (by decide) (by decide +kernel)

private theorem prime7182970057 : Nat.Prime 7182970057 := by
  refine lucas_primality 7182970057 ((10 : ℕ) : ZMod 7182970057) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 7182970057) (g := 10) (k := 33) (by decide) (by decide +kernel)
  · have e : 7182970057 - 1 = ([2^3, 3^3, 33254491^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 7182970057) (g := 10) (e := (7182970057-1)/2) (k := 33) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 7182970057) (g := 10) (e := (7182970057-1)/3) (k := 33) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime33254491).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 7182970057) (g := 10) (e := (7182970057-1)/33254491) (k := 33) (by decide) (by decide +kernel)

private theorem prime33049 : Nat.Prime 33049 := by
  refine lucas_primality 33049 ((29 : ℕ) : ZMod 33049) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 33049) (g := 29) (k := 16) (by decide) (by decide +kernel)
  · have e : 33049 - 1 = ([2^3, 3^5, 17^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33049) (g := 29) (e := (33049-1)/2) (k := 16) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33049) (g := 29) (e := (33049-1)/3) (k := 16) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 33049) (g := 29) (e := (33049-1)/17) (k := 16) (by decide) (by decide +kernel)

private theorem prime7072487 : Nat.Prime 7072487 := by
  refine lucas_primality 7072487 ((5 : ℕ) : ZMod 7072487) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 7072487) (g := 5) (k := 23) (by decide) (by decide +kernel)
  · have e : 7072487 - 1 = ([2^1, 107^1, 33049^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 7072487) (g := 5) (e := (7072487-1)/2) (k := 23) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 107)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 7072487) (g := 5) (e := (7072487-1)/107) (k := 23) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime33049).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 7072487) (g := 5) (e := (7072487-1)/33049) (k := 23) (by decide) (by decide +kernel)

private theorem prime14341391 : Nat.Prime 14341391 := by
  refine lucas_primality 14341391 ((19 : ℕ) : ZMod 14341391) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 14341391) (g := 19) (k := 24) (by decide) (by decide +kernel)
  · have e : 14341391 - 1 = ([2^1, 5^1, 7^1, 19^1, 41^1, 263^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 14341391) (g := 19) (e := (14341391-1)/2) (k := 24) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 14341391) (g := 19) (e := (14341391-1)/5) (k := 24) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 14341391) (g := 19) (e := (14341391-1)/7) (k := 24) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 14341391) (g := 19) (e := (14341391-1)/19) (k := 24) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 41)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 14341391) (g := 19) (e := (14341391-1)/41) (k := 24) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 263)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 14341391) (g := 19) (e := (14341391-1)/263) (k := 24) (by decide) (by decide +kernel)

private theorem prime28682783 : Nat.Prime 28682783 := by
  refine lucas_primality 28682783 ((5 : ℕ) : ZMod 28682783) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 28682783) (g := 5) (k := 25) (by decide) (by decide +kernel)
  · have e : 28682783 - 1 = ([2^1, 14341391^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 28682783) (g := 5) (e := (28682783-1)/2) (k := 25) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime14341391).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 28682783) (g := 5) (e := (28682783-1)/14341391) (k := 25) (by decide) (by decide +kernel)

private theorem prime2866392157764365731 : Nat.Prime 2866392157764365731 := by
  refine lucas_primality 2866392157764365731 ((2 : ℕ) : ZMod 2866392157764365731) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 2866392157764365731) (g := 2) (k := 62) (by decide) (by decide +kernel)
  · have e : 2866392157764365731 - 1 = ([2^1, 3^2, 5^1, 157^1, 7072487^1, 28682783^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2866392157764365731) (g := 2) (e := (2866392157764365731-1)/2) (k := 62) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2866392157764365731) (g := 2) (e := (2866392157764365731-1)/3) (k := 62) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2866392157764365731) (g := 2) (e := (2866392157764365731-1)/5) (k := 62) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 157)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2866392157764365731) (g := 2) (e := (2866392157764365731-1)/157) (k := 62) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime7072487).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2866392157764365731) (g := 2) (e := (2866392157764365731-1)/7072487) (k := 62) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime28682783).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 2866392157764365731) (g := 2) (e := (2866392157764365731-1)/28682783) (k := 62) (by decide) (by decide +kernel)

private theorem prime51595058839758583159 : Nat.Prime 51595058839758583159 := by
  refine lucas_primality 51595058839758583159 ((3 : ℕ) : ZMod 51595058839758583159) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 51595058839758583159) (g := 3) (k := 66) (by decide) (by decide +kernel)
  · have e : 51595058839758583159 - 1 = ([2^1, 3^2, 2866392157764365731^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583159) (g := 3) (e := (51595058839758583159-1)/2) (k := 66) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583159) (g := 3) (e := (51595058839758583159-1)/3) (k := 66) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime2866392157764365731).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583159) (g := 3) (e := (51595058839758583159-1)/2866392157764365731) (k := 66) (by decide) (by decide +kernel)

private theorem prime4111 : Nat.Prime 4111 := by
  refine lucas_primality 4111 ((12 : ℕ) : ZMod 4111) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 4111) (g := 12) (k := 13) (by decide) (by decide +kernel)
  · have e : 4111 - 1 = ([2^1, 3^1, 5^1, 137^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4111) (g := 12) (e := (4111-1)/2) (k := 13) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4111) (g := 12) (e := (4111-1)/3) (k := 13) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4111) (g := 12) (e := (4111-1)/5) (k := 13) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 137)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4111) (g := 12) (e := (4111-1)/137) (k := 13) (by decide) (by decide +kernel)

private theorem prime73064569 : Nat.Prime 73064569 := by
  refine lucas_primality 73064569 ((11 : ℕ) : ZMod 73064569) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 73064569) (g := 11) (k := 27) (by decide) (by decide +kernel)
  · have e : 73064569 - 1 = ([2^3, 3^1, 43^1, 83^1, 853^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 73064569) (g := 11) (e := (73064569-1)/2) (k := 27) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 73064569) (g := 11) (e := (73064569-1)/3) (k := 27) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 73064569) (g := 11) (e := (73064569-1)/43) (k := 27) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 83)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 73064569) (g := 11) (e := (73064569-1)/83) (k := 27) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 853)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 73064569) (g := 11) (e := (73064569-1)/853) (k := 27) (by decide) (by decide +kernel)

private theorem prime4237745003 : Nat.Prime 4237745003 := by
  refine lucas_primality 4237745003 ((2 : ℕ) : ZMod 4237745003) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 4237745003) (g := 2) (k := 32) (by decide) (by decide +kernel)
  · have e : 4237745003 - 1 = ([2^1, 29^1, 73064569^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4237745003) (g := 2) (e := (4237745003-1)/2) (k := 32) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4237745003) (g := 2) (e := (4237745003-1)/29) (k := 32) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime73064569).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 4237745003) (g := 2) (e := (4237745003-1)/73064569) (k := 32) (by decide) (by decide +kernel)

private theorem prime51595058839758583469 : Nat.Prime 51595058839758583469 := by
  refine lucas_primality 51595058839758583469 ((2 : ℕ) : ZMod 51595058839758583469) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 51595058839758583469) (g := 2) (k := 66) (by decide) (by decide +kernel)
  · have e : 51595058839758583469 - 1 = ([2^2, 11^2, 29^1, 211^1, 4111^1, 4237745003^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583469) (g := 2) (e := (51595058839758583469-1)/2) (k := 66) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583469) (g := 2) (e := (51595058839758583469-1)/11) (k := 66) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583469) (g := 2) (e := (51595058839758583469-1)/29) (k := 66) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 211)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583469) (g := 2) (e := (51595058839758583469-1)/211) (k := 66) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime4111).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583469) (g := 2) (e := (51595058839758583469-1)/4111) (k := 66) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime4237745003).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 51595058839758583469) (g := 2) (e := (51595058839758583469-1)/4237745003) (k := 66) (by decide) (by decide +kernel)

private theorem prime1613 : Nat.Prime 1613 := by
  refine lucas_primality 1613 ((3 : ℕ) : ZMod 1613) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 1613) (g := 3) (k := 11) (by decide) (by decide +kernel)
  · have e : 1613 - 1 = ([2^2, 13^1, 31^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1613) (g := 3) (e := (1613-1)/2) (k := 11) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1613) (g := 3) (e := (1613-1)/13) (k := 11) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 31)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1613) (g := 3) (e := (1613-1)/31) (k := 11) (by decide) (by decide +kernel)

private theorem prime525839 : Nat.Prime 525839 := by
  refine lucas_primality 525839 ((13 : ℕ) : ZMod 525839) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 525839) (g := 13) (k := 20) (by decide) (by decide +kernel)
  · have e : 525839 - 1 = ([2^1, 163^1, 1613^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 525839) (g := 13) (e := (525839-1)/2) (k := 20) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 163)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 525839) (g := 13) (e := (525839-1)/163) (k := 20) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime1613).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 525839) (g := 13) (e := (525839-1)/1613) (k := 20) (by decide) (by decide +kernel)

private theorem prime8775201233 : Nat.Prime 8775201233 := by
  refine lucas_primality 8775201233 ((3 : ℕ) : ZMod 8775201233) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 8775201233) (g := 3) (k := 34) (by decide) (by decide +kernel)
  · have e : 8775201233 - 1 = ([2^4, 7^1, 149^1, 525839^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8775201233) (g := 3) (e := (8775201233-1)/2) (k := 34) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8775201233) (g := 3) (e := (8775201233-1)/7) (k := 34) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 149)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8775201233) (g := 3) (e := (8775201233-1)/149) (k := 34) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime525839).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 8775201233) (g := 3) (e := (8775201233-1)/525839) (k := 34) (by decide) (by decide +kernel)

private theorem prime438760061651 : Nat.Prime 438760061651 := by
  refine lucas_primality 438760061651 ((6 : ℕ) : ZMod 438760061651) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 438760061651) (g := 6) (k := 39) (by decide) (by decide +kernel)
  · have e : 438760061651 - 1 = ([2^1, 5^2, 8775201233^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 438760061651) (g := 6) (e := (438760061651-1)/2) (k := 39) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 438760061651) (g := 6) (e := (438760061651-1)/5) (k := 39) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime8775201233).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 438760061651) (g := 6) (e := (438760061651-1)/8775201233) (k := 39) (by decide) (by decide +kernel)

private theorem prime1873 : Nat.Prime 1873 := by
  refine lucas_primality 1873 ((10 : ℕ) : ZMod 1873) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 1873) (g := 10) (k := 11) (by decide) (by decide +kernel)
  · have e : 1873 - 1 = ([2^4, 3^2, 13^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1873) (g := 10) (e := (1873-1)/2) (k := 11) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1873) (g := 10) (e := (1873-1)/3) (k := 11) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 1873) (g := 10) (e := (1873-1)/13) (k := 11) (by decide) (by decide +kernel)

private theorem prime40507371001 : Nat.Prime 40507371001 := by
  refine lucas_primality 40507371001 ((7 : ℕ) : ZMod 40507371001) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 40507371001) (g := 7) (k := 36) (by decide) (by decide +kernel)
  · have e : 40507371001 - 1 = ([2^3, 3^5, 5^3, 89^1, 1873^1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 40507371001) (g := 7) (e := (40507371001-1)/2) (k := 36) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 40507371001) (g := 7) (e := (40507371001-1)/3) (k := 36) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 40507371001) (g := 7) (e := (40507371001-1)/5) (k := 36) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 89)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 40507371001) (g := 7) (e := (40507371001-1)/89) (k := 36) (by decide) (by decide +kernel)
    · have heq := (Nat.prime_dvd_prime_iff_eq hq prime1873).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 40507371001) (g := 7) (e := (40507371001-1)/1873) (k := 36) (by decide) (by decide +kernel)

/-- A388654 is the set of numbers in at least one interval with repeated largest prime. -/
def Covered (n : ℕ) : Prop := ∃ u v : ℕ, n ∈ Icc u v ∧ Erdos382.LargestPrimeRepeated u v

/-- The prime barrier argument is adapted from @GiridhariPradeep's proof of
Erdos382 parts.i.R1.H2. It includes a prime at the left endpoint. -/
private lemma excludes_prime {u v q : ℕ} (h : Erdos382.LargestPrimeRepeated u v)
    (hq : q.Prime) (hm : q ∈ Icc u v) : False := by
  obtain ⟨huq,hqv⟩ := mem_Icc.mp hm
  have h2u : v < 2 * u := Erdos382.lt_two_mul_of_largestPrimeRepeated h
  obtain ⟨hu, -, hv, hdvd⟩ := h
  have hP0 : ∏ m ∈ Finset.Icc u v, m ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun m hm ↦ by have := (Finset.mem_Icc.1 hm).1; omega
  have hqP : q ∣ ∏ m ∈ Finset.Icc u v, m :=
    Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hP1 : 1 < ∏ m ∈ Finset.Icc u v, m :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hP0) hqP)
  set p := Nat.maxPrimeFac (∏ m ∈ Finset.Icc u v, m)
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ hP1
  have hpq : q ≤ p := Nat.le_maxPrimeFac hP0 hq hqP
  have hv2 : v < 2 * p := by omega
  have key : ∀ m ∈ Finset.Icc u v, p ∣ m → m = p := by
    rintro m hm ⟨k, rfl⟩
    have hm' := Finset.mem_Icc.1 hm
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> omega
    · have := Nat.mul_le_mul_left p hk
      linarith [hm'.2]
  have hpmem : p ∈ Finset.Icc u v := by
    obtain ⟨m, hm, hpm⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1
      (Nat.maxPrimeFac_dvd (n := ∏ m ∈ Finset.Icc u v, m))
    rwa [← key m hm hpm]
  rw [← Finset.mul_prod_erase _ _ hpmem, pow_two] at hdvd
  obtain ⟨m, hm, hpm⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1
    ((mul_dvd_mul_iff_left hp.ne_zero).1 hdvd)
  exact (Finset.mem_erase.1 hm).1 (key m (Finset.mem_of_mem_erase hm) hpm)

/-- The square-or-gap bound from the project proof of the Ramachandra variant. -/
private theorem repeated_bound {u v : ℕ} (rep : Erdos382.LargestPrimeRepeated u v) :
    let p := Nat.maxPrimeFac (∏ m ∈ Icc u v, m)
    p ≤ v-u ∨ p^2 ≤ v := by
  classical
  obtain ⟨hu,huv,hv,hrep⟩ := rep
  let S := Icc u v
  let P := ∏ m ∈ S, m
  let p := Nat.maxPrimeFac P
  change p ≤ v-u ∨ p^2 ≤ v
  by_cases le : p ≤ v-u
  · exact Or.inl le
  right
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have vP : v ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨huv,le_rfl⟩)
  have h1 : 1 < P := (show 1 < v by omega).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) vP)
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ h1
  obtain ⟨m,hm,hpm⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp (Nat.maxPrimeFac_dvd (n:=P))
  have notdv : ¬ p ∣ ∏ x ∈ S.erase m, x := by
    intro hd
    obtain ⟨x,hx,hpx⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    obtain ⟨neq,hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨xu,xv⟩ := Finset.mem_Icc.mp hx'
    obtain ⟨mu,mv⟩ := Finset.mem_Icc.mp hm
    rcases lt_or_gt_of_ne neq with lt|gt
    · have := Nat.le_of_dvd (show 0 < m-x by omega) (Nat.dvd_sub hpm hpx)
      omega
    · have := Nat.le_of_dvd (show 0 < x-m by omega) (Nat.dvd_sub hpx hpm)
      omega
  have hc := ((Nat.Prime.coprime_iff_not_dvd hp).mpr notdv).pow_left 2
  change p^2 ∣ ∏ m ∈ S, m at hrep
  rw [← Finset.mul_prod_erase _ _ hm] at hrep
  exact (Nat.le_of_dvd (show 0 < m by have := (Finset.mem_Icc.mp hm).1; omega)
    (hc.dvd_of_dvd_mul_right hrep)).trans (Finset.mem_Icc.mp hm).2


/-- Two prime barriers localize every interval that could contain n. A prime
factor of n whose square exceeds the upper barrier and whose size exceeds the
barrier gap then rules out every such interval, including longer extensions. -/
theorem barrier {n l r q : ℕ} (hl : l.Prime) (hr : r.Prime) (hq : q.Prime)
    (left : l < n) (right : n < r) (hd : q ∣ n) (gap : r-l < q) (sq : r < q^2) :
    ¬ Covered n := by
  rintro ⟨u,v,hm,rep⟩
  obtain ⟨hun,hnv⟩ := mem_Icc.mp hm
  have lo : l < u := by
    by_contra! e
    exact excludes_prime rep hl (mem_Icc.mpr ⟨e,by omega⟩)
  have hi : v < r := by
    by_contra! e
    exact excludes_prime rep hr (mem_Icc.mpr ⟨by omega,e⟩)
  let P := ∏ m ∈ Icc u v, m
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun m hm => by
    have := (mem_Icc.mp hm).1
    have := rep.1
    omega
  have dq : q ∣ P := hd.trans (dvd_prod_of_mem _ hm)
  have le := Nat.le_maxPrimeFac hP hq dq
  have dich := repeated_bound rep
  change P.maxPrimeFac ≤ v-u ∨ P.maxPrimeFac^2 ≤ v at dich
  rcases dich with small|large
  · omega
  · have pows := Nat.pow_le_pow_left le 2
    omega


theorem witness : Erdos382.LargestPrimeRepeated 51595058839758583230 51595058839758583252 := by
  apply from_square (p := 7182970057) (by decide) (by decide) prime7182970057 (by decide)
  intro n hn q hq hd
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hn
  interval_cases n
  · exact bounded_factors hq hd [2, 3, 3, 5, 2003, 8999, 24793, 1282807] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [1471, 1471, 1023409, 23298799] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 2, 2, 2, 6563, 203183, 604558547] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [3, 7, 53, 383, 647, 673, 1327, 209471] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 17, 43, 33533, 132661, 7933139] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [5, 6553, 27397939, 57475141] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 2, 3, 29, 79, 1651667, 1136264099] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [11, 1285658063, 3648295009] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 19, 797, 18121, 42073, 2234501] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [3, 3, 173, 51433237, 644281471] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 5, 7, 13, 51306929, 276268079] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [31, 6263, 14058887, 18902231] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 3, 109, 569, 9558397, 14505511] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [139, 13901, 99961, 267126317] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 2, 191, 3761, 79201, 226715261] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [3, 5, 241, 2069, 1157237, 5960971] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 5581, 2039771, 2266129273] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [7, 47, 103, 1607, 6761, 140135503] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 2, 2, 2, 3, 3, 3, 11, 23, 14195593, 33254491] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [7182970057, 7182970057] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 5, 5, 5, 287117141, 718801513] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [3, 17, 137, 1163, 1091777, 5815723] (by decide +kernel) (by decide)
  · exact bounded_factors hq hd [2, 2, 2001049123, 6446001031] (by decide +kernel) (by decide)

/-- The bounded instance of the exact Erdős 382(ii) statement. -/
theorem through_twenty_two : ∀ k : ℕ, k ≤ 22 →
    ∃ u v : ℕ, Erdos382.LargestPrimeRepeated u v ∧ k ≤ v - u := by
  intro k hk
  exact ⟨51595058839758583230, 51595058839758583252, witness, le_trans hk (by decide)⟩

/-- Both neighboring integers are excluded from the union of all bad intervals. -/
theorem maximal : (∀ n ∈ Icc 51595058839758583230 51595058839758583252, Covered n) ∧ ¬ Covered 51595058839758583229 ∧ ¬ Covered 51595058839758583253 := by
  refine ⟨fun n hn => ⟨51595058839758583230, 51595058839758583252, hn, witness⟩, ?_, ?_⟩
  · exact barrier prime51595058839758583159 prime51595058839758583469 prime438760061651 (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact barrier prime51595058839758583159 prime51595058839758583469 prime40507371001 (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel)

end Erdos382.Width22

#print axioms Erdos382.Width22.through_twenty_two
#print axioms Erdos382.Width22.maximal
