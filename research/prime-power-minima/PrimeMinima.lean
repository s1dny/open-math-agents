import Mathlib

/-!
# The elementary implication in the eventual A372457 theorem

Author: Aiden Sidny (@s1dny), with Codex.
The analytic estimate from Bugeaud–Evertse–Győry is the explicit hypothesis
`SPartBound`. The accompanying README shows how the published result implies
this hypothesis. The two Hensel lemmas below are from @ordinarybob in
https://github.com/lefttosolve2/open-math-agents/pull/138542.
-/

namespace PrimeMinima

theorem lifting_step {prime seed correction modulus root : ℕ} (pos : 0 < prime) (short : root < modulus)
    (residue : root ≡ seed [MOD prime]) (divides : modulus ∣ root ^ 2 + root + 1) (factor : prime ∣ modulus)
    (inverse : prime ∣ 1 + correction * (2 * seed + 1)) :
    let digit := correction * ((root ^ 2 + root + 1) / modulus) % prime
    let next := root + modulus * digit
    next < modulus * prime ∧ next ≡ seed [MOD prime] ∧ modulus * prime ∣ next ^ 2 + next + 1 := by
  let quotient := (root ^ 2 + root + 1) / modulus
  let digit := correction * quotient % prime
  have exactQuot : root ^ 2 + root + 1 = modulus * quotient := (Nat.mul_div_cancel' divides).symm
  have dz : prime ∣ modulus * digit := dvd_mul_of_dvd_left factor _
  have dz' : prime ∣ modulus * digit ^ 2 := dvd_mul_of_dvd_left factor _
  have dm : digit ≡ correction * quotient [MOD prime] := Nat.mod_modEq _ _
  have rm : 2 * root + 1 ≡ 2 * seed + 1 [MOD prime] := (Nat.ModEq.rfl.mul residue).add Nat.ModEq.rfl
  have multiple : prime ∣ quotient + correction * quotient * (2 * seed + 1) := by
    rw [show quotient + correction * quotient * (2 * seed + 1) = (1 + correction * (2 * seed + 1)) * quotient by ring]
    exact dvd_mul_of_dvd_left inverse quotient
  have core : prime ∣ quotient + digit * (2 * root + 1) := Nat.modEq_zero_iff_dvd.mp
    ((Nat.ModEq.rfl.add (dm.mul rm)).trans (Nat.modEq_zero_iff_dvd.mpr multiple))
  have larger := dvd_add core dz'
  have shortDigit : digit + 1 ≤ prime := Nat.mod_lt _ pos
  change root + modulus * digit < modulus * prime ∧ root + modulus * digit ≡ seed [MOD prime] ∧
    modulus * prime ∣ (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1
  refine ⟨?_, ?_, ?_⟩
  · calc
      root + modulus * digit < modulus + modulus * digit := Nat.add_lt_add_right short _
      _ = modulus * (digit + 1) := by ring
      _ ≤ modulus * prime := Nat.mul_le_mul_left _ shortDigit
  · simpa using residue.add (Nat.modEq_zero_iff_dvd.mpr dz)
  · rw [show (root + modulus * digit) ^ 2 + (root + modulus * digit) + 1 = modulus * (quotient + digit * (2 * root + 1) + modulus * digit ^ 2) by
      calc
        _ = (root ^ 2 + root + 1) + modulus * (digit * (2 * root + 1) + modulus * digit ^ 2) := by ring
        _ = _ := by rw [exactQuot]; ring]
    exact Nat.mul_dvd_mul_left _ larger

theorem roots_exist {prime seed correction : ℕ} (pos : 0 < prime) (small : seed < prime)
    (initial : prime ∣ seed ^ 2 + seed + 1) (inverse : prime ∣ 1 + correction * (2 * seed + 1)) (index : ℕ) :
    ∃ root < prime ^ (index + 1), root ≡ seed [MOD prime] ∧ prime ^ (index + 1) ∣ root ^ 2 + root + 1 := by
  induction index with
  | zero => exact ⟨seed, by simpa using small, Nat.ModEq.rfl, by simpa using initial⟩
  | succ index ih =>
    obtain ⟨root, short, residue, divides⟩ := ih
    have next := lifting_step pos short residue divides (dvd_pow_self prime (by omega)) inverse
    rw [pow_succ prime (index + 1)]
    exact ⟨_, next⟩


def f (x : ℕ) := x^2+x+1

/-- Taking the fifth power of the published S-part estimate with δ=1/5. -/
def SPartBound := ∃ C : ℕ, ∀ p k n : ℕ, p.Prime → 13 ≤ p → p ≤ 49 →
  p^n ∣ f k → (p^n)^5 ≤ C*(k+1)^6

lemma eventual_seven (est : SPartBound) :
    ∃ N : ℕ, ∀ n k : ℕ, N ≤ n →
    IsLeast {x : ℕ | ∃ p : ℕ, p.Prime ∧ p^n ∣ f x} k →
    ∀ p : ℕ, p.Prime → p^n ∣ f k → p=7 := by
  obtain ⟨C, bound⟩ := est
  refine ⟨C+2, ?_⟩
  intro n k hn hleast p hp hdiv
  have hn2 : 2 ≤ n := by omega
  have h7 : ∃ x < 7^n, 7^n ∣ f x := by
    obtain ⟨x,hx,_,hx7⟩ := roots_exist (prime:=7) (seed:=2) (correction:=4)
      (by decide) (by decide) (by decide) (by decide) (n-1)
    rw [Nat.sub_add_cancel (by omega)] at hx hx7
    exact ⟨x,hx,hx7⟩
  obtain ⟨x,hx,hx7⟩ := h7
  have hkle := hleast.2 (show x ∈ _ from ⟨7,by decide,hx7⟩)
  have hks : k+1 ≤ 7^n := by omega
  have hf : f k ≤ (k+1)^2 := by unfold f; nlinarith
  have hpow : p^n ≤ 49^n := calc
    _ ≤ f k := Nat.le_of_dvd (by unfold f; positivity) hdiv
    _ ≤ (k+1)^2 := hf
    _ ≤ (7^n)^2 := Nat.pow_le_pow_left hks 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm n 2, pow_mul]; rfl
  have h49 : p ≤ 49 := (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp hpow
  by_contra h7p
  have hp13 : 13 ≤ p := by
    by_contra! hl
    have h2 : p^2 ∣ f k := (pow_dvd_pow p hn2).trans hdiv
    have hm : (f (k % (p^2))) % (p^2) = 0 := by
      rw [← Nat.dvd_iff_mod_eq_zero]
      exact (by simpa only [f,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,Nat.mod_mod] using h2)
    have hs : ∀ (p : Fin 13) (_ : p.val.Prime) (_ : p.val ≠ 7) (r : Fin (p.val^2)),
        f r.val % (p.val^2) ≠ 0 := by decide +kernel
    exact hs ⟨p,hl⟩ hp h7p ⟨_,Nat.mod_lt k (pow_pos hp.pos _)⟩ hm
  have he := bound p k n hp hp13 h49 hdiv
  have hc : C < 2^n := lt_of_lt_of_le (by omega : C<n) (Nat.le_of_lt (Nat.lt_two_pow_self : n < 2^n))
  have hscale : 2*7^6 ≤ p^5 := (by decide : 2*7^6 ≤ 13^5).trans (Nat.pow_le_pow_left hp13 5)
  have hbig : (2^n)*(7^n)^6 ≤ (p^n)^5 := by
    calc
      _ = (2*7^6)^n := by rw [mul_pow]; congr 1; rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ (p^5)^n := Nat.pow_le_pow_left hscale n
      _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have hsmall : C*(k+1)^6 < (2^n)*(7^n)^6 :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hks 6))
      (Nat.mul_lt_mul_of_pos_right hc (by positivity))
  exact (not_lt_of_ge (hbig.trans he)) hsmall

#print axioms eventual_seven

end PrimeMinima
