import Mathlib.GroupTheory.Nilpotent

namespace SylowSynchronization

open Subgroup

/-- The convention for conjugation used by Lisi and Sabatini. -/
def intersection {G : Type*} [Group G] (P : Subgroup G) (x : G) : Subgroup G :=
  P ⊓ P.map (MulAut.conj x⁻¹).toMonoidHom

/-- Equation (3), after removing the Sylow-prime component of the conjugator. -/
theorem mem_intersection_iff {G : Type*} [Group G] (P N : Subgroup G) [N.Normal]
    (hd : Disjoint P N) {x b : G} (hx : x ∈ N) :
    b ∈ intersection P x ↔ b ∈ P ∧ Commute b x := by
  have fix_iff (c : G) : (MulAut.conj x⁻¹) c = c ↔ Commute c x := by
    simp [mul_assoc, inv_mul_eq_iff_eq_mul, commute_iff_eq]
  constructor
  · rintro ⟨hb, c, hc, he⟩
    change (MulAut.conj x⁻¹) c = b at he
    let π := QuotientGroup.mk' N
    have hπ : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    have hbc : b = c := by
      apply mul_inv_eq_one.mp
      apply (show P ⊓ N ≤ ⊥ from disjoint_iff_inf_le.mp hd)
      refine ⟨P.mul_mem hb (P.inv_mem hc), (QuotientGroup.eq_one_iff _).mp ?_⟩
      change π (b * c⁻¹) = 1
      rw [← he]
      simp [hπ]
    exact ⟨hb, (fix_iff b).mp (hbc ▸ he)⟩
  · rintro ⟨hb, hc⟩
    exact ⟨hb, b, hb, (fix_iff b).mpr hc⟩

/-- A predicate spelling out the manuscript's theorem, including the
quantifier over the chosen kernel and independent prescribed witnesses. -/
def PrescribedIntersections (G : Type*) [Group G] [Finite G] : Prop :=
  ∀ (F : Subgroup G) [F.Normal] [Group.IsNilpotent F] [Group.IsNilpotent (G ⧸ F)]
    (n : ℕ) (p : Fin n → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
    ∀ (P : (i : Fin n) → Sylow (p i) G) (g : Fin n → G),
    ∃ x ∈ F, ∀ i, intersection (P i).toSubgroup x ≤ intersection (P i).toSubgroup (g i)

/-- For a specified metanilpotent presentation, the prescribed-containment
statement implies Conjecture A with the same kernel constraint. -/
theorem minimal_of_prescribed {G : Type*} [Group G] [Finite G]
    (h : PrescribedIntersections G) (F : Subgroup G) [F.Normal]
    [Group.IsNilpotent F] [Group.IsNilpotent (G ⧸ F)]
    (n : ℕ) (p : Fin n → ℕ) (inj : Function.Injective p) (prime : ∀ i, (p i).Prime)
    (P : (i : Fin n) → Sylow (p i) G) :
    ∃ x ∈ F, ∀ i g, ¬ intersection (P i).toSubgroup g < intersection (P i).toSubgroup x := by
  classical
  have minimal (i : Fin n) := exists_minimalFor_of_wellFoundedLT
    (fun _ : G => True) (intersection (P i).toSubgroup) ⟨1, trivial⟩
  choose g hg using minimal
  obtain ⟨x, hx, hdom⟩ := h F n p inj prime P g
  refine ⟨x, hx, fun i y hy => ?_⟩
  exact (hy.trans_le (hdom i)).not_ge ((hg i).2 trivial (hy.le.trans (hdom i)))

end SylowSynchronization
