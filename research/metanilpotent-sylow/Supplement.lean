import Mathlib.GroupTheory.Nilpotent

namespace SylowSynchronization

open Subgroup

/-- A finite group surjecting onto a nilpotent group has a nilpotent subgroup
surjecting onto the same group. Applied to the quotient map, this gives a
nilpotent supplement even for a nonsplit extension. -/
theorem exists_nilpotent_supplement {G Q : Type*} [Group G] [Group Q]
    [Finite G] [Finite Q] [Group.IsNilpotent Q]
    (f : G →* Q) (hf : Function.Surjective f) :
    ∃ K : Subgroup G, K.map f = ⊤ ∧ Group.IsNilpotent K := by
  classical
  obtain ⟨K, hK⟩ := exists_minimal_of_wellFoundedLT
    (fun L : Subgroup G => L.map f = ⊤) ⟨⊤, f.range_eq_map ▸ MonoidHom.range_eq_top.mpr hf⟩
  refine ⟨K, hK.1, ((Group.isNilpotent_of_finite_tfae (G := K)).out 0 2).mpr ?_⟩
  intro M hM
  let π := f.comp K.subtype
  have surj : Function.Surjective π := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, range_subtype]
    exact hK.1
  have proper : M.map π ≠ ⊤ := by
    intro hm
    have hle := hK.2 (y := M.map K.subtype) (by simpa [map_map] using hm)
      ((M.map_le_range _).trans_eq K.range_subtype)
    exact hM.1 (by
      apply eq_top_iff.mpr
      intro x _
      obtain ⟨y, hy, heq⟩ := hle x.property
      exact Subtype.coe_injective heq ▸ hy)
  obtain ⟨U, hU, hMU⟩ := (eq_top_or_exists_le_coatom (M.map π)).resolve_left proper
  have allNormal : ∀ V : Subgroup Q, IsCoatom V → V.Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := Q)).out 0 2).mp (inferInstance : Group.IsNilpotent Q)
  have := allNormal U hU
  have hc := Subgroup.isCoatom_comap_of_surjective surj hU
  have heq : M = U.comap π := by
    by_contra hn
    exact hc.1 (hM.2 _ (lt_of_le_of_ne (map_le_iff_le_comap.mp hMU) hn))
  rw [heq]
  infer_instance

end SylowSynchronization
