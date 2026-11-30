import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.Algebra.Group.Units.Equiv

/-! The affine step in the central-layer induction. The two types of points
represent the conjugated source fiber and the prescribed target fiber. -/
namespace SylowSynchronization
open Affine

variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]

/-- An affine action of a group of invertible order has a fixed point.
The multiplication law alone suffices for the centroid construction. -/
theorem affine_fixed_point {H X : Type*} [Group H] [Fintype H] [AffineSpace E X]
    (A : H → X →ᵃ[k] X) (mul : ∀ g h x, A g (A h x) = A (g * h) x)
    (order : (Fintype.card H : k) ≠ 0) : ∃ o, ∀ h, A h o = o := by
  classical
  obtain ⟨x⟩ := (inferInstance : AffineSpace E X).nonempty
  let orbit : H → X := fun h => A h x
  refine ⟨Finset.univ.centroid k orbit, fun h => ?_⟩
  have weights := (Finset.univ : Finset H).sum_centroidWeights_eq_one_of_cast_card_ne_zero
    (k := k) (by simpa using order)
  rw [Finset.centroid_def, Finset.map_affineCombination _ _ _ weights]
  change Finset.univ.centroid k ((A h) ∘ orbit) = Finset.univ.centroid k orbit
  have reindex : (A h) ∘ orbit = orbit ∘ (Equiv.mulLeft h) := funext (fun g => mul h g x)
  rw [reindex]
  simpa using (Finset.univ.centroid_map k (Equiv.mulLeft h).toEmbedding orbit).symm

/-- Translated stabilizer domination passes from a common vector space
to pairs of affine fibers with the same linear part for each group. -/
theorem synchronize_fibers {ι : Type*} {H X Y : ι → Type*}
    [∀ i, Group (H i)] [∀ i, Fintype (H i)]
    [∀ i, AffineSpace E (X i)] [∀ i, AffineSpace E (Y i)]
    (A : ∀ i, H i → X i →ᵃ[k] X i) (B : ∀ i, H i → Y i →ᵃ[k] Y i)
    (mulA : ∀ i g h x, A i g (A i h x) = A i (g * h) x)
    (mulB : ∀ i g h y, B i g (B i h y) = B i (g * h) y)
    (order : ∀ i, (Fintype.card (H i) : k) ≠ 0)
    (same : ∀ i h, (B i h).linear = (A i h).linear)
    (linearSync : ∀ a b : ι → E, ∃ z : E, ∀ i h,
      (A i h).linear (z + a i) = z + a i → (A i h).linear (b i) = b i)
    (t : ∀ i, X i) (w : ∀ i, Y i) :
    ∃ z : E, ∀ i h, A i h (z +ᵥ t i) = z +ᵥ t i → B i h (w i) = w i := by
  classical
  choose o ho using fun i => affine_fixed_point (A i) (mulA i) (order i)
  choose u hu using fun i => affine_fixed_point (B i) (mulB i) (order i)
  obtain ⟨z, hz⟩ := linearSync (fun i => t i -ᵥ o i) (fun i => w i -ᵥ u i)
  refine ⟨z, fun i h hf => ?_⟩
  have hs := (A i h).linearMap_vsub (z +ᵥ t i) (o i)
  rw [hf, ho i h, vadd_vsub_assoc] at hs
  have ht := (B i h).linearMap_vsub (w i) (u i)
  rw [same, hz i h hs, hu] at ht
  exact (vsub_left_injective (u i) ht).symm

end SylowSynchronization
