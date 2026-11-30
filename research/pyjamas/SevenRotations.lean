import FormalConjectures.GreensOpenProblems.«41»

/-! An explicit seven-direction pyjama cover from the two rhombi of the Moser spindle. -/

-- Credit: @s1dny
namespace SevenRotations

open Complex Green41 Set
open scoped Pointwise

private def Near (x : ℝ) := ∃ k : ℤ, |x - k| ≤ 2 / 7

private lemma gap {x : ℝ} (hx : ¬ Near x) :
    2 / 7 < x - ⌊x⌋ ∧ x - ⌊x⌋ < 5 / 7 := by
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  constructor
  · by_contra! h
    exact hx ⟨⌊x⌋, abs_le.mpr ⟨by linarith, h⟩⟩
  · by_contra! h
    apply hx
    refine ⟨⌊x⌋ + 1, abs_le.mpr ?_⟩
    push_cast
    constructor <;> linarith

private lemma rhombus {x y : ℝ} (hx : ¬ Near x) (hy : ¬ Near y) (hd : ¬ Near (x-y)) :
    ∃ k : ℤ, |(x+y) - k| ≤ 1 / 7 := by
  obtain ⟨hx₁, hx₂⟩ := gap hx
  obtain ⟨hy₁, hy₂⟩ := gap hy
  have h : ¬ |(x-y) - ((⌊x⌋:ℝ) - ⌊y⌋)| ≤ 2/7 := by
    intro h
    exact hd ⟨⌊x⌋-⌊y⌋, by simpa using h⟩
  rw [abs_le, not_and_or, not_le, not_le] at h
  refine ⟨⌊x⌋ + ⌊y⌋ + 1, abs_le.mpr ?_⟩
  push_cast
  rcases h with h|h <;> constructor <;> linarith

private lemma seven (a b c d : ℝ) :
    Near a ∨ Near b ∨ Near (a-b) ∨ Near c ∨ Near d ∨ Near (c-d) ∨
    Near ((a+b)-(c+d)) := by
  by_contra! h
  obtain ⟨ha,hb,hab,hc,hd,hcd,hend⟩ := h
  obtain ⟨k,hk⟩ := rhombus ha hb hab
  obtain ⟨l,hl⟩ := rhombus hc hd hcd
  apply hend
  refine ⟨k-l, abs_le.mpr ?_⟩
  push_cast
  rw [abs_le] at hk hl
  constructor <;> linarith [hk.1,hk.2,hl.1,hl.2]

private lemma unit_of_parts (z : ℂ) (hz : z.re ^ 2 + z.im ^ 2 = 1) : ‖z‖ = 1 := by
  have h := Complex.sq_norm z
  rw [Complex.normSq_apply] at h
  nlinarith [norm_nonneg z]

private lemma directions : ∃ a b c d : ℂ,
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖a-b‖ = 1 ∧ ‖c‖ = 1 ∧ ‖d‖ = 1 ∧ ‖c-d‖ = 1 ∧
    ‖(a+b)-(c+d)‖ = 1 := by
  let a : ℂ := ⟨Real.sqrt 3 / 2, 1/2⟩
  let b : ℂ := ⟨Real.sqrt 3 / 2, -(1/2)⟩
  let w : ℂ := ⟨5/6, Real.sqrt 11 / 6⟩
  have h₃ := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h₁₁ := Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)
  have ha : ‖a‖ = 1 := unit_of_parts _ (by dsimp [a]; nlinarith)
  have hb : ‖b‖ = 1 := unit_of_parts _ (by dsimp [b]; nlinarith)
  have hw : ‖w‖ = 1 := unit_of_parts _ (by dsimp [w]; nlinarith)
  have hab : ‖a-b‖ = 1 := unit_of_parts _ (by dsimp [a,b]; ring)
  refine ⟨a,b,w*a,w*b,ha,hb,hab,by simp [hw,ha],by simp [hw,hb],?_,?_⟩
  · rw [← mul_sub, norm_mul, hw, hab, one_mul]
  · apply unit_of_parts
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, a,b,w]
    calc
      _ = (Real.sqrt 3)^2 * (1 + (Real.sqrt 11)^2) / 36 := by ring
      _ = 1 := by rw [h₃,h₁₁]; norm_num

private lemma as_rotation {v z : ℂ} (hv : ‖v‖ = 1) (hz : Near (v*z).re) :
    z ∈ exp (↑(-arg v) * I) • pyjamaSet (2/7) := by
  refine ⟨v*z, hz, ?_⟩
  have he := norm_mul_exp_arg_mul_I v
  rw [hv] at he
  simp only [ofReal_one, one_mul] at he
  change exp _ * (v*z) = z
  rw [ofReal_neg, neg_mul, exp_neg, he, ← mul_assoc, inv_mul_cancel₀ (by intro h; simp [h] at hv), one_mul]

/-- Seven rotated pyjama stripes of half-width 2/7 cover the plane. -/
theorem seven_rotations : minCopies (2/7) ≤ 7 := by
  classical
  obtain ⟨a,b,c,d,ha,hb,hab,hc,hd,hcd,he⟩ := directions
  let vs : Finset ℂ := {a,b,a-b,c,d,c-d,(a+b)-(c+d)}
  let angles := vs.image (fun v => -arg v)
  have hcard : angles.card ≤ 7 := by
    refine Finset.card_image_le.trans ?_
    dsimp [vs]
    grind [Finset.card_insert_le, Finset.card_singleton]
  refine (Nat.sInf_le (s := coveringCopies (2/7)) (m := angles.card) ?_).trans hcard
  refine ⟨angles,rfl,eq_univ_of_forall fun z => ?_⟩
  have mem (v : ℂ) (hm : v ∈ vs) (hu : ‖v‖ = 1) (hn : Near (v*z).re) :
      z ∈ ⋃ θ ∈ angles, exp (↑θ * I) • pyjamaSet (2/7) :=
    mem_iUnion₂.mpr ⟨-arg v, Finset.mem_image_of_mem _ hm, as_rotation hu hn⟩
  have h := seven (a*z).re (b*z).re (c*z).re (d*z).re
  rcases h with h|h|h|h|h|h|h
  all_goals first
    | exact mem a (by simp [vs]) ha h
    | exact mem b (by simp [vs]) hb h
    | exact mem (a-b) (by simp [vs]) hab (by simpa [sub_mul] using h)
    | exact mem c (by simp [vs]) hc h
    | exact mem d (by simp [vs]) hd h
    | exact mem (c-d) (by simp [vs]) hcd (by simpa [sub_mul] using h)
    | exact mem _ (by simp [vs]) he (by simpa [add_mul,sub_mul] using h)

end SevenRotations
