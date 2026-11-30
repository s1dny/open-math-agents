import Mathlib

/-!
Quantitative estimates for the angular deficit of holomorphic functions, and
the integer exponents used to construct the endpoint witnesses.
-/

open MeasureTheory
open scoped ENNReal

namespace BergmanAngularGap

/-- The absolute value of the real part of a square is the difference
between the squared lengths used in the angular Cauchy–Schwarz bound. -/
theorem square_defect (z : ℂ) :
    |(z ^ 2).re| = |‖z‖ ^ 2 - (Real.sqrt 2 * |z.re|) ^ 2| := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hz := Complex.sq_norm_sub_sq_re z
  rw [pow_two, Complex.mul_re, mul_pow, sq_abs, hs]
  rw [← abs_neg (z.re * z.re - z.im * z.im)]
  congr 1
  nlinarith

private theorem pointwise_upper (a b t : ℝ) :
    2 * t * |a ^ 2 - b ^ 2| ≤
      (a ^ 2 + b ^ 2 - 2 * (a*b)) + (2*t^2) * (a^2 + b^2) := by
  rcases le_total (a^2) (b^2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [sq_nonneg ((a-b) + t*(a+b)), sq_nonneg (t*(a-b))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [sq_nonneg ((a-b) - t*(a+b)), sq_nonneg (t*(a-b))]

private theorem pointwise_lower (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ 2 + b ^ 2 - 2 * (a*b) ≤ |a^2-b^2| := by
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb)])]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb)])]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr h)]

/-- For two nonnegative real functions of equal energy, bound their angular
deficit above and below in terms of the difference of their squared lengths. -/
theorem integral_deficit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (ha₀ : ∀ x, 0 ≤ a x) (hb₀ : ∀ x, 0 ≤ b x)
    (hE : (∫ x, b x ^ 2 ∂μ) = ∫ x, a x ^ 2 ∂μ) (t : ℝ) :
    let E := ∫ x, a x ^ 2 ∂μ
    let B := ∫ x, a x * b x ∂μ
    let L := ∫ x, |a x ^ 2 - b x ^ 2| ∂μ
    2 * (E - B) ≤ L ∧ 2*t*L ≤ 2*(E-B) + 4*t^2*E := by
  dsimp only
  have hab : Integrable (fun x => a x * b x) μ :=
    memLp_one_iff_integrable.mp (hb.mul' ha)
  have hs : Integrable (fun x => a x^2+b x^2) μ := ha.integrable_sq.add hb.integrable_sq
  have hd : Integrable (fun x => a x^2+b x^2-2*(a x*b x)) μ := hs.sub (hab.const_mul 2)
  have hL : Integrable (fun x => |a x^2-b x^2|) μ := (ha.integrable_sq.sub hb.integrable_sq).abs
  have heval : (∫ x, a x^2 + b x^2 - 2*(a x*b x) ∂μ) =
      2*((∫ x, a x^2 ∂μ) - (∫ x, a x*b x ∂μ)) := by
    rw [integral_sub hs (hab.const_mul 2), integral_add ha.integrable_sq hb.integrable_sq,
      integral_const_mul, hE]
    ring
  constructor
  · rw [← heval]
    exact integral_mono hd hL fun x => pointwise_lower _ _ (ha₀ x) (hb₀ x)
  · have h := integral_mono (hL.const_mul (2*t)) (hd.add (hs.const_mul (2*t^2)))
      (fun x => pointwise_upper (a x) (b x) t)
    change (∫ x, (2*t)*|a x ^ 2 - b x ^ 2| ∂μ) ≤
      ∫ x, (a x ^ 2 + b x ^ 2 - 2*(a x*b x)) + (2*t^2)*(a x^2 + b x^2) ∂μ at h
    rw [integral_add hd (hs.const_mul (2*t^2)), heval, integral_const_mul,
      integral_const_mul, integral_add ha.integrable_sq hb.integrable_sq, hE] at h
    linarith

/-- Failure of a reverse moment estimate supplies integer powers whose
weighted radial distributions concentrate arbitrarily close to the circle. -/
theorem flat_integer_moments {w : ℝ → ℝ} (hw : AntitoneOn w (Set.Ici 1))
    (hflat : ¬ ∃ K > (1 : ℝ), ∃ C > (1 : ℝ),
      ∀ x ≥ (1 : ℝ), C * w (K*x) ≤ w x)
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ n : ℕ, 0 < n ∧ (1-δ)*w (2*(n:ℝ)+1) < w (4*(n:ℝ)+1) := by
  have hc : 1 < 1/(1-δ) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hx : ¬ ∀ x ≥ (1 : ℝ), (1/(1-δ))*w (8*x) ≤ w x :=
    fun h => hflat ⟨8, by norm_num, _, hc, h⟩
  push Not at hx
  obtain ⟨x, hx, hbad⟩ := hx
  let n := ⌈x/2⌉₊
  have hlo : x/2 ≤ (n:ℝ) := Nat.le_ceil _
  have hhi : (n:ℝ) < x/2+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨n, Nat.one_le_ceil_iff.mpr (by linarith), ?_⟩
  have h₁ := hw (show x ∈ Set.Ici (1:ℝ) from hx)
    (show 2*(n:ℝ)+1 ∈ Set.Ici 1 by simpa only [Set.mem_Ici] using (show (1:ℝ) ≤ _ by linarith)) (by linarith)
  have h₂ := hw (show 4*(n:ℝ)+1 ∈ Set.Ici (1:ℝ) by simpa only [Set.mem_Ici] using (show (1:ℝ) ≤ _ by linarith))
    (show 8*x ∈ Set.Ici 1 by simpa only [Set.mem_Ici] using (show (1:ℝ) ≤ _ by linarith)) (by linarith)
  have hbad' : w x < w (8*x) / (1-δ) := by simpa only [one_div_mul_eq_div] using hbad
  have h₃ := (lt_div_iff₀ (by linarith : (0:ℝ) < 1-δ)).mp hbad'
  nlinarith [mul_le_mul_of_nonneg_left h₁ (by linarith : (0:ℝ) ≤ 1-δ)]

/-- Functions whose squares are single Herglotz kernels without their constant term. -/
noncomputable def witness (n : ℕ) (t : ℝ) (z : ℂ) : ℂ :=
  z^n / Complex.sqrt (1 - (t:ℂ)*z^(2*n))

theorem witness_zero {n : ℕ} (hn : 0 < n) (t : ℝ) : witness n t 0 = 0 := by
  simp [witness, zero_pow hn.ne']

private theorem sqrt_sq (z : ℂ) : z.sqrt^2 = z := by
  simpa [Complex.sqrt] using Complex.cpow_ofNat_inv_pow z 2

theorem witness_sq (n : ℕ) (t : ℝ) (z : ℂ) :
    (witness n t z)^2 = z^(2*n)/(1-(t:ℂ)*z^(2*n)) := by
  rw [witness, div_pow, sqrt_sq, ← pow_mul, Nat.mul_comm n 2]

theorem differentiableOn_witness (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    DifferentiableOn ℂ (witness n t) (Metric.ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hpow : ‖z‖^(2*n) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz'.le
  have hsmall : ‖(t:ℂ)*z^(2*n)‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    nlinarith [mul_le_mul_of_nonneg_left hpow ht]
  have hs : 1-(t:ℂ)*z^(2*n) ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm ((t:ℂ)*z^(2*n))]
  have hden : Complex.sqrt (1-(t:ℂ)*z^(2*n)) ≠ 0 := by
    intro h
    have he := sqrt_sq (1-(t:ℂ)*z^(2*n))
    rw [h, zero_pow (by decide : 2 ≠ 0)] at he
    exact Complex.zero_notMem_slitPlane (he.symm ▸ hs)
  have hd : DifferentiableAt ℂ (fun x : ℂ => 1 - (t:ℂ)*x^(2*n)) z := by fun_prop
  have hroot : DifferentiableAt ℂ (fun x : ℂ => Complex.sqrt (1-(t:ℂ)*x^(2*n))) z :=
    by
      exact DifferentiableAt.comp (g := Complex.sqrt) z (Complex.differentiableAt_sqrt hs) hd
  exact ((differentiableAt_id.pow n).div hroot hden).differentiableWithinAt

/-- A pointwise lower bound on the real part suffices because the real part
of the analytic square has circular mean zero. -/
theorem witness_real_lower {t : ℝ} {z : ℂ} (ht : 0 ≤ t) (hsmall : t*‖z‖ < 1) :
    -‖z‖ ≤ (z/(1-(t:ℂ)*z)).re := by
  have hn := norm_nonneg z
  have hx := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hunit : 0 < 1+t*‖z‖ := by positivity
  have hne : 1-(t:ℂ)*z ≠ 0 := by
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at he
    linarith
  have hden := Complex.normSq_pos.mpr hne
  have hnorm := Complex.sq_norm_sub_sq_re z
  have hnume :
      (z/(1-(t:ℂ)*z)).re = (z.re-t*‖z‖^2)/Complex.normSq (1-(t:ℂ)*z) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im,
      Complex.mul_im, add_zero, zero_sub]
    linear_combination t*hnorm
  have hden' : Complex.normSq (1-(t:ℂ)*z) = 1-2*t*z.re+t^2*‖z‖^2 := by
    rw [Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal, ← Complex.sq_norm]
    simp [Complex.mul_re, ← Complex.sq_norm]
    ring
  rw [hnume]
  calc
    -‖z‖ ≤ -‖z‖/(1+t*‖z‖) := (le_div_iff₀ hunit).mpr (by nlinarith [mul_nonneg ht (sq_nonneg ‖z‖)])
    _ ≤ _ := by
      apply (div_le_div_iff₀ hunit hden).mpr
      rw [hden']
      nlinarith [mul_nonneg (sub_nonneg.mpr hsmall.le) (show 0 ≤ z.re+‖z‖ by linarith)]

/-- Metrically normalized circle means preserve the center value of analytic squares. -/
theorem circle_mean_re_sq {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (h₀ : h 0 = 0) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Real.circleAverage (fun z => ((h z)^2).re) 0 r = 0 := by
  have hs : Metric.closedBall (0:ℂ) r ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball hr₁
  have hi : CircleIntegrable (fun z => (h z)^2) 0 r :=
    ContinuousOn.circleIntegrable hr ((hh.pow 2).continuousOn.mono (Metric.sphere_subset_closedBall.trans hs))
  have hval : Real.circleAverage (fun z => (h z)^2) 0 r = (h 0)^2 :=
    ((hh.pow 2).diffContOnCl_ball (by simpa only [abs_of_nonneg hr] using hs)).circleAverage
  calc Real.circleAverage (fun z => ((h z)^2).re) 0 r
      = (Real.circleAverage (fun z => (h z)^2) 0 r).re :=
        Complex.reCLM.circleAverage_comp_comm hi
    _ = 0 := by simp [hval, h₀]

end BergmanAngularGap
#print axioms BergmanAngularGap.integral_deficit
#print axioms BergmanAngularGap.flat_integer_moments
#print axioms BergmanAngularGap.witness_sq
#print axioms BergmanAngularGap.differentiableOn_witness
#print axioms BergmanAngularGap.witness_real_lower
#print axioms BergmanAngularGap.circle_mean_re_sq
#print axioms BergmanAngularGap.square_defect
#print axioms BergmanAngularGap.witness_zero
