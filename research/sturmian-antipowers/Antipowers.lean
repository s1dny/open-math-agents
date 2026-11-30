import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace MechanicalAntipowers

/-- Floor increments of the rotation with slope a, starting at phase x. -/
noncomputable def block (a x : ℝ) (L : ℕ) (j : Fin L) : ℤ :=
  ⌊x + (j.val + 1 : ℕ) * a⌋ - ⌊x + (j.val : ℝ) * a⌋

theorem grid_residue (r : ℚ) (m : ℤ) :
    ∃ j : ℕ, j < r.den ∧ ∃ z : ℤ, (j : ℤ) * r.num = m + z * r.den := by
  have cop : IsCoprime r.num (r.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs]
    simpa using r.reduced
  obtain ⟨u,v,h⟩ := cop
  let b := m*u % r.den
  have hd : (0 : ℤ) < r.den := by exact_mod_cast r.pos
  have hb : 0 ≤ b := Int.emod_nonneg _ hd.ne'
  refine ⟨b.toNat, ?_, -m*v - (m*u / r.den)*r.num, ?_⟩
  · have := Int.emod_lt_of_pos (m*u) hd
    omega
  rw [Int.toNat_of_nonneg hb]
  have he := Int.emod_add_mul_ediv (m*u) (r.den : ℤ)
  change b + _ = _ at he
  linear_combination r.num * he + m * h

/-- At denominator q, a good reduced approximation gives an explicit covering radius. -/
theorem grid (a : ℝ) (r : ℚ)
    (good : |(r.den : ℝ) * a - r.num| ≤ 1 / r.den) (x : ℝ) :
    ∃ j : ℕ, j < r.den ∧ ∃ z : ℤ, |x + j*a - z| < 2 / r.den := by
  let m : ℤ := ⌊-x * r.den⌋
  obtain ⟨j,hj,z,hz⟩ := grid_residue r m
  refine ⟨j,hj,z,?_⟩
  have hq : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hj' : (j:ℝ) < r.den := by exact_mod_cast hj
  have hm := Int.floor_le (-x * r.den)
  have hm' := Int.lt_floor_add_one (-x * r.den)
  change (m : ℝ) ≤ _ at hm
  change _ < (m : ℝ) + 1 at hm'
  have hz' : (j:ℝ)*r.num = m + (z:ℝ)*r.den := by exact_mod_cast hz
  have err : |(j:ℝ)*((r.den:ℝ)*a-r.num)| < 1 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
    calc
      _ ≤ (j:ℝ) * (1 / r.den) := mul_le_mul_of_nonneg_left good (by positivity)
      _ < 1 := by rw [mul_one_div, div_lt_one hq]; exact hj'
  rw [lt_div_iff₀ hq, ← abs_of_pos hq, ← abs_mul, abs_lt]
  rw [abs_lt] at err
  constructor <;> nlinarith

theorem prefix_of_equal {a x y : ℝ} {L : ℕ} (he : block a x L = block a y L)
    {j : ℕ} (hj : j ≤ L) :
    ⌊y + j*a⌋ - ⌊x + j*a⌋ = ⌊y⌋ - ⌊x⌋ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := congrFun he ⟨j,by omega⟩
    change ⌊x + ((j+1:ℕ):ℝ)*a⌋ - ⌊x + j*a⌋ = ⌊y + ((j+1:ℕ):ℝ)*a⌋ - ⌊y + j*a⌋ at h
    have := ih (by omega)
    omega

/-- A positive phase displacement exposes both a crossed and an uncrossed cut. -/
theorem distinguish {a x d : ℝ} {r : ℚ} {L : ℕ} (hq : r.den ≤ L)
    (good : |(r.den : ℝ) * a - r.num| ≤ 1 / r.den)
    (lo : 2 / (r.den : ℝ) < d/2) (hi : d ≤ 1/2) :
    block a x L ≠ block a (x+d) L := by
  intro he
  obtain ⟨j,hj,z,hz⟩ := grid a r good (x+d/2)
  obtain ⟨i,hi',u,hu⟩ := grid a r good (x+d/2-1/2)
  rw [abs_lt] at hz hu
  have h₁ : ⌊x + j*a⌋ = z-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have h₂ : ⌊x+d+j*a⌋ = z := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  have h₃ : ⌊x + i*a⌋ = u := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  have h₄ : ⌊x+d+i*a⌋ = u := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  have hcross := prefix_of_equal he (j := j) (by omega)
  have hsame := prefix_of_equal he (j := i) (by omega)
  omega

theorem shift_block (a x : ℝ) (z : ℤ) (L : ℕ) :
    block a (x+z) L = block a x L := by
  funext j
  simp only [block, add_right_comm x (z:ℝ), Int.floor_add_intCast]
  omega

theorem distinguish_signed {a x d : ℝ} {r : ℚ} {L : ℕ} (hq : r.den ≤ L)
    (good : |(r.den : ℝ) * a - r.num| ≤ 1 / r.den)
    (lo : 2 / (r.den : ℝ) < |d|/2) (hi : |d| ≤ 1/2) :
    block a x L ≠ block a (x+d) L := by
  by_cases h : 0 ≤ d
  · rw [abs_of_nonneg h] at lo hi
    exact distinguish hq good lo hi
  · rw [abs_of_neg (lt_of_not_ge h)] at lo hi
    have hh := distinguish (x := x+d) hq good lo hi
    simpa only [add_neg_cancel_right] using Ne.symm hh

/-- A common linear block length works for every intercept. Here c is a
positive lower bound on q times the error |q a - p| for reduced p/q. -/
theorem bounded_type {a c : ℝ} (hc : 0 < c)
    (bad : ∀ r : ℚ, c ≤ r.den * |(r.den : ℝ)*a-r.num|) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∃ L : ℕ, 0 < L ∧ L ≤ C*k ∧
      ∀ (x : ℝ) (s : ℕ), 0 < s → s < k →
        block a x L ≠ block a (x + (s:ℝ)*L*a) L := by
  obtain ⟨t, ht⟩ := exists_nat_gt (4 / c)
  have htc : 4 < (t:ℝ)*c := (div_lt_iff₀ hc).mp ht
  have htpos : 0 < t := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at htc; linarith
  refine ⟨2*t*t, ?_⟩
  intro k hk
  let N := 2*t*k
  have hN : 0 < N := by dsimp [N]; positivity
  obtain ⟨r,hh,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le a hN
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hq' : (r.den:ℝ) ≤ N := by exact_mod_cast hq
  let e := (r.den:ℝ)*a-r.num
  have he : |e| ≤ 1 / ((N:ℝ)+1) := by
    rw [Rat.cast_def] at hh
    have heq : e = (a - r.num / (r.den:ℝ)) * r.den := by
      dsimp [e]
      field_simp
    rw [heq, abs_mul, abs_of_pos hd]
    calc
      _ ≤ (1 / (((N:ℝ)+1)*r.den)) * r.den := mul_le_mul_of_nonneg_right hh hd.le
      _ = _ := by field_simp
  have hg : |e| ≤ 1 / r.den := he.trans (one_div_le_one_div_of_le hd (by linarith))
  refine ⟨t*r.den, Nat.mul_pos htpos r.pos, ?_, ?_⟩
  · calc
      t*r.den ≤ t*N := Nat.mul_le_mul_left t hq
      _ = 2*t*t*k := by dsimp [N]; ring
  intro x s hs hsk
  let d := (s:ℝ)*t*e
  let z := (s:ℤ)*t*r.num
  have hde : |d| = (s:ℝ)*t*|e| := by
    dsimp [d]; rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)*t)]
  have hlo : 2 / (r.den:ℝ) < |d|/2 := by
    rw [div_lt_iff₀ hd, hde]
    have h1 := mul_le_mul_of_nonneg_left (bad r) (by positivity : (0:ℝ) ≤ t)
    have h2 := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ s by exact_mod_cast hs)
      (show 0 ≤ (t:ℝ)*|e| *r.den by positivity)
    change _ ≤ _ * (_ * |e|) at h1
    nlinarith only [htc,h1,h2]
  have hhi : |d| ≤ 1/2 := by
    rw [hde]
    have h1 := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (s:ℝ)*t)
    apply h1.trans
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hsk' : (s:ℝ) ≤ k := by exact_mod_cast hsk.le
    have hNeq : (N:ℝ) = 2*t*k := by simp [N]
    nlinarith [mul_le_mul_of_nonneg_right hsk' (by positivity : (0:ℝ) ≤ t)]
  have hlen : r.den ≤ t*r.den := by simpa using Nat.mul_le_mul_right r.den htpos
  have hdiff := distinguish_signed (x := x) hlen hg hlo hhi
  have heq : x + (s:ℝ)*(t*r.den:ℕ)*a = (x+d) + z := by
    dsimp [d,z,e]; push_cast; ring
  rw [heq, shift_block]
  exact hdiff

/-- The binary lower mechanical word of slope a and intercept b. -/
noncomputable def letter (a b : ℝ) (n : ℕ) : Bool :=
  decide (⌊b + ((n+1:ℕ):ℝ)*a⌋ - ⌊b + (n:ℝ)*a⌋ = 1)

theorem increment_binary {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (x : ℝ) :
    ⌊x+a⌋ - ⌊x⌋ = 0 ∨ ⌊x+a⌋ - ⌊x⌋ = 1 := by
  have h₁ := Int.floor_mono (show x ≤ x+a by linarith)
  have h₂ := Int.floor_mono (show x+a ≤ x+1 by linarith)
  rw [Int.floor_add_one] at h₂
  omega

theorem read_block (a b : ℝ) (n L : ℕ) (j : Fin L) :
    letter a b (n+j.val) = decide (block a (b+n*a) L j = 1) := by
  simp only [letter, block, Nat.cast_add, Nat.cast_one]
  congr 4 <;> ring

/-- Every starting position has k consecutive pairwise distinct binary blocks
of a common length at most C times k. The same length works for all starts. -/
theorem binary_antipowers {a c : ℝ} (ha : 0 < a) (ha' : a < 1) (hc : 0 < c)
    (bad : ∀ r : ℚ, c ≤ r.den * |(r.den : ℝ)*a-r.num|) :
    ∃ C : ℕ, ∀ k : ℕ, 0 < k → ∃ L : ℕ, 0 < L ∧ L ≤ C*k ∧
      ∀ (b : ℝ) (n : ℕ), Function.Injective
        (fun i : Fin k => fun j : Fin L => letter a b (n+i.val*L+j.val)) := by
  obtain ⟨C,hC⟩ := bounded_type hc bad
  refine ⟨C, ?_⟩
  intro k hk
  obtain ⟨L,hL,hbound,hsep⟩ := hC k hk
  refine ⟨L,hL,hbound,?_⟩
  intro b n i i' he
  wlog hij : i.val ≤ i'.val generalizing i i'
  · exact (this he.symm (by omega)).symm
  by_contra hne
  have hlt : i.val < i'.val := by
    by_contra! hh
    exact hne (Fin.ext (by omega))
  let x := b+(n+i.val*L:ℕ)*a
  let y := b+(n+i'.val*L:ℕ)*a
  have hxy : y = x + ((i'.val-i.val:ℕ):ℝ)*L*a := by
    dsimp [x,y]
    rw [Nat.cast_sub hij]
    push_cast; ring
  have hdiff : block a x L ≠ block a y L := by
    rw [hxy]
    apply hsep <;> omega
  apply hdiff
  funext j
  have h := congrFun he j
  change letter a b ((n+i.val*L)+j.val) = letter a b ((n+i'.val*L)+j.val) at h
  rw [read_block a b _ L j, read_block a b _ L j] at h
  have equiv : block a x L j = 1 ↔ block a y L j = 1 := by simpa [x,y] using h
  have bin (v : ℝ) : block a v L j = 0 ∨ block a v L j = 1 := by
    simpa only [block, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]
      using increment_binary ha.le ha'.le (v+j.val*a)
  have hx := bin x
  have hy := bin y
  omega


/-- The interval between two adjacent points of the denominator grid has one floor. -/
theorem grid_floor {q : ℕ} (hq : 0 < q) (m : ℤ) (v : ℝ)
    (lo : 0 ≤ q*v-m) (hi : q*v-m < 1) : ⌊v⌋ = m / q := by
  have hd : (0:ℤ) < q := by exact_mod_cast hq
  have hd' : (0:ℝ) < q := by exact_mod_cast hq
  have hrem := Int.emod_nonneg m hd.ne'
  have hrem' := Int.emod_lt_of_pos m hd
  have heq := Int.emod_add_mul_ediv m (q:ℤ)
  have h₁ : (m / q : ℤ)* (q:ℤ) ≤ m := by nlinarith
  have h₂ : m+1 ≤ ((m / q : ℤ)+1)*(q:ℤ) := by
    have : m % q + 1 ≤ (q:ℤ) := by omega
    nlinarith
  have h₁' : ((m / q : ℤ):ℝ)*q ≤ m := by exact_mod_cast h₁
  have h₂' : (m:ℝ)+1 ≤ (((m / q : ℤ):ℝ)+1)*q := by exact_mod_cast h₂
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (mul_le_mul_iff_left₀ hd').mp
    nlinarith only [lo,h₁']
  · apply (mul_lt_mul_iff_left₀ hd').mp
    nlinarith only [hi,h₂']

/-- Starting with an arbitrary phase, an arbitrarily long forward walk of
nonzero step e comes within |e| of an integer. -/
theorem hit_integer (x e : ℝ) (hne : e ≠ 0) :
    ∃ m : ℕ, ∃ z : ℤ, |x + m*e-z| ≤ |e| := by
  have pos (y h : ℝ) (hh : 0 < h) : ∃ m : ℕ, ∃ z : ℤ, |y+m*h-z| ≤ h := by
    let z := ⌈y⌉
    have hz : y ≤ (z:ℝ) := Int.le_ceil _
    let u := ((z:ℝ)-y)/h
    have hu : 0 ≤ u := div_nonneg (by linarith) hh.le
    have h₁ := Nat.floor_le hu
    have h₂ := Nat.lt_floor_add_one u
    change _ ≤ ((z:ℝ)-y)/h at h₁
    change ((z:ℝ)-y)/h < _ at h₂
    have hb := (le_div_iff₀ hh).mp h₁
    have hb' := (div_lt_iff₀ hh).mp h₂
    refine ⟨⌊u⌋₊,z,abs_le.mpr ⟨?_,?_⟩⟩ <;> nlinarith
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨m,z,hz⟩ := pos (-x) (-e) (by linarith)
    refine ⟨m,-z,?_⟩
    rw [Int.cast_neg, abs_of_neg h, ← abs_neg (_ + _ - _)]
    convert hz using 2; ring
  · simpa [abs_of_pos h] using pos x e h

/-- The phase condition does not depend on the candidate length. -/
theorem collision {a x : ℝ} (r : ℚ) (L : ℕ)
    (phase : |x*r.den-1/2| ≤ 1/8)
    (small : (L:ℝ)*|(r.den:ℝ)*a-r.num| < 1/8) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 8*r.den ∧
      block a x L = block a (x+(s:ℝ)*L*a) L := by
  have hd : (0:ℝ) < r.den := by exact_mod_cast r.pos
  obtain ⟨s,hs,hs',hr⟩ := Real.exists_nat_abs_mul_sub_round_le ((L:ℝ)*a)
    (n := 8*r.den) (by have := r.pos; omega)
  let z := round ((s:ℝ)*(L*a))
  let d := (s:ℝ)*(L*a)-z
  have hd' : |d| * r.den ≤ 1/8 := by
    change |d| ≤ _ at hr
    push_cast at hr
    have hh := (le_div_iff₀ (by positivity)).mp hr
    nlinarith [abs_nonneg d]
  have hdabs : |d * r.den| ≤ 1/8 := by rwa [abs_mul,abs_of_pos hd]
  rw [abs_le] at hdabs phase
  have floors (j : ℕ) (hj : j ≤ L) :
      ⌊x + j*a⌋ = ⌊x+d+j*a⌋ := by
    let m : ℤ := (j:ℤ)*r.num
    have hj' : (j:ℝ) ≤ L := by exact_mod_cast hj
    have hjerr : |(j:ℝ)*((r.den:ℝ)*a-r.num)| < 1/8 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg j)]
      exact (mul_le_mul_of_nonneg_right hj' (abs_nonneg _)).trans_lt small
    rw [abs_lt] at hjerr
    have hm : (m:ℝ) = (j:ℝ)*r.num := by simp [m]
    trans m / r.den
    · apply grid_floor r.pos <;> rw [hm] <;> nlinarith only [phase.1,phase.2,hdabs.1,hdabs.2,hjerr.1,hjerr.2]
    · symm
      apply grid_floor r.pos <;> rw [hm] <;> nlinarith only [phase.1,phase.2,hdabs.1,hdabs.2,hjerr.1,hjerr.2]
  refine ⟨s,hs,hs',?_⟩
  have he : x + (s:ℝ)*L*a = x+d+z := by dsimp [d]; ring
  rw [he, shift_block]
  funext j
  exact congrArg₂ (· - ·) (floors (j.val+1) j.isLt) (floors j.val j.isLt.le)

def LinearAntipowers (w : ℕ → Bool) : Prop :=
  ∃ C : ℕ, ∀ (k : ℕ), 0 < k → ∀ n : ℕ, ∃ L : ℕ, 0 < L ∧ L ≤ C*k ∧
    Function.Injective (fun i : Fin k => fun j : Fin L => w (n+i.val*L+j.val))

def BadlyApproximable (a : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ r : ℚ, c ≤ r.den * |(r.den : ℝ)*a-r.num|

theorem lower_classification {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hirr : Irrational a)
    (b : ℝ) : LinearAntipowers (letter a b) ↔ BadlyApproximable a := by
  constructor
  swap
  · rintro ⟨c,hc,hh⟩
    obtain ⟨C,hC⟩ := binary_antipowers ha ha' hc hh
    refine ⟨C,?_⟩
    intro k hk n
    obtain ⟨L,hL,hl,h⟩ := hC k hk
    exact ⟨L,hL,hl,h b n⟩
  rintro ⟨C,hC⟩
  let D : ℝ := (C:ℝ)+1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1/(72*D), by positivity, ?_⟩
  intro r
  by_contra! hsmall
  let e := (r.den:ℝ)*a-r.num
  have hd : (1:ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hdp : (0:ℝ) < r.den := by positivity
  have hne : e ≠ 0 := by
    intro he
    apply hirr.ne_rat r
    rw [Rat.cast_def, eq_div_iff hdp.ne']
    dsimp [e] at he
    linarith
  obtain ⟨m,z,hz⟩ := hit_integer (b-1/(2*r.den)) e hne
  let n := m*r.den
  let u := z+(m:ℤ)*r.num
  let x := b+(n:ℝ)*a-u
  have hnear : |(x-1/(2*r.den))*r.den| ≤ |e| *r.den := by
    rw [abs_mul,abs_of_pos hdp]
    apply mul_le_mul_of_nonneg_right _ hdp.le
    have hh : x-1/(2*r.den) = b-1/(2*r.den)+m*e-z := by
      dsimp [x,n,u,e]; push_cast; ring
    rwa [hh]
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) C]
  have hs := (lt_div_iff₀ (by positivity)).mp hsmall
  change r.den * |e| * _ < _ at hs
  have hprod := mul_le_mul_of_nonneg_right hD1 (show 0 ≤ (r.den:ℝ)*|e| by positivity)
  have hphase : |x*r.den-1/2| ≤ 1/8 := by
    have hxeq : x*r.den-1/2 = (x-1/(2*r.den))*r.den := by field_simp
    rw [hxeq]
    apply hnear.trans
    nlinarith only [hs,hprod]
  obtain ⟨L,hL,hbound,hinj⟩ := hC (8*r.den+1) (by omega) n
  have hl' : (L:ℝ) ≤ C*(8*(r.den:ℝ)+1) := by exact_mod_cast hbound
  have hl : (L:ℝ) ≤ 9*D*r.den := by
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg C)]
  have hsm : (L:ℝ)*|e| < 1/8 := by
    nlinarith only [hs,mul_le_mul_of_nonneg_right hl (abs_nonneg e)]
  obtain ⟨s,hsp,hsb,he⟩ := collision r L hphase hsm
  let i : Fin (8*r.den+1) := ⟨0,by omega⟩
  let i' : Fin (8*r.den+1) := ⟨s,by omega⟩
  have hi : i = i' := by
    apply hinj
    funext j
    change letter a b ((n+0*L)+j.val) = letter a b ((n+s*L)+j.val)
    rw [read_block a b _ L j, read_block a b _ L j]
    have e1 : b + ((n+0*L:ℕ):ℝ)*a = x+u := by dsimp [x]; simp
    have e2 : b + ((n+s*L:ℕ):ℝ)*a = (x+(s:ℝ)*L*a)+u := by dsimp [x]; push_cast; ring
    rw [e1,e2,shift_block,shift_block,he]
  have : i.val = i'.val := congrArg Fin.val hi
  change 0 = s at this
  omega

/-- Upper mechanical word, including the convention at discontinuities. -/
noncomputable def upperLetter (a b : ℝ) (n : ℕ) : Bool :=
  decide (⌈b+((n+1:ℕ):ℝ)*a⌉ - ⌈b+(n:ℝ)*a⌉ = 1)

theorem upper_complement {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (b : ℝ) (n : ℕ) :
    upperLetter a b n = !(letter (1-a) (-b) n) := by
  have ident (j : ℕ) : ⌊-b+(j:ℝ)*(1-a)⌋ = (j:ℤ)-⌈b+j*a⌉ := by
    have h : -b+(j:ℝ)*(1-a) = -(b+j*a)+((j:ℤ):ℝ) := by push_cast; ring
    rw [h,Int.floor_add_intCast,Int.floor_neg]
    omega
  have hbin := increment_binary (a := 1-a) (by linarith) (by linarith) (-b+n*(1-a))
  have hrewrite : -b+(n:ℝ)*(1-a)+(1-a) = -b+((n+1:ℕ):ℝ)*(1-a) := by push_cast; ring
  rw [hrewrite, ident, ident] at hbin
  simp only [upperLetter, letter, ident]
  by_cases h : ⌈b+((n+1:ℕ):ℝ)*a⌉ - ⌈b+(n:ℝ)*a⌉ = 1
  · have h' : ((n+1:ℕ):ℤ) - ⌈b+((n+1:ℕ):ℝ)*a⌉ -
        ((n:ℤ)-⌈b+(n:ℝ)*a⌉) ≠ 1 := by omega
    rw [decide_eq_true h, decide_eq_false h']
    rfl
  · have h' : ((n+1:ℕ):ℤ) - ⌈b+((n+1:ℕ):ℝ)*a⌉ -
        ((n:ℤ)-⌈b+(n:ℝ)*a⌉) = 1 := by omega
    rw [decide_eq_false h, decide_eq_true h']
    rfl

theorem bad_reflection {a : ℝ} : BadlyApproximable (1-a) ↔ BadlyApproximable a := by
  have trans (v : ℝ) : BadlyApproximable v → BadlyApproximable (1-v) := by
    rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    intro r
    have hh := h (1-r)
    have hd : (1-r).den = r.den := by simp
    have num (w : ℚ) : (w.num:ℝ) = (w:ℝ)*w.den := by
      rw [Rat.cast_def]; field_simp
    rw [num (1-r), hd, Rat.cast_sub, Rat.cast_one] at hh
    rw [num r, ← abs_neg]
    convert hh using 3; ring
  exact ⟨fun h => by simpa using trans (1-a) h, trans a⟩

theorem complement_iff (w : ℕ → Bool) :
    LinearAntipowers (fun n => !(w n)) ↔ LinearAntipowers w := by
  have f (v : ℕ → Bool) : LinearAntipowers v → LinearAntipowers (fun n => !(v n)) := by
    rintro ⟨C,h⟩
    refine ⟨C,?_⟩
    intro k hk n
    obtain ⟨L,hL,hbound,hinj⟩ := h k hk n
    refine ⟨L,hL,hbound,?_⟩
    intro i i' he
    apply hinj
    funext j
    simpa using congrArg Bool.not (congrFun he j)
  exact ⟨fun h => by simpa using f (fun n => !(w n)) h, f w⟩

theorem upper_classification {a : ℝ} (ha : 0 < a) (ha' : a < 1) (hirr : Irrational a)
    (b : ℝ) : LinearAntipowers (upperLetter a b) ↔ BadlyApproximable a := by
  have h : upperLetter a b = fun n => !(letter (1-a) (-b) n) := funext (upper_complement ha.le ha'.le b)
  rw [h, complement_iff, lower_classification (by linarith) (by linarith)
    (by simpa using hirr.natCast_sub 1),bad_reflection]

end MechanicalAntipowers

#print axioms MechanicalAntipowers.lower_classification
#print axioms MechanicalAntipowers.upper_classification
