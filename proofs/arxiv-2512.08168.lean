import OMAStatements.S_arxiv_2512_08168
import Mathlib

/-!
# Billey–Postnikov subsets are closed under intersections and unions

Credit: @s1dny

The proof identifies BP decompositions with constant nonempty parabolic fibers
of a lower Bruhat interval. Intersection follows by factoring twice. Union
follows by propagating equality along simple-generator edges of each fiber.

The background on exchange, the subword criterion, lifting, and injectivity
of the simple generators is adapted for the pinned Mathlib from Ming Yean
Lim's lean-coxeter (https://github.com/mlyean/lean-coxeter, Apache-2.0). The exchange and Bruhat source revision is
0908608 and the geometric representation source revision is b8c00e9.
The sections in namespace BPProof give the parabolic and fiber arguments.
-/

section

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-! Lemmas about lists -/


namespace List

variable {α : Type*}

theorem drop_eraseIdx (l : List α) (i j : ℕ) :
  (drop i l).eraseIdx j = drop i (l.eraseIdx (i + j)) := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
      cases l with
      | nil => simp
      | cons =>
          rw [add_right_comm]
          apply ih

theorem reverse_eraseIdx {l : List α} {i : ℕ} (hi : i < l.length) :
  l.reverse.eraseIdx i = (l.eraseIdx (l.length - i - 1)).reverse := by
  rw [←Nat.sub_ne_zero_iff_lt] at hi
  rw [eraseIdx_eq_take_drop_succ, eraseIdx_eq_take_drop_succ, take_reverse, drop_reverse,
    ←reverse_append, Nat.sub_one_add_one hi, Nat.sub_add_eq]

theorem finite_sublist (l : List α) : {l' : List α | l' <+ l}.Finite := by
  simpa [mem_sublists] using l.sublists.finite_toSet

end List

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Coxeter groups

We build upon the theory of Coxeter systems currently available in `mathlib`.

## Main definitions

* `Coxeter.CoxeterGroup`
* `Coxeter.ReducedWord`
-/


namespace Coxeter

class CoxeterGroup (W : Type*) extends Group W where
  B : Type*
  M : CoxeterMatrix B
  cs : CoxeterSystem M W

open List CoxeterSystem CoxeterGroup

variable {W : Type*} [CoxeterGroup W]

section

@[simp]
theorem isReduced_nil : cs.IsReduced ([] : List (B W)) := by
  unfold CoxeterSystem.IsReduced
  rw [wordProd_nil, length_one, length_nil]

@[simp]
theorem isReduced_singleton (i : B W) : cs.IsReduced [i] := by
  unfold CoxeterSystem.IsReduced
  rw [wordProd_singleton, length_simple, length_cons, length_nil, zero_add]

theorem isReduced_cons {ω : List (B W)} (hω : cs.IsReduced ω) (i : B W) :
  cs.IsReduced (i :: ω) ↔ ¬ cs.IsLeftDescent (cs.wordProd ω) i := by
  unfold CoxeterSystem.IsReduced
  rw [not_isLeftDescent_iff, wordProd_cons, length_cons, hω]

theorem not_isReduced_cons {ω : List (B W)} (hω : cs.IsReduced ω) (i : B W) :
  ¬ cs.IsReduced (i :: ω) ↔ cs.IsLeftDescent (cs.wordProd ω) i := (isReduced_cons hω i).not_left

theorem isReduced_of_append_left {μ ω : List (B W)} (h : cs.IsReduced (μ ++ ω)) : cs.IsReduced μ :=
  take_left.subst (h.take (μ.length))

theorem isReduced_of_append_right {μ ω : List (B W)} (h : cs.IsReduced (μ ++ ω)) : cs.IsReduced ω :=
  drop_left.subst (h.drop (μ.length))

theorem tail_leftInvSeq (i : B W) (ω : List (B W)) :
  tail (cs.leftInvSeq (i :: ω)) = map (MulAut.conj (cs.simple i)) (cs.leftInvSeq ω) := rfl

theorem leftInvSeq_append (μ ω : List (B W)) :
  cs.leftInvSeq (μ ++ ω)
  = cs.leftInvSeq μ ++ map (MulAut.conj (cs.wordProd μ)) (cs.leftInvSeq ω) := by
  induction μ with
  | nil => simp
  | cons i μ ih =>
      simp [leftInvSeq, ih, wordProd_cons]

theorem tail_alternatingWord (i j : B W) (p : ℕ) :
  tail (alternatingWord i j (p + 1)) = alternatingWord i j p := by
  rw [alternatingWord_succ']
  rfl

theorem drop_alternatingWord (i j : B W) (p q : ℕ) :
  drop p (alternatingWord i j (p + q)) = alternatingWord i j q := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
      rw [←tail_drop, add_assoc]
      nth_rw 2 [add_comm]
      rw [ih (q + 1)]
      apply tail_alternatingWord

theorem alternatingWord_even_add (i i' : B W) (k m : ℕ) :
  alternatingWord i i' (2 * k + m) = alternatingWord i i' m ++ alternatingWord i i' (2 * k) := by
  induction m generalizing i i' with
  | zero => simp [alternatingWord]
  | succ n ih =>
      rw [←add_assoc, alternatingWord_succ, alternatingWord_succ, ih]
      simp only [concat_eq_append, append_assoc, cons_append, nil_append, append_cancel_left_eq]
      rw [←concat_eq_append, ←alternatingWord_succ, alternatingWord_succ']
      simp

theorem reverse_alternatingWord (i i' : B W) (k : ℕ) :
  (alternatingWord i i' (2 * k)).reverse = alternatingWord i' i (2 * k) := by
  induction k with
  | zero =>
      simp [alternatingWord]
  | succ k ih =>
      rw [mul_add]
      simp only [alternatingWord, concat_eq_append, append_assoc, cons_append,
        nil_append, reverse_append, reverse_cons, reverse_nil]
      rw [ih]
      trans alternatingWord i' i (2 * k + 2)
      · rw [alternatingWord_succ', alternatingWord_succ']
        simp
      · simp [alternatingWord]

@[simp]
theorem simple_ne_one (i : B W) : cs.simple i ≠ 1 := by
  apply_fun cs.length
  simp

theorem not_isLeftInversion_one (t : W) : ¬ cs.IsLeftInversion 1 t := by
  intro ⟨_, h⟩
  rw [length_one] at h
  exact Nat.not_lt_zero _ h

theorem not_isRightInversion_one (t : W) : ¬ cs.IsRightInversion 1 t := by
  intro ⟨_, h⟩
  rw [length_one] at h
  exact Nat.not_lt_zero _ h

end

section

/-! ### Reduced words -/

def ReducedWord (w : W) := {ω : List (B W) // cs.IsReduced ω ∧ w = cs.wordProd ω}

variable {w : W}

instance : CoeOut (ReducedWord w) (List (B W)) where
  coe := Subtype.val

instance : Nonempty (ReducedWord w) := nonempty_subtype.mpr (cs.exists_isReduced w)

namespace ReducedWord

@[simp]
def reverse (ω : ReducedWord w) : ReducedWord w⁻¹ :=
  ⟨ω.val.reverse, ω.prop.1.reverse, (congr_arg Inv.inv ω.prop.2).trans (cs.wordProd_reverse _).symm⟩

theorem length_eq (ω : ReducedWord w) : ω.val.length = cs.length w := by
  rw [←ω.property.1, ←ω.property.2]

theorem wordProd_eq (ω : ReducedWord w) : cs.wordProd ω = w := ω.property.2.symm

end ReducedWord

end

section opposite

/-! ### Opposite group -/

open MulOpposite

def cs_op : CoxeterSystem (@M W _) Wᵐᵒᵖ where
  mulEquiv := MulEquiv.trans (MulEquiv.inv' W).symm cs.mulEquiv

instance : CoxeterGroup Wᵐᵒᵖ where
  B := B W
  M := M
  cs := cs_op

theorem simple_op (i : B W) : (@cs Wᵐᵒᵖ).simple i = op (cs.simple i) := by
  change (op (cs.simple i))⁻¹ = op (cs.simple i)
  rw [←op_inv, inv_simple]

theorem wordProd_op (ω : List (B W)) : (@cs Wᵐᵒᵖ).wordProd ω = op (cs.wordProd ω.reverse) := by
  induction ω with
  | nil => rfl
  | cons i is hi =>
      rw [wordProd_cons, reverse_cons, wordProd_append, op_mul, hi, wordProd_singleton, simple_op]

theorem length_op (w : W) : cs.length (op w) = cs.length w := by
  apply le_antisymm
  · have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
    rw [hω2, hω1]
    nth_rw 1 [←reverse_reverse ω, ←wordProd_op, ←length_reverse]
    apply cs.length_wordProd_le
  · have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced (op w)
    rw [hω2, hω1]
    rw [wordProd_op, op_inj] at hω2
    rw [hω2, wordProd_reverse, length_inv]
    apply cs.length_wordProd_le

theorem isLeftDescent_op_iff (w : W) (i : B W) :
  cs.IsLeftDescent (op w) i ↔ cs.IsRightDescent w i := by
  unfold IsLeftDescent IsRightDescent
  rw [simple_op, ←op_mul, length_op, length_op]

theorem isReflection_op_iff (t : W) :
  cs.IsReflection (op t) ↔ cs.IsReflection t := by
  unfold IsReflection
  constructor
  · intro ⟨⟨w⟩, i, hi⟩
    exists w⁻¹, i
    rwa [inv_inv, ←op_inj, op_mul, op_mul, ←simple_op, ←mul_assoc]
  · intro ⟨w, i, hi⟩
    exists op w⁻¹, i
    rw [simple_op, ←op_inv, ←op_mul, ←op_mul, inv_inv, ←mul_assoc, hi]

theorem isLeftInversion_op_iff (w t : W) :
  cs.IsLeftInversion (op w) (op t) ↔ cs.IsRightInversion w t := by
  unfold IsLeftInversion IsRightInversion
  rw [isReflection_op_iff, ←op_mul, length_op, length_op]

theorem leftInvSeq_op (ω : List (B W)) : (@cs Wᵐᵒᵖ).leftInvSeq ω = map op (cs.leftInvSeq ω) := by
  induction ω with
  | nil => rfl
  | cons i is ih =>
      dsimp [leftInvSeq]
      rw [ih, simple_op, map_map, map_cons, map_map]
      congr 2
      ext w
      dsimp
      rw [←op_inv, ←op_mul, ←op_mul, ←op_mul, ←op_mul, op_inj, ←mul_assoc, inv_simple]

end opposite

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Permutation representation of Coxeter groups

This file defines the permutation representation of a Coxeter group.

## Main definitions

* `Coxeter.ReflectionSet`
* `Coxeter.AbstractRootSet`
* `Coxeter.permRep`
* `Coxeter.eta`

## Main statements

* `Coxeter.eta_spec`
* `Coxeter.permRep_eq`
* `Coxeter.permRep_inj`

## References

* [bjorner2005] A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*
-/


namespace Coxeter

open Function List CoxeterSystem CoxeterGroup

def ReflectionSet (W : Type*) [CoxeterGroup W] : Type _ := {t : W // cs.IsReflection t}

abbrev AbstractRootSet (W : Type*) [CoxeterGroup W] : Type _ := ReflectionSet W × ZMod 2

variable {W : Type*} [CoxeterGroup W]

/-- Induction principle for reflections -/
theorem ReflectionSet.induction {motive : ReflectionSet W → Prop}
  (simple : ∀ (i : B W), motive (⟨cs.simple i, cs.isReflection_simple i⟩))
  (conj : ∀ (t : ReflectionSet W) (i : B W), motive t →
    motive (⟨cs.simple i * t.val * (cs.simple i)⁻¹, t.prop.conj (cs.simple i)⟩))
  (t : ReflectionSet W) : motive t := by
  obtain ⟨t, w, i, hi⟩ := t
  subst hi
  induction w using (@cs W).simple_induction_left with
  | one =>
      simp only [one_mul, inv_one, mul_one]
      exact simple i
  | mul_simple_left w j h =>
      apply Eq.subst _ (conj _ j h)
      group

noncomputable section construction

/-! ### Construction of the permutation representation -/

open scoped Classical in
def etaAux (ω : List (B W)) (t : W) : ZMod 2 := count t (cs.leftInvSeq ω)

theorem etaAux_append (μ ω : List (B W)) (t : W) :
  etaAux (μ ++ ω) t = etaAux μ t + etaAux ω ((cs.wordProd μ)⁻¹ * t * cs.wordProd μ) := by
  unfold etaAux
  classical rw [leftInvSeq_append, count_append, Nat.cast_add, add_right_inj,
    count_eq_countP, count_eq_countP, countP_map]
  congr
  ext w
  simp only [comp_apply, MulAut.conj_apply, beq_eq_beq]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq]

def permRepAux (ω : List (B W)) (r : AbstractRootSet W) : AbstractRootSet W :=
  ⟨⟨MulAut.conj (cs.wordProd ω) r.1.val, r.1.prop.conj _⟩, r.2 + etaAux ω.reverse r.1.val⟩

theorem permRepAux_nil : permRepAux ([] : List (B W)) = id := by
  unfold permRepAux etaAux
  simp
  rfl

theorem permRepAux_append (ω₁ ω₂ : List (B W)) :
  permRepAux (ω₁ ++ ω₂) = permRepAux ω₁ ∘ permRepAux ω₂ := by
  funext r
  simp only [permRepAux, Function.comp]
  dsimp
  rw [add_assoc, reverse_append, etaAux_append, wordProd_reverse, inv_inv]
  congr 2
  rw [wordProd_append]
  group

theorem permRepAux_cons (i : B W) (ω : List (B W)) :
  permRepAux (i :: ω) = permRepAux [i] ∘ permRepAux ω := by
  rw [←singleton_append, permRepAux_append]

theorem permRepAux_alternatingWord (i i' : B W) :
  permRepAux (alternatingWord i i' (2 * M i i')) = id := by
  funext r
  unfold permRepAux
  apply Prod.ext
  · simp [prod_alternatingWord_eq_mul_pow]
    rfl
  · unfold etaAux
    rw [id_eq, add_eq_left, reverse_alternatingWord, ZMod.natCast_eq_zero_iff]
    let p := M i i'
    suffices h : take p (cs.leftInvSeq (alternatingWord i' i (2 * p)))
      = drop p (cs.leftInvSeq (alternatingWord i' i (2 * p))) by
      classical rw [←take_append_drop p (cs.leftInvSeq (alternatingWord i' i (2 * p))),
        count_append, h, ←two_mul]
      apply dvd_mul_right
    rw [ext_get_iff]
    simp only [length_take, length_drop, length_leftInvSeq, length_alternatingWord]
    constructor
    · lia
    · intro n h _
      rw [lt_inf_iff] at h
      simp only [get_eq_getElem, getElem_take, getElem_drop]
      rw [cs.getElem_leftInvSeq_alternatingWord _ _ _ _ h.2,
        cs.getElem_leftInvSeq_alternatingWord _ _ _ _ (by lia),
        show 2 * (p + n) + 1 = (2 * p) + (2 * n + 1) by ring]
      nth_rw 2 [alternatingWord_even_add]
      rw [wordProd_append, left_eq_mul, prod_alternatingWord_eq_mul_pow]
      simp [p]

theorem permRepAux_singleton_involutive (i : B W) : Involutive (permRepAux [i]) := by
  suffices h : permRepAux [i] ∘ permRepAux [i] = id from congr_fun h
  rw [←permRepAux_cons]
  have h := permRepAux_alternatingWord i i
  rwa [CoxeterMatrix.diagonal] at h

def permRepAux_equiv (i : B W) : Equiv.Perm (AbstractRootSet W) :=
    Function.Involutive.toPerm _ (permRepAux_singleton_involutive i)

theorem permRepAux_iterate (i i' : B W) (k : ℕ) :
  (permRepAux [i, i'])^[k] = permRepAux (alternatingWord i i' (2 * k)) := by
  induction k with
  | zero =>
      rw [iterate_zero, alternatingWord, permRepAux_nil]
  | succ k ih =>
      rw [iterate_succ, ih, ←permRepAux_append, mul_add]
      simp [alternatingWord]

theorem permRepAux_liftable : (@M W).IsLiftable permRepAux_equiv := by
  intro i i'
  rw [←Equiv.coe_inj]
  change ((permRepAux [i]) ∘ (permRepAux [i']))^[M i i'] = id
  rw [←permRepAux_cons, permRepAux_iterate i i' (M i i'), permRepAux_alternatingWord]

/-- Bjorner--Brenti Theorem 1.3.2 (i): extension -/
def permRep : W →* Equiv.Perm (AbstractRootSet W) := cs.lift ⟨permRepAux_equiv, permRepAux_liftable⟩

open scoped Classical in
def eta (w t : W) : ZMod 2 := count t (cs.leftInvSeq (cs.wordProd_surjective w).choose)

end construction


theorem permRep_wordProd_eq_permRepAux (ω : List (B W)) :
  permRep (cs.wordProd ω) = permRepAux ω := by
  induction ω with
  | nil =>
      rw [wordProd_nil, map_one, Equiv.Perm.coe_one, permRepAux_nil]
  | cons i is ih =>
      rw [permRepAux_cons, wordProd_cons, map_mul, Equiv.Perm.coe_mul, ih,
        permRep, lift_apply_simple]
      rfl

/-! ### Properties of $eta$ -/

open scoped Classical in
theorem eta_spec (ω : List (B W)) (t : W) : eta (cs.wordProd ω) t = count t (cs.leftInvSeq ω) := by
  wlog ht : cs.IsReflection t
  · unfold eta
    repeat rw [count_eq_zero_of_not_mem ((cs.isReflection_of_mem_leftInvSeq _).mt ht)]
  · have h : permRep (cs.wordProd ((cs.wordProd_surjective (cs.wordProd ω))).choose.reverse)
      (⟨t, ht⟩, 0) = permRep (cs.wordProd ω.reverse) (⟨t, ht⟩, 0) := by
      congr 2
      rw [wordProd_reverse, wordProd_reverse, inv_inj]
      exact (cs.wordProd_surjective _).choose_spec
    rw [permRep_wordProd_eq_permRepAux, permRep_wordProd_eq_permRepAux] at h
    apply_fun Prod.snd at h
    simp [permRepAux, etaAux] at h
    assumption

theorem eta_mul (u w t : W) : eta (u * w) t = eta u t + eta w (u⁻¹ * t * u) := by
  have ⟨μ, hμ⟩ := cs.wordProd_surjective u
  have ⟨ω, hω⟩ := cs.wordProd_surjective w
  subst hμ hω
  rw [←wordProd_append, eta_spec, eta_spec, eta_spec]
  apply etaAux_append

@[simp]
theorem eta_simple_self (i : B W) : eta (cs.simple i) (cs.simple i) = 1 := by
  nth_rw 1 [←cs.wordProd_singleton i]
  classical rw [eta_spec, leftInvSeq_singleton, count_singleton_self, Nat.cast_one]

theorem eta_reflection_self {t : W} (ht : cs.IsReflection t) : eta t t = 1 := by
  let t' : ReflectionSet W := ⟨t, ht⟩
  change eta t'.val t'.val = 1
  induction t' using ReflectionSet.induction with
  | simple i => apply eta_simple_self
  | conj t i ih =>
      dsimp
      have h1 := (eta_mul (cs.simple i) (cs.simple i * t.val * (cs.simple i)⁻¹) t.val)
      conv at h1 in cs.simple i * (cs.simple i * t.val * (cs.simple i)⁻¹) =>
        rw [mul_assoc, inv_simple, simple_mul_simple_cancel_left]
      nth_rw 2 [inv_simple] at h1
      nth_rw 6 [←inv_simple] at h1
      have h2 := eta_mul t.val (cs.simple i) t.val
      rw [inv_mul_cancel, one_mul, ih] at h2
      rw [h2, add_comm, add_right_inj] at h1
      exact h1.symm

theorem isLeftInversion_of_eta_eq_one {w t : W} (h : eta w t = 1) : cs.IsLeftInversion w t := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
  subst hω2
  apply cs.isLeftInversion_of_mem_leftInvSeq hω1
  classical rw [eta_spec, hω1.nodup_leftInvSeq.count] at h
  simpa using h

theorem not_isLeftInversion_of_eta_eq_zero {w t : W} (h : eta w t = 0) :
  ¬ cs.IsLeftInversion w t := by
  wlog ht : cs.IsReflection t
  · exact And.left.mt ht
  · rw [←ht.isLeftInversion_mul_right_iff]
    apply isLeftInversion_of_eta_eq_one
    rw [eta_mul]
    simp [eta_reflection_self ht, h]

theorem eta_eq_one_iff {t w : W} : eta w t = 1 ↔ cs.IsLeftInversion w t := by
  match h : eta w t with
  | 0 => simp [not_isLeftInversion_of_eta_eq_zero h]
  | 1 => simp [isLeftInversion_of_eta_eq_one h]

theorem eta_eq_zero_iff {t w : W} : eta w t = 0 ↔ ¬ cs.IsLeftInversion w t := by
  rw [←eta_eq_one_iff]
  generalize eta w t = a
  revert a
  decide

/-! ### Properties of the permutation representation -/

theorem permRep_eq (w : W) (r : AbstractRootSet W) :
  permRep w r = ⟨⟨MulAut.conj w r.1.val, r.1.prop.conj _⟩, r.2 + eta w⁻¹ r.1.val⟩ := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
  subst hω2
  rw [permRep_wordProd_eq_permRepAux, ←wordProd_reverse, eta_spec]
  rfl

theorem permRep_inv_eq (w : W) (r : AbstractRootSet W) :
  permRep w⁻¹ r = ⟨⟨MulAut.conj w⁻¹ r.1.val, r.1.prop.conj _⟩, r.2 + eta w r.1.val⟩ := by
  rw [permRep_eq, inv_inv]

/-- Bjorner--Brenti Theorem 1.3.2 (i): injectivity -/
theorem permRep_inj : Injective (@permRep W _) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w⁻¹
  rw [inv_eq_iff_eq_inv] at hω2
  subst hω2
  cases ω with
  | nil => simp
  | cons i is =>
      have h := congr_arg Prod.snd <|
        permRep_inv_eq (cs.wordProd (i :: is)) ⟨⟨cs.simple i, cs.isReflection_simple i⟩, 0⟩
      classical rw [hw, Equiv.Perm.coe_one, zero_add, eta_spec,
        count_eq_one_of_mem hω1.nodup_leftInvSeq (Mem.head _)] at h
      change 0 = 1 at h
      contradiction

/-- Bjorner--Brenti Theorem 1.3.2 (ii) -/
theorem permRep_reflection (t : ReflectionSet W) (ε : ZMod 2) :
  permRep t.val (t, ε) = (t, ε + 1) := by
  rw [@permRep_eq _ _ t.val (t, ε), t.prop.inv]
  simp [eta_reflection_self t.prop]
  rfl

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Strong exchange

This file proves the strong exchange and related properties of Coxeter groups.

## Main statements

* `Coxeter.strong_exchange`
* `Coxeter.exchange_property`
* `Coxeter.deletion_property`
* `Coxeter.exists_reduced_subword`
* `Coxeter.card_of_isLeftInversion`

## References

* [bjorner2005] A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*
-/


namespace Coxeter

open List CoxeterSystem CoxeterGroup

variable {W : Type*} [CoxeterGroup W]

/-- Bjorner--Brenti Corollary 1.4.4 (a) implies (c) -/
theorem mem_leftInvSeq_of_isLeftInversion
  {ω : List (B W)} {t : W} (h : cs.IsLeftInversion (cs.wordProd ω) t) : t ∈ cs.leftInvSeq ω := by
  contrapose h
  classical rw [←eta_eq_zero_iff, eta_spec, count_eq_zero_of_not_mem h, Nat.cast_zero]

/-- Bjorner--Brenti Corollary 1.4.4 (a) iff (c) -/
theorem isLeftInversion_iff_mem_leftInvSeq {ω : List (B W)} (hω : cs.IsReduced ω) (t : W) :
  cs.IsLeftInversion (cs.wordProd ω) t ↔ t ∈ cs.leftInvSeq ω :=
  ⟨mem_leftInvSeq_of_isLeftInversion, cs.isLeftInversion_of_mem_leftInvSeq hω⟩

/-- Bjorner--Brenti Theorem 1.4.3 -/
theorem strong_exchange {ω : List (B W)} {t : W} (h : cs.IsLeftInversion (cs.wordProd ω) t) :
  ∃ i < ω.length, t * cs.wordProd ω = cs.wordProd (ω.eraseIdx i) := by
  apply mem_leftInvSeq_of_isLeftInversion at h
  rw [mem_iff_get] at h
  obtain ⟨i, hi⟩ := h
  exists i
  rw [←cs.length_leftInvSeq ω, ←hi, ←getD_leftInvSeq_mul_wordProd, getD_eq_get]
  exact ⟨i.prop, rfl⟩

theorem exchange_property {ω : List (B W)} {i : B W} (h : cs.IsLeftDescent (cs.wordProd ω) i) :
  ∃ j < ω.length, cs.simple i * cs.wordProd ω = cs.wordProd (ω.eraseIdx j) :=
  strong_exchange ⟨cs.isReflection_simple i, h⟩

def equiv_IsLeftInversion (ω : List (B W)) (hω : cs.IsReduced ω) :
  {t : W // cs.IsLeftInversion (cs.wordProd ω) t} ≃ {t : W // t ∈ cs.leftInvSeq ω} :=
    Equiv.subtypeEquivRight (isLeftInversion_iff_mem_leftInvSeq hω)

instance {w : W} : Finite {t : W // cs.IsLeftInversion w t} := by
  have ⟨ω, h1, h2⟩ := cs.exists_isReduced w
  subst h2
  have : Finite {x // x ∈ cs.leftInvSeq ω} := List.finite_toSet _
  exact Finite.of_equiv _ (equiv_IsLeftInversion ω h1).symm

/-- Bjorner--Brenti Corollary 1.4.5 -/
theorem card_of_isLeftInversion (w : W) :
  Nat.card {t : W // cs.IsLeftInversion w t} = cs.length w := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
  subst hω2
  classical rw [hω1, Nat.card_congr (equiv_IsLeftInversion ω hω1),
    Nat.subtype_card (cs.leftInvSeq ω).toFinset (fun _ => List.mem_toFinset),
    toFinset_card_of_nodup hω1.nodup_leftInvSeq, length_leftInvSeq]

/-- Bjorner--Brenti Proposition 1.4.7 -/
theorem deletion_property {ω : List (B W)} (hω : ¬ cs.IsReduced ω) :
  ∃ i j, i < j ∧ j < ω.length ∧ cs.wordProd ω = cs.wordProd ((ω.eraseIdx j).eraseIdx i) := by
  induction ω with
  | nil => exact absurd isReduced_nil hω
  | cons k ks ih =>
      by_cases h : cs.IsReduced ks
      · rw [not_isReduced_cons h k] at hω
        have ⟨j, h2, h3⟩ := exchange_property hω
        exists 0, j + 1
        rw [length_cons, eraseIdx_cons_succ, eraseIdx_zero, tail_cons, wordProd_cons,
          Nat.succ_lt_succ_iff]
        exact ⟨Nat.zero_lt_succ j, h2, h3⟩
      · have ⟨i, j, h2, h3, h4⟩ := ih h
        exists i + 1, j + 1
        rw [length_cons, eraseIdx_cons_succ, eraseIdx_cons_succ, wordProd_cons, wordProd_cons, h4,
          Nat.succ_lt_succ_iff, Nat.succ_lt_succ_iff]
        exact ⟨h2, h3, rfl⟩

/-- Bjorner--Brenti Corollary 1.4.8 (i) -/
theorem exists_reduced_subword (ω : List (B W)) :
  ∃ (ω' : List (B W)), ω' <+ ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω = cs.wordProd ω' := by
  induction ω using Nat.strongRecMeasure length with | ind ω ih =>
  by_cases h : cs.IsReduced ω
  · exists ω
  · have ⟨i, j, _, _, h2⟩ := deletion_property h
    have ⟨ω', h3, h4, h5⟩ := ih ((ω.eraseIdx j).eraseIdx i) (by grind)
    exists ω'
    rw [h2, h5]
    refine ⟨?_, h4, rfl⟩
    calc
      ω' <+ (ω.eraseIdx j).eraseIdx i := h3
      _ <+ (ω.eraseIdx j) := eraseIdx_sublist ..
      _ <+ ω := eraseIdx_sublist ..

theorem exists_reduced_subword' {w : W} {ω : List (B W)} (h : w = cs.wordProd ω) :
  ∃ (ω' : ReducedWord w), ω'.val <+ ω := by
  rw [h]
  have ⟨ω', _, h2, h3⟩ := exists_reduced_subword ω
  exists ⟨ω', h2, h3⟩

theorem exists_palindromic_reducedWord_of_isReflection (t : W) (ht : cs.IsReflection t) :
  ∃ (τ : ReducedWord t), List.Palindrome τ.val := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced t
  have h1 := eta_reflection_self ht
  nth_rw 1 [hω2] at h1
  rw [eta_eq_one_iff, isLeftInversion_iff_mem_leftInvSeq hω1, mem_iff_getElem] at h1
  obtain ⟨k, hk1, hk2⟩ := h1
  rw [length_leftInvSeq] at hk1
  rw [cs.getElem_leftInvSeq _ _ hk1, ←wordProd_reverse, ←wordProd_singleton, ←wordProd_append,
    ←wordProd_append] at hk2
  have hk3 : cs.length t = 2 * k + 1 := by
    rw [hω2, take_append_getElem] at hk2
    nth_rw 3 [←take_append_drop (k + 1) ω] at hk2
    rw [wordProd_append, wordProd_append, wordProd_reverse, mul_right_inj] at hk2
    apply_fun cs.length at hk2
    rw [length_inv, hω1.take k, hω1.drop (k + 1), length_take, length_drop, min_eq_left (by lia),
      ←hω1, ←hω2] at hk2
    rw [←hω1, ←hω2] at hk1
    rw [eq_tsub_iff_add_eq_of_le (by lia)] at hk2
    lia
  let τ : ReducedWord t := ⟨take k ω ++ [ω[k]] ++ (take k ω).reverse, ?_, hk2.symm⟩
  · exists τ
    dsimp [τ]
    rw [Palindrome.iff_reverse_eq, reverse_append, reverse_append, reverse_reverse,
      reverse_singleton, append_assoc]
  · grind [CoxeterSystem.IsReduced]

section rightVariants

open MulOpposite

/-! ### Right variants -/

theorem strong_exchange_right {ω : List (B W)} {t : W} (h : cs.IsRightInversion (cs.wordProd ω) t) :
  ∃ i < ω.length, cs.wordProd ω * t = cs.wordProd (ω.eraseIdx i) := by
  have ⟨i, hi1, hi2⟩ := @strong_exchange Wᵐᵒᵖ _ ω.reverse (op t) ?_
  · exists ω.length - i - 1
    rw [length_reverse] at hi1
    rw [wordProd_op, ←op_mul, reverse_reverse, wordProd_op, op_inj, reverse_eraseIdx hi1,
      reverse_reverse] at hi2
    refine ⟨?_, hi2⟩
    apply Nat.sub_one_lt_of_le
    · rwa [Nat.sub_pos_iff_lt]
    · apply Nat.sub_le
  · rwa [wordProd_op, isLeftInversion_op_iff, reverse_reverse]

theorem exchange_property_right
  {ω : List (B W)} {i : B W} (h : cs.IsRightDescent (cs.wordProd ω) i) :
  ∃ j < ω.length, cs.wordProd ω * cs.simple i = cs.wordProd (ω.eraseIdx j) :=
  strong_exchange_right ⟨cs.isReflection_simple i, h⟩

def equiv_isRightInversion {w : W} :
  {t : W // cs.IsRightInversion w t} ≃ {t : Wᵐᵒᵖ // cs.IsLeftInversion (op w) t} :=
  Equiv.subtypeEquiv MulOpposite.opEquiv (fun t => (isLeftInversion_op_iff w t).symm)

instance {w : W} : Finite {t : W // cs.IsRightInversion w t} :=
  Finite.of_equiv _ equiv_isRightInversion.symm

theorem card_of_isRightInversion (w : W) :
  Nat.card {t : W // cs.IsRightInversion w t} = cs.length w := by
  rw [Nat.card_congr equiv_isRightInversion, card_of_isLeftInversion, length_op]

end rightVariants

end Coxeter

/-
Copyright (c) 2026 Ming Yean Lim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ming Yean Lim
-/


/-!
# Bruhat order

This file defines the Bruhat order.

## Main definitions

* `Coxeter.le` : The Bruhat order
* `Coxeter.w₀` : The longest element

## Main statements

* `Coxeter.subword_property`
* `Coxeter.lifting_property`
* `Coxeter.length_mul_w₀`

## References

* [bjorner2005] A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*
-/


namespace Coxeter

open List Function CoxeterSystem CoxeterGroup

variable {W : Type*} [CoxeterGroup W]

inductive le : W → W → Prop
  | rfl (u : W) : le u u
  | step (u v w : W) (h1 : le u v) (h2 : cs.IsReflection (w * v⁻¹))
      (h3 : cs.length v < cs.length w) : le u w

instance : LE W where
  le := le

theorem length_le_of_le {u w : W} (h : u ≤ w) : cs.length u ≤ cs.length w := by
  induction h with
  | rfl => rfl
  | step _ _ _ _ h3 ih => exact ih.trans h3.le

theorem eq_of_le_of_length_ge {u w : W} (h : u ≤ w) (h2 : cs.length u ≥ cs.length w) : u = w := by
  cases h with
  | rfl => rfl
  | step v w h1 h2' h3 =>
      apply length_le_of_le at h1
      lia

theorem eq_of_le_of_length_eq {u w : W} (h : u ≤ w) (h2 : cs.length u = cs.length w) : u = w :=
  eq_of_le_of_length_ge h (ge_of_eq h2)

instance : PartialOrder W where
  le_refl := le.rfl
  le_trans u v w huv hvw := by
    induction hvw with
    | rfl => tauto
    | step v w _ h1 h2 ih => exact le.step u v w ih h1 h2
  le_antisymm u w h1 h2 := eq_of_le_of_length_ge h1 (length_le_of_le h2)

theorem lt_iff_le_and_length_lt (u w : W) : u < w ↔ u ≤ w ∧ cs.length u < cs.length w := by
  rw [lt_iff_le_and_ne, and_congr_right_iff, not_iff_comm, not_lt]
  intro h
  refine ⟨eq_of_le_of_length_ge h, ?_⟩
  intro h2
  rw [h2]

theorem monotone_length : Monotone (@cs W).length := by apply length_le_of_le

theorem strictMono_length : StrictMono (@cs W).length := by
  intro u w h
  exact ((lt_iff_le_and_length_lt u w).mp h).2

theorem reflection_mul_lt_self_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  t * w < w ↔ cs.IsLeftInversion w t := by
  unfold IsLeftInversion
  rw [lt_iff_le_and_length_lt]
  simp only [ht, true_and, and_iff_right_iff_imp]
  apply le.step (t * w) (t * w) w (le.rfl _) _
  rwa [mul_inv_rev, mul_inv_cancel_left, ht.inv]

theorem lt_reflection_mul_self_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  w < t * w ↔ ¬ cs.IsLeftInversion w t := by
  have h := reflection_mul_lt_self_iff ht (t * w)
  rwa [←mul_assoc, ht.mul_self, one_mul, ht.isLeftInversion_mul_right_iff] at h

theorem mul_reflection_lt_self_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  w * t < w ↔ cs.IsRightInversion w t := by
  have h := reflection_mul_lt_self_iff (ht.conj w) w
  rw [inv_mul_cancel_right] at h
  rw [h]
  simp [IsLeftInversion, IsRightInversion]

theorem lt_self_mul_reflection_iff {t : W} (ht : cs.IsReflection t) (w : W) :
  w < w * t ↔ ¬ cs.IsRightInversion w t := by
  have h := mul_reflection_lt_self_iff ht (w * t)
  rwa [mul_assoc, ht.mul_self, mul_one, ht.isRightInversion_mul_left_iff] at h

theorem simple_mul_lt_self_iff (i : B W) (w : W) : cs.simple i * w < w ↔ cs.IsLeftDescent w i := by
  rw [reflection_mul_lt_self_iff (cs.isReflection_simple i),
    cs.isLeftInversion_simple_iff_isLeftDescent]

theorem lt_simple_mul_self_iff (i : B W) (w : W) :
  w < cs.simple i * w ↔ ¬ cs.IsLeftDescent w i := by
  rw [lt_reflection_mul_self_iff (cs.isReflection_simple i),
    cs.isLeftInversion_simple_iff_isLeftDescent]

theorem mul_simple_lt_self_iff (i : B W) (w : W) : w * cs.simple i < w ↔ cs.IsRightDescent w i := by
  rw [mul_reflection_lt_self_iff (cs.isReflection_simple i),
    cs.isRightInversion_simple_iff_isRightDescent]

theorem lt_self_mul_simple_iff (i : B W) (w : W) :
  w < w * cs.simple i ↔ ¬ cs.IsRightDescent w i := by
  rw [lt_self_mul_reflection_iff (cs.isReflection_simple i),
    cs.isRightInversion_simple_iff_isRightDescent]

theorem reflection_mul_lt_or_gt_self (w : W) {t : W} (ht : cs.IsReflection t) :
  t * w < w ∨ t * w > w := by
  rw [reflection_mul_lt_self_iff ht, gt_iff_lt, lt_reflection_mul_self_iff ht]
  apply Classical.em

theorem mul_reflection_lt_or_gt_self (w : W) {t : W} (ht : cs.IsReflection t) :
  w * t < w ∨ w * t > w := by
  rw [mul_reflection_lt_self_iff ht, gt_iff_lt, lt_self_mul_reflection_iff ht]
  apply Classical.em

instance : OrderBot W where
  bot := 1
  bot_le w := by
    have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced w
    subst hω2
    induction ω with
    | nil => rw [wordProd_nil]
    | cons i is ih =>
        have h' : cs.IsReduced is := hω1.drop 1
        apply le_trans (ih h') (le_of_lt _)
        rwa [wordProd_cons, lt_simple_mul_self_iff, ←isReduced_cons h']

private theorem reduced_subword_extend_aux (α μ ω : List (B W))
  (hμ : cs.IsReduced (α ++ μ)) (hω : cs.IsReduced (α ++ ω)) (hsub : μ <+ ω) (hneq : μ ≠ ω) :
  ∃ (ν : List (B W)), ν <+ (α ++ ω) ∧ cs.wordProd ν > cs.wordProd (α ++ μ) ∧
    ν.length = (α ++ μ).length + 1 := by
  induction ω using Nat.strongRecMeasure length generalizing α μ with | ind ω ih =>
  cases hsub with
  | slnil => contradiction
  | @cons μ ω i hsub =>
      let t := cs.wordProd α * cs.simple i * (cs.wordProd α)⁻¹
      have ht : cs.IsReflection t := (cs.isReflection_simple i).conj _
      by_cases! h1 : cs.IsLeftInversion (cs.wordProd (α ++ μ)) t
      · rw [isLeftInversion_iff_mem_leftInvSeq hμ, leftInvSeq_append, mem_append, mem_map] at h1
        rcases h1 with h1 | ⟨w, hw1, hw2⟩
        · absurd h1
          rw [append_cons] at hω
          apply isReduced_of_append_left at hω
          replace hω := hω.nodup_leftInvSeq
          rw [←concat_eq_append, leftInvSeq_concat, nodup_concat] at hω
          exact hω.1
        · rw [MulAut.conj_apply, mul_left_inj, mul_right_inj] at hw2
          subst hw2
          rw [←isLeftInversion_iff_mem_leftInvSeq (isReduced_of_append_right hμ),
            isLeftInversion_simple_iff_isLeftDescent] at hw1
          have ⟨j, hj1, hj2⟩ := exchange_property hw1
          rw [←eq_inv_mul_iff_mul_eq, inv_simple, ←wordProd_cons] at hj2
          have h : cs.IsReduced (α ++ i :: μ.eraseIdx j) := by
            unfold CoxeterSystem.IsReduced
            rw [wordProd_append, ←hj2, ←wordProd_append, hμ, length_append, length_append,
              length_cons, length_eraseIdx_of_lt hj1]
            lia
          rw [append_cons] at h hω
          have ⟨ν, hν1, hν2, hν3⟩ := ih ω (Nat.lt_succ_self _) (α ++ [i]) (μ.eraseIdx j) h hω
            (Sublist.trans (eraseIdx_sublist ..) hsub) ?_
          · rw [←append_cons] at hν1 hν2 hν3
            rw [wordProd_append, ←hj2, ←wordProd_append] at hν2
            rw [length_append, length_cons, length_eraseIdx_add_one hj1] at hν3
            rw [length_append]
            exists ν
          · apply_fun length
            rw [length_eraseIdx_of_lt hj1]
            replace hsub := hsub.length_le
            lia
      · exists α ++ i :: μ
        have h2 : t * cs.wordProd (α ++ μ) = cs.wordProd (α ++ i :: μ) := by
          rw [wordProd_append, wordProd_append, mul_inv_mul_mul_cancel, wordProd_cons, mul_assoc]
        refine ⟨by simpa, ?_, ?_⟩
        · rwa [←lt_reflection_mul_self_iff ht, h2] at h1
        · rw [length_append, length_append, length_cons, add_assoc]
  | @cons_cons μ ω i hsub =>
      rw [append_cons] at hμ hω
      simp only [ne_eq, cons.injEq, true_and] at hneq
      have ⟨ν, hν1, hν2, hν3⟩ := ih ω (Nat.lt_succ_self _) (α ++ [i]) μ hμ hω hsub hneq
      rw [←append_cons] at hν1 hν2 hν3
      exists ν

/-- Bjorner--Brenti Lemma 2.2.1 -/
theorem reduced_subword_extend {u w : W} (ω : ReducedWord w)
  (h1 : u ≠ w) (h2 : ∃ (μ : ReducedWord u), μ.val <+ ω.val) :
  ∃ (v : W), v > u ∧ cs.length v = cs.length u + 1 ∧ ∃ (ν : ReducedWord v), ν.val <+ ω.val := by
  obtain ⟨μ, hsub⟩ := h2
  have ⟨ν', hν1, hν2, hν3⟩ := reduced_subword_extend_aux [] μ.val ω.val μ.prop.1 ω.prop.1 hsub ?_
  on_goal 2 =>
    apply_fun cs.wordProd
    rwa [μ.wordProd_eq, ω.wordProd_eq]
  rw [nil_append] at hν1 hν2 hν3
  rw [←μ.wordProd_eq, μ.prop.1]
  let v := cs.wordProd ν'
  exists v
  let ν : ReducedWord v := ⟨ν', ?_, rfl⟩
  · refine ⟨hν2, ?_, ν, hν1⟩
    rwa [←ν.length_eq]
  · apply le_antisymm (length_wordProd_le ..)
    rw [hν3, μ.length_eq, ←μ.wordProd_eq]
    exact strictMono_length hν2

theorem exists_reduced_subword_of_le {u w : W} (ω : ReducedWord w) (h : u ≤ w) :
  ∃ (μ : ReducedWord u), μ.val <+ ω.val := by
  induction h with
  | rfl => exists ω
  | step v w _ h1 h2 ih =>
      generalize ht : w * v⁻¹ = t at h1
      rw [←inv_inj, mul_inv_rev, inv_inv, h1.inv, mul_inv_eq_iff_eq_mul] at ht
      rw [ht] at h2
      have h3 : cs.IsLeftInversion (cs.wordProd ω) t := ⟨h1, by rwa [ω.wordProd_eq]⟩
      have ⟨i, _, h4⟩ := strong_exchange h3
      rw [ω.wordProd_eq, ←ht] at h4
      have ⟨ω', h6⟩ := exists_reduced_subword' h4
      have ⟨μ, h7⟩ := ih ω'
      exists μ
      calc
        μ <+ ω' := h7
        _ <+ ω.val.eraseIdx i := h6
        _ <+ ω := eraseIdx_sublist ..

theorem le_of_reduced_subword {u w : W} (μ : ReducedWord u) (ω : ReducedWord w)
  (h : μ.val <+ ω.val) : u ≤ w := by
  have hle : μ.val.length ≤ ω.val.length := h.length_le
  generalize hk : μ.val.length = k at hle
  induction hle using Nat.decreasingInduction generalizing u with
  | self =>
      rw [←μ.wordProd_eq, ←ω.wordProd_eq, h.eq_of_length hk]
  | of_succ k h2 ih =>
      subst hk
      have hne : u ≠ w := by
        apply_fun cs.length
        rw [←μ.length_eq, ←ω.length_eq]
        exact h2.ne
      have ⟨v, hv1, hv2, ν, hν⟩ := reduced_subword_extend ω hne ⟨μ, h⟩
      rw [←ν.length_eq, ←μ.length_eq] at hv2
      exact hv1.le.trans (ih ν hν hv2)

/-- Bjorner--Brenti Theorem 2.2.2 -/
theorem subword_property (u : W) {w : W} (ω : ReducedWord w) :
  u ≤ w ↔ ∃ (μ : ReducedWord u), μ.val <+ ω.val := by
  constructor
  · apply exists_reduced_subword_of_le
  · intro ⟨μ, h⟩
    exact le_of_reduced_subword _ _ h

/-- Bjorner--Brenti Corollary 2.2.3 (i) iff (iii) -/
theorem subword_property' {u w : W} :
  u ≤ w ↔ ∃ (μ : ReducedWord u) (ω : ReducedWord w), μ.val <+ ω.val := by
  constructor
  · intro h
    have ω : ReducedWord w := Classical.ofNonempty
    have ⟨μ, hμ⟩ := exists_reduced_subword_of_le ω h
    exists μ, ω
  · intro ⟨μ, ω, h⟩
    exact le_of_reduced_subword _ _ h

end Coxeter

end

section


/-!
# Bilinear forms

This file relates bilinar forms and matrices, and proves properties about real vector spaces with
positive definite symmetric bilinear forms.
-/


namespace Coxeter

variable {R : Type*} [CommSemiring R]
variable {M : Type*} [AddCommMonoid M] [Module R M]
variable {ι : Type*} (b : Module.Basis ι R M)

/-- Omits the `Fintype` and `DecidableEq` hypotheses from mathlib's version -/
noncomputable def LinearMap.BilinForm.toMatrix :
  LinearMap.BilinForm R M ≃ₗ[R] Matrix ι ι R where
  toFun B i j := B (b i) (b j)
  invFun B := b.constr R ((b.constr R) ∘ B)
  map_add' := by
    intro B₁ B₂
    rfl
  map_smul' := by
    intro m B
    rfl
  left_inv := by
    intro B
    apply b.ext
    intro i
    apply b.ext
    intro j
    simp
  right_inv := by
    intro B
    ext i j
    simp [Function.comp]

/-- Omits the `Fintype` and `DecidableEq` hypotheses from mathlib's version -/
noncomputable def Matrix.toBilin : Matrix ι ι R ≃ₗ[R] LinearMap.BilinForm R M :=
  (LinearMap.BilinForm.toMatrix b).symm

@[simp]
theorem Matrix.toBilin_single (B : Matrix ι ι R) (i j : ι) : toBilin b B (b i) (b j) = B i j := by
  unfold toBilin LinearMap.BilinForm.toMatrix
  change (((b.constr R) ((b.constr R) ∘ B)) (b i)) (b j) = B i j
  simp [Function.comp]

section real

/-! ### Positive definite symmetric bilinear forms on real vector spaces -/

open Real

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Orthonormal {ι : Type*} (B : LinearMap.BilinForm ℝ V) (v : ι → V) :=
  (∀ (i : ι), B (v i) (v i) = 1) ∧ LinearMap.IsOrthoᵢ B v

/-- A positive definite symmetric bilinear form on a finite dimensional real vector space has an
orthonormal basis. -/
theorem exists_orthonormal_basis [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
  (hB1 : B.IsSymm) (hB2 : B.IsNonneg) (hB3 : B.Nondegenerate) :
  ∃ (v : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V), Orthonormal B v := by
  rw [LinearMap.BilinForm.isSymm_iff] at hB1
  have ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB1
  have h1 : ∀ (i : Fin (Module.finrank ℝ V)), B (v i) (v i) > 0 := by
    intro i
    unfold LinearMap.BilinForm.Nondegenerate at hB3
    rw [LinearMap.BilinForm.nondegenerate_iff' _ hB2.nonneg hB1] at hB3
    apply hB3
    exact v.ne_zero i
  have h2 : ∀ (i : Fin (Module.finrank ℝ V)), IsUnit (1 / sqrt (B (v i) (v i))) := by
    intro i
    apply Ne.isUnit
    grind
  let w := v.unitsSMul (fun i => (h2 i).choose)
  exists w
  constructor
  · intro i
    unfold w
    rw [Module.Basis.unitsSMul_apply]
    change (B ((h2 i).choose.val • v i)) ((h2 i).choose.val • v i) = 1
    rw [(h2 i).choose_spec]
    simp
    grind
  · intro i j h
    change B (w i) (w j) = 0
    unfold w
    simp only [Module.Basis.unitsSMul_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply]
    rw [hv h]
    simp

variable {W : Submodule ℝ V} [FiniteDimensional ℝ W]

/-- If $V$ is an arbitrary real vector space equipped with a positive definite symmetric
bilinar form and $W$ is a finite dimensional subspace, then $V$ is a sum of $W$ and its
orthogonal complement. -/
theorem sup_orthogonal_eq_top (B : LinearMap.BilinForm ℝ V)
  (hB1 : B.IsSymm) (hB2 : (B.restrict W).IsNonneg) (hB3 : (B.restrict W).Nondegenerate) :
  W ⊔ W.orthogonalBilin B = ⊤ := by
  have hB1' : (B.restrict W).IsSymm := by
    exact hB1.restrict W
  have ⟨v, hv1, hv2⟩ := exists_orthonormal_basis (B.restrict W) hB1' hB2 hB3
  rw [Submodule.sup_eq_top_iff]
  intro x
  let u : W := ∑ (i : Fin (Module.finrank ℝ W)), B x (v i) • v i
  exists u
  refine ⟨u.prop, x - u, ?_, by simp⟩
  rw [Submodule.mem_orthogonalBilin_iff]
  conv =>
    intro
    rw [hB1.eq, ←LinearMap.mem_ker]
  change W ≤ (B (x - ↑u)).ker
  have : Submodule.span ℝ (Set.range (Subtype.val ∘ v)) = W := by
    apply Submodule.span_eq_of_le
    · rw [Set.range_subset_iff]
      intro i
      simp
    · intro w hw
      rw [Submodule.mem_span_set']
      exists Module.finrank ℝ W, v.repr ⟨w, hw⟩, fun i => ⟨(v i).val, by simp⟩
      have h1 : ∑ (i : Fin (Module.finrank ℝ W)), (v.repr ⟨w, hw⟩ i) • (v i) = w := by simp
      conv =>
        lhs
        congr
        · skip
        · intro i
          change ((v.repr ⟨w, hw⟩) i • (v i)).val
      rwa [←Submodule.coe_sum]
  nth_rw 1 [←this]
  rw [Submodule.span_le, Set.range_subset_iff]
  intro i
  simp only [map_sub, Function.comp_apply, SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.sub_apply]
  rw [sub_eq_zero]
  symm
  unfold u
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, map_smul,
    LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  change ∑ j, B x (v j) * B (v j) (v i) = B x (v i)
  have : ∀ (i j : Fin (Module.finrank ℝ W)), (B x (v j)) * B (v j) (v i)
    = Set.indicator {i} (fun j => B x (v j)) j := by
    intro i j
    by_cases h : j = i
    · simp only [h, Set.mem_singleton_iff, Set.indicator_of_mem]
      have : B (v i).val (v i).val = 1 := hv1 i
      rw [this, mul_one]
    · simp only [Set.mem_singleton_iff, h, not_false_eq_true, Set.indicator_of_notMem,
        mul_eq_zero]
      right
      exact hv2 h
  conv =>
    lhs
    congr
    · skip
    · intro j
      rw [this]
  simp

end real

end Coxeter


/-!
# Two dimensional Euclidean spaces

This file proves that the composition of two reflections is a rotation.

## Main statements

* `Coxeter.reflect_reflect`
-/


namespace Coxeter

theorem cos_two_nsmul (θ : Real.Angle) :
  (2 • θ).cos = θ.cos * θ.cos - θ.sin * θ.sin := by
  rw [two_nsmul, Real.Angle.cos_add]

open scoped RealInnerProductSpace
open Function Module Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [hdim2 : Fact (finrank ℝ E = 2)]
variable (o : Orientation ℝ E (Fin 2))

instance : FiniteDimensional ℝ E := FiniteDimensional.of_fact_finrank_eq_two


noncomputable def reflect {x : E} (hx : ‖x‖ = 1) : E ≃ₗ[ℝ] E :=
  @Module.reflection ℝ E _ _ _ x (2 • InnerProductSpace.toDual ℝ E x) (by simp [hx])

theorem reflect_apply {x : E} (hx : ‖x‖ = 1) (y : E) : reflect hx y = y - (2 * ⟪x, y⟫) • x := by
  simp [reflect, Module.reflection_apply]

theorem reflect_reflect {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
  reflect hx ≪≫ₗ reflect hy = o.rotation (2 • o.oangle x y) := by
  let b := o.basisRightAngleRotation x ?_
  on_goal 2 =>
    intro h
    subst h
    simp at hx
  apply_fun LinearEquiv.toLinearMap using LinearEquiv.toLinearMap_injective
  apply b.ext
  let θ := o.oangle x y
  have hy2 : y = (θ.cos) • x + (θ.sin) • o.rightAngleRotation x := by
    rw [←Orientation.rotation_apply]
    symm
    rw [Orientation.rotation_oangle_eq_iff_norm_eq, hx, hy]
  intro i
  match i with
  | 0 =>
      simp only [Fin.isValue, Orientation.coe_basisRightAngleRotation, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val_zero, LinearEquiv.coe_coe, LinearEquiv.trans_apply, b]
      calc
        reflect hy (reflect hx x) = reflect hy (-x) := by simp [reflect]
        _ = -x - (2 * ⟪y, -x⟫) • y := by rw [reflect_apply]
        _ = -x - (2 * ⟪(θ.cos) • x + (θ.sin) • o.rightAngleRotation x, -x⟫) • ((θ.cos) • x + (θ.sin) • o.rightAngleRotation x) := by
          rw [hy2]
        _ = -x - (-2 * θ.cos) • ((θ.cos) • x + (θ.sin) • o.rightAngleRotation x) := ?_
        _ = (2 • θ).cos • x + (2 • θ).sin • o.rightAngleRotation x  := ?_
        _ = (o.rotation (2 • θ)) x := by rw [Orientation.rotation_apply]
      · congr 2
        simp only [inner_neg_right, mul_neg, neg_mul, neg_inj, mul_eq_mul_left_iff,
          OfNat.ofNat_ne_zero, or_false]
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp [hx]
      · match_scalars
        · simp only [neg_mul, mul_one, sub_neg_eq_add]
          rw [cos_two_nsmul, ←Real.Angle.cos_sq_add_sin_sq]
          ring
        · simp only [neg_mul, mul_one, neg_neg]
          rw [Real.Angle.sin_two_nsmul]
          ring
  | 1 =>
      simp only [Fin.isValue, Orientation.coe_basisRightAngleRotation, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.cons_val_one, Matrix.cons_val_fin_one, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, b]
      calc
        reflect hy (reflect hx (o.rightAngleRotation x)) = reflect hy (o.rightAngleRotation x) := ?_
        _ = o.rightAngleRotation x - (2 * ⟪y, o.rightAngleRotation x⟫) • y := by rw [reflect_apply]
        _ = o.rightAngleRotation x - (2 * ⟪(θ.cos) • x + (θ.sin) • o.rightAngleRotation x, o.rightAngleRotation x⟫) • ((θ.cos) • x + (θ.sin) • o.rightAngleRotation x) := by
          rw [hy2]
        _ = o.rightAngleRotation x - (2 * θ.sin) • ((θ.cos) • x + (θ.sin) • o.rightAngleRotation x) := ?_
        _ = (2 • θ).cos • (o.rightAngleRotation x) - (2 • θ).sin • x := ?_
        _ = (2 • θ).cos • (o.rightAngleRotation x) + (2 • θ).sin • (o.rightAngleRotation (o.rightAngleRotation x)) := by simp [sub_eq_add_neg]
        _ = o.rotation (2 • θ) (o.rightAngleRotation x) := by rw [Orientation.rotation_apply]
      · simp only [reflect, EmbeddingLike.apply_eq_iff_eq]
        rw [reflection_apply]
        simp
      · congr
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp [hx]
      · match_scalars
        · simp only [mul_one]
          rw [cos_two_nsmul, ←Real.Angle.cos_sq_add_sin_sq]
          ring
        · simp only [mul_one, neg_inj]
          rw [Real.Angle.sin_two_nsmul]
          ring

theorem reflect_reflect_apply {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (v : E) :
  reflect hy ((reflect hx) v) = o.rotation (2 • o.oangle x y) v := by
  change (reflect hx ≪≫ₗ reflect hy) v = o.rotation (2 • o.oangle x y) v
  rw [reflect_reflect o]
  rfl

theorem rotation_inj : Injective o.rotation := by
  intro θ₁ θ₂ h
  have ⟨x, hx⟩ : ∃ (x : E), x ≠ 0 := by
    have b := Module.finBasisOfFinrankEq ℝ E hdim2.out
    exists b 0
    exact Basis.ne_zero b 0
  have h2 : o.rotation (θ₂ - θ₁) (o.rotation θ₁ x) = o.rotation θ₁ x := by
    simp only [Orientation.rotation_rotation, sub_add_cancel]
    rw [h]
  rw [Orientation.rotation_eq_self_iff_angle_eq_zero] at h2
  · rw [sub_eq_zero] at h2
    rw [h2]
  · simpa

theorem rotation_pow (n : ℕ) (θ : Real.Angle) : (o.rotation θ) ^ n = o.rotation (n • θ) := by
  induction n with
  | zero =>
      simp
      rfl
  | succ n ih =>
      rw [pow_add, ih, add_smul]
      ext x
      simp

theorem addOrderOf_two_pi_div (m : ℕ) (hm : m > 0) : addOrderOf (Angle.coe (2 * π / m)) = m := by
  rw [addOrderOf_eq_iff hm]
  constructor
  · rw [←Real.Angle.coe_nsmul, nsmul_eq_mul]
    field_simp
    simp
  · intro k hk1 hk2 h
    rw [←Real.Angle.coe_nsmul, Real.Angle.coe_eq_zero_iff] at h
    obtain ⟨r, hr⟩ := h
    simp at hr
    field_simp at hr
    change (r : ℝ) * ((m : ℤ) : ℝ) = ((k : ℤ) : ℝ) at hr
    rw [←Int.cast_mul, Int.cast_inj] at hr
    zify at hk1 hk2
    rw [←hr] at hk1 hk2
    qify at hk1 hk2
    have hm_pos : (m : ℚ) > 0 := by
      positivity
    rw [mul_lt_iff_lt_one_left hm_pos] at hk1
    change (r : ℚ) < ((1 : ℤ) : ℚ) at hk1
    rw [Rat.intCast_lt_intCast] at hk1
    rw [mul_pos_iff_of_pos_right hm_pos, Int.cast_pos] at hk2
    lia

theorem order_rotation_two_pi_div (m : ℕ) (hm : m > 0) :
  orderOf (o.rotation ((2 * π / m) : ℝ)) = m := by
  rw [orderOf_eq_iff hm]
  have h := addOrderOf_two_pi_div m hm
  rw [addOrderOf_eq_iff hm] at h
  constructor
  · rw [rotation_pow, h.1, Orientation.rotation_zero]
    rfl
  · intro k hk1 hk2
    rw [rotation_pow]
    intro h2
    replace h2 : o.rotation (k • (2 * π / m : ℝ)) = o.rotation 0 := by
      rwa [Orientation.rotation_zero]
    exact h.2 k hk1 hk2 (rotation_inj o h2)

end Coxeter


/-!
# Geometric representation of Coxeter groups

This file defines the geometric representation of a Coxeter group.

## Main definitions

* `Coxeter.geomRep` : The geometric representation

## Main statements

* `Coxeter.orderOf_simple_mul_simple` : $s_i s_{i'}$ has the expected order
* `Coxeter.simple_inj`

## TODO

* Pin down the orientation in `Coxeter.oangle_stdBasisE`

## References

* [bourbaki2007] N. Bourbaki, *Groupes et algèbres de Lie*
-/


namespace Coxeter

open CoxeterGroup Real Function Finsupp

noncomputable section

abbrev V (W : Type*) [CoxeterGroup W] := B W →₀ ℝ

variable {W : Type*} [CoxeterGroup W]

def stdBasis : Module.Basis (B W) ℝ (V W) := Finsupp.basisSingleOne

def bil : LinearMap.BilinForm ℝ (V W) := Matrix.toBilin stdBasis (fun i i' => -cos (π / M i i'))

theorem bil_isSymm : (@bil W _).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_iff_basis stdBasis]
  intro i i'
  unfold bil
  repeat rw [@Matrix.toBilin_single (B := fun i i' ↦ -cos (π / ↑(M.M i i')))]
  rw [M.symmetric i i']

@[simp]
theorem bil_eq (i i' : B W) : bil (stdBasis i) (stdBasis i') = -cos (π / M i i') := by
  unfold bil
  rw [@Matrix.toBilin_single (B := fun i i' ↦ -cos (π / ↑(M.M i i')))]

@[simp]
theorem bil_diag (i : B W) : bil (stdBasis i) (stdBasis i) = 1 := by
  rw [bil_eq]
  simp

theorem bil_off_diag_le (i i' : B W) (h : i ≠ i') : bil (stdBasis i) (stdBasis i') ≤ 0 := by
  rw [bil_eq, neg_nonpos]
  apply cos_nonneg_of_neg_pi_div_two_le_of_le
  · trans 0
    · rw [neg_nonpos]
      positivity
    · positivity
  · cases Nat.eq_zero_or_pos (M i i') with
    | inl h2 =>
        rw [h2]
        norm_num
        positivity
    | inr h2 =>
        apply M.off_diagonal i i' at h
        gcongr
        norm_num
        lia

def geomRepAux (i : B W) : V W ≃ₗ[ℝ] V W where
  toFun x := x - (2 * bil (stdBasis i) x) • stdBasis i
  invFun x := x - (2 * bil (stdBasis i) x) • stdBasis i
  map_add' := by
    repeat intro
    match_scalars <;> simp; ring
  map_smul' := by
    repeat intro
    match_scalars <;> simp; ring
  left_inv := by
    repeat intro
    match_scalars <;> simp; ring
  right_inv := by
    repeat intro
    match_scalars <;> simp; ring

theorem geomRepAux_apply (i : B W) (x : V W) :
  geomRepAux i x = x - (2 * bil (stdBasis i) x) • stdBasis i := rfl

theorem geomRepAux_involutive (i : B W) : Involutive (geomRepAux i) := (geomRepAux i).left_inv

theorem orderOf_geomRepAux_mul_geomRepAux₁ (i i' : B W) (h : M i i' = 1) :
  orderOf (geomRepAux i * geomRepAux i') = 1 := by
  rw [(M.off_diagonal i i').mtr h, orderOf_eq_one_iff]
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.mul_apply, LinearEquiv.coe_one, id_eq]
  apply geomRepAux_involutive

@[simp]
theorem geomRepAux_stdBasis (i : B W) : geomRepAux i (stdBasis i) = -stdBasis i := by
  rw [geomRepAux_apply, bil_diag]
  match_scalars
  norm_num

def E (i i' : B W) : Submodule ℝ (V W) := supported ℝ _ {i, i'}

theorem E_eq_span (i i' : B W) : E i i' = Submodule.span ℝ {stdBasis i, stdBasis i'} := by
  unfold E stdBasis
  rw [supported_eq_span_single, Set.image_pair]
  rfl

theorem mem_E_iff (i i' : B W) (v : V W) :
  v ∈ E i i' ↔ ∃ (x y : ℝ), v = x • stdBasis i + y • stdBasis i' := by
  rw [E_eq_span, Submodule.mem_span_pair]
  tauto

theorem E_symm (i i' : B W) : E i i' = E i' i := by
  unfold E
  rw [Set.pair_comm]

theorem bil_restrict_E_diag (i i' : B W) (x y : ℝ) :
  bil (x • stdBasis i + y • stdBasis i') (x • stdBasis i + y • stdBasis i')
  = (x - y * cos (π / M i i')) ^ 2 + (y * sin (π / M i i')) ^ 2 := by
  calc
    bil (x • stdBasis i + y • stdBasis i') (x • stdBasis i + y • stdBasis i')
      = x ^ 2 - 2 * x * y * cos (π / M i i') + y ^ 2 := ?_
    _ = (x - y * cos (π / M i i')) ^ 2 + (y * sin (π / M i i')) ^ 2 := ?_
  · simp [M.symmetric i' i]
    ring
  · conv in y ^ 2 =>
      rw [←one_mul (y ^ 2), ←sin_sq_add_cos_sq (π / M i i')]
    ring

theorem bil_restrict_E_isSymm (i i' : B W) : (bil.restrict (E i i')).IsSymm := by
  apply bil_isSymm.restrict

theorem bil_restrict_E_nonneg (i i' : B W) : (bil.restrict (E i i')).IsNonneg := by
  rw [LinearMap.BilinForm.isNonneg_def]
  intro ⟨z, hz⟩
  rw [mem_E_iff] at hz
  obtain ⟨x, y, h⟩ := hz
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
  rw [h, bil_restrict_E_diag]
  positivity

/-- Bourbaki Ch V, §4, Proposition 1 -/
theorem bil_restrict_E_isPosSemidef (i i' : B W) : (bil.restrict (E i i')).IsPosSemidef := by
  rw [LinearMap.BilinForm.isPosSemidef_def]
  exact ⟨bil_restrict_E_isSymm i i', bil_restrict_E_nonneg i i'⟩

/-- Bourbaki Ch V, §4, Proposition 1 (continued) -/
theorem bil_restrict_E_nondegenerate_iff (i i' : B W) (h : i ≠ i') :
  (bil.restrict (E i i')).Nondegenerate ↔ M i i' ≠ 0 := by
  unfold LinearMap.BilinForm.Nondegenerate
  refine (LinearMap.BilinForm.nondegenerate_iff' (R := ℝ) (M := ↥(E i i')) (bil.restrict (E i i'))
    (bil_restrict_E_nonneg i i').nonneg (LinearMap.BilinForm.isSymm_iff.mp (bil_restrict_E_isSymm i i'))).trans ?_
  · rcases (show M i i' = 0 ∨ M i i' = 1 ∨ M i i' ≥ 2 by lia) with h2 | h2 | h2
    · rw [h2]
      simp only [ne_eq,  not_true_eq_false, iff_false]
      push Not
      exists ⟨cos (π / M i i') • stdBasis i + 1 • stdBasis i', ?_⟩
      · rw [mem_E_iff]
        exists cos (π / M i i'), 1
        simp only [one_smul]
      · constructor
        · simp only [one_smul, ne_eq, Submodule.mk_eq_zero]
          rw [←ne_eq, Finsupp.ne_iff]
          exists i'
          simp [stdBasis, h]
        · simp [M.symmetric i' i, h2]
    · absurd h2
      exact M.off_diagonal i i' h
    · have : M i i' ≠ 0 := by lia
      simp only [ne_eq, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
        Subtype.forall, Submodule.mk_eq_zero, this, not_false_eq_true, iff_true]
      intro z hz1 hz2
      apply lt_of_le_of_ne
      · exact (bil_restrict_E_nonneg i i').nonneg ⟨z, hz1⟩
      · rw [mem_E_iff] at hz1
        obtain ⟨x, y, h⟩ := hz1
        rw [h, bil_restrict_E_diag]
        intro h3
        symm at h3
        rw [sq, sq, mul_self_add_mul_self_eq_zero] at h3
        replace ⟨h3, h4⟩ := h3
        have h5 : sin (π / M i i') ≠ 0 := by
          apply ne_of_gt
          apply sin_pos_of_pos_of_lt_pi
          · positivity
          · apply div_lt_self
            · positivity
            · norm_num
              exact h2
        rw [mul_eq_zero_iff_right h5] at h4
        subst h4
        rw [zero_mul, sub_zero] at h3
        subst h3
        rw [zero_smul, zero_smul, add_zero] at h
        contradiction


theorem geomRepAux_E_perp_left (i i' : B W) :
  ∀ z ∈ (E i i').orthogonalBilin bil, geomRepAux i z = z := by
  intro z hz
  rw [geomRepAux_apply, sub_eq_self, hz (stdBasis i), mul_zero, zero_smul]
  rw [E_eq_span]
  apply Submodule.mem_span_of_mem
  simp

theorem geomRepAux_E_perp_right (i i' : B W) :
  ∀ z ∈ (E i i').orthogonalBilin bil, geomRepAux i' z = z := by
  rw [E_symm]
  apply geomRepAux_E_perp_left

theorem geomRepAux_E_left (i i' : B W) : Set.MapsTo (geomRepAux i) (E i i') (E i i') := by
  rw [Set.mapsTo_iff_image_subset]
  change Submodule.map (geomRepAux i).toLinearMap (E i i') ≤ E i i'
  rw [E_eq_span, LinearMap.map_span_le]
  simp only [LinearEquiv.coe_coe, geomRepAux_apply]
  aesop

theorem geomRepAux_E_right (i i' : B W) : Set.MapsTo (geomRepAux i') (E i i') (E i i') := by
  rw [E_symm]
  apply geomRepAux_E_left

theorem geomRepAux_E_2 (i i' : B W)
  : Set.MapsTo (geomRepAux i * geomRepAux i') (E i i') (E i i') := by
  change Set.MapsTo (geomRepAux i ∘ geomRepAux i') (E i i') (E i i')
  exact (geomRepAux_E_left i i').comp (geomRepAux_E_right i i')

theorem restrict_geomRepAux_mul (i i' : B W) :
  (geomRepAux i * geomRepAux i').restrict (geomRepAux_E_2 i i')
  = (geomRepAux i).restrict (geomRepAux_E_left i i')
    ∘ₗ (geomRepAux i').restrict (geomRepAux_E_right i i') := by rfl

section infinite_order

variable (i i' : B W)

theorem geomRepAux_mul_geomRepAux_pow₀ (h : M i i' = 0) (n : ℕ) :
  ((geomRepAux i * geomRepAux i') ^ n) (stdBasis i)
  = (2 * n) • (stdBasis i + stdBasis i') + stdBasis i := by
  generalize hu : stdBasis i + stdBasis i' = u
  have h1 : bil (stdBasis i) u = 0 := by
    rw [←hu, map_add, bil_diag, bil_eq, h]
    simp
  have h2 : bil (stdBasis i') u = 0 := by
    rw [←hu, map_add, bil_eq, M.symmetric i' i, h]
    simp
  have h3 : (geomRepAux i * geomRepAux i') u = u := by
    rw [LinearEquiv.mul_apply]
    nth_rw 2 [geomRepAux_apply]
    rw [h2, mul_zero, zero_smul, sub_zero, geomRepAux_apply, h1, mul_zero, zero_smul, sub_zero]
  have h4 : (geomRepAux i * geomRepAux i') (stdBasis i) = 2 • u + stdBasis i := by
    rw [LinearEquiv.mul_apply, ←hu]
    simp only [geomRepAux_apply, bil_eq, mul_neg, neg_smul, sub_neg_eq_add, map_add,
      map_smul, smul_add]
    rw [M.symmetric i' i, h]
    match_scalars <;> simp; ring
  suffices ((geomRepAux i * geomRepAux i') ^ n) (stdBasis i) = (2 * n) • u + stdBasis i ∧
    ((geomRepAux i * geomRepAux i') ^ n) u = u from this.1
  induction n with
  | zero => simp
  | succ n ih =>
      constructor
      · rw [pow_succ, LinearEquiv.mul_apply, h4, map_add, ih.1, map_nsmul, ih.2]
        match_scalars <;> ring
      · rw [pow_succ, LinearEquiv.mul_apply, h3, ih.2]

theorem orderOf_geomRepAux_mul_geomRepAux₀ (h : M i i' = 0) :
  orderOf (geomRepAux i * geomRepAux i') = 0 := by
  rw [orderOf_eq_zero_iff']
  intro n hn h2
  have h3 := LinearEquiv.congr_fun h2 (stdBasis i)
  rw [geomRepAux_mul_geomRepAux_pow₀ i i' h n] at h3
  simp only [smul_add, LinearEquiv.coe_one, id_eq, add_eq_right] at h3
  have h4 : i ≠ i' := by
    intro heq
    rw [heq] at h
    simp at h
  unfold stdBasis at h3
  simp only [coe_basisSingleOne, smul_single, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    mul_one] at h3
  rw [Finsupp.ext_iff] at h3
  specialize h3 i
  simp [h4] at h3
  lia

end infinite_order

section finite_order

variable (i i' : B W) [Fact (M i i' ≥ 2)]

theorem index_ne : i ≠ i' := by
  have h := (inferInstance : Fact (M i i' ≥ 2)).out
  intro heq
  subst heq
  simp at h

open Classical in
def e : ({i, i'} : Set (B W)) ≃ Fin 2 where
  toFun := fun x => if x.val = i then 0 else 1
  invFun
  | 0 => ⟨i, by tauto⟩
  | 1 => ⟨i', by tauto⟩
  left_inv x := by grind
  right_inv
  | 0 => by simp
  | 1 => by
      simp only [ite_eq_right_iff, zero_ne_one, imp_false]
      rw [←ne_eq]
      symm
      apply index_ne

def stdBasisE : Module.Basis (Fin 2) ℝ (E i i') :=
  (Finsupp.basisSingleOne.map (supportedEquivFinsupp {i, i'}).symm).reindex (e i i')

@[simp]
theorem stdBasisE_0 : stdBasisE i i' 0 = stdBasis i :=
  calc
    (((Finsupp.basisSingleOne.map (supportedEquivFinsupp {i, i'}).symm).reindex (e i i')) 0).val
    = ((Finsupp.basisSingleOne.map (supportedEquivFinsupp {i, i'}).symm) ((e i i').symm 0)).val
      := by rw [Module.Basis.reindex_apply]
    _ = stdBasis i := by rw [Module.Basis.map_apply]; simp [stdBasis, e]

@[simp]
theorem stdBasisE_1 : stdBasisE i i' 1 = stdBasis i' :=
  calc
    (((Finsupp.basisSingleOne.map (supportedEquivFinsupp {i, i'}).symm).reindex (e i i')) 1).val
    = ((Finsupp.basisSingleOne.map (supportedEquivFinsupp {i, i'}).symm) ((e i i').symm 1)).val
      := by rw [Module.Basis.reindex_apply]
    _ = stdBasis i' := by rw [Module.Basis.map_apply]; simp [stdBasis, e]

instance : FiniteDimensional ℝ (E i i') := (stdBasisE i i').finiteDimensional_of_finite

theorem finrank_E_eq_two : Module.finrank ℝ (E i i') = 2 := by
  rw [Module.finrank_eq_card_basis (stdBasisE i i')]
  apply Fintype.card_fin

instance : Fact (Module.finrank ℝ (E i i') = 2) where
  out := finrank_E_eq_two i i'

theorem E_sup_orthogonal : E i i' ⊔ (E i i').orthogonalBilin bil = ⊤ := by
  apply sup_orthogonal_eq_top _ bil_isSymm (bil_restrict_E_nonneg i i')
  rw [bil_restrict_E_nondegenerate_iff i i' (index_ne i i')]
  have := (inferInstance : Fact (M i i' ≥ 2)).out
  lia

theorem orderOf_geomRepAux_mul_geomRepAux_eq_orderOf_restrict (m : ℕ) :
  (geomRepAux i * geomRepAux i') ^ m = 1
  ↔ (geomRepAux i * geomRepAux i').restrict (geomRepAux_E_2 i i') ^ m = 1 := by
  simp only [LinearEquiv.coe_toLinearMap_mul]
  rw [Module.End.pow_restrict]
  constructor
  · intro h2
    ext ⟨x, hx⟩ : 1
    rw [LinearMap.restrict_apply]
    simp only [Module.End.one_apply, Subtype.mk.injEq]
    rw [Module.End.pow_apply]
    have := LinearEquiv.congr_fun h2 x
    rwa [LinearEquiv.pow_apply] at this
  · intro h2
    apply LinearEquiv.ext
    intro z
    simp only [LinearEquiv.coe_one, id_eq]
    have h3 := E_sup_orthogonal i i'
    rw [Submodule.sup_eq_top_iff] at h3
    have ⟨u, hu, v, hv, hz⟩ := h3 z
    rw [hz]
    simp only [map_add]
    congr
    · have := LinearMap.congr_fun h2 ⟨u, hu⟩
      rw [LinearMap.restrict_apply] at this
      simp only [Module.End.one_apply, Subtype.mk.injEq] at this
      rw [Module.End.pow_apply] at this
      rwa [LinearEquiv.pow_apply]
    · clear h2
      induction m with
      | zero => simp
      | succ m ih =>
          rw [pow_succ]
          change ((geomRepAux i * geomRepAux i') ^ m) (geomRepAux i (geomRepAux i' v)) = v
          rw [geomRepAux_E_perp_right i i' v hv, geomRepAux_E_perp_left i i' v hv, ih]

instance : PreInnerProductSpace.Core ℝ (E i i') where
  inner x y := bil.restrict (E i i') x y
  conj_inner_symm x y := by
    simp only [conj_trivial]
    apply bil_isSymm.eq
  re_inner_nonneg := by
    simp only [RCLike.re_to_real]
    exact (bil_restrict_E_nonneg i i').nonneg
  add_left := by simp
  smul_left := by simp

instance : InnerProductSpace.Core ℝ (E i i') where
  definite x h := by
    have h2 := (inferInstance : Fact (M i i' ≥ 2)).out
    change bil.restrict (E i i') x x = 0 at h
    have h3 : (bil.restrict (E i i')).Nondegenerate := by
      rw [bil_restrict_E_nondegenerate_iff]
      · lia
      · intro h3
        simp [h3] at h2
    unfold LinearMap.BilinForm.Nondegenerate at h3
    exact ((LinearMap.BilinForm.nondegenerate_iff (R := ℝ) (M := ↥(E i i')) (bil.restrict (E i i'))
      (bil_restrict_E_nonneg i i').nonneg (LinearMap.BilinForm.isSymm_iff.mp (bil_restrict_E_isSymm i i'))).mp h3 x).mp h

instance : NormedAddCommGroup (E i i') :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (E i i') _ _ _ inferInstance

instance : InnerProductSpace ℝ (E i i') := InnerProductSpace.ofCore inferInstance

open scoped RealInnerProductSpace

@[simp]
theorem norm_stdBasisE_0 : ‖stdBasisE i i' 0‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℝ (E i i')]
  change √((bil.restrict (E i i') (stdBasisE i i' 0) (stdBasisE i i' 0))) = 1
  rw [LinearMap.BilinForm.restrict_apply]
  simp

@[simp]
theorem norm_stdBasisE_1 : ‖stdBasisE i i' 1‖ = 1 := by
  rw [@norm_eq_sqrt_re_inner ℝ (E i i')]
  change √((bil.restrict (E i i') (stdBasisE i i' 1) (stdBasisE i i' 1))) = 1
  rw [LinearMap.BilinForm.restrict_apply]
  simp

@[simp]
theorem inner_stdBasisE_0_1 : ⟪stdBasisE i i' 0, stdBasisE i i' 1⟫ = -cos (π / M i i') := by
  simp [inner]

theorem oangle_stdBasisE : ∃ (o : Orientation ℝ (E i i') (Fin 2)),
  o.oangle (stdBasisE i i' 0) (stdBasisE i i' 1) = Angle.coe (π - π / M i i') := by
  let o := (stdBasisE i i').orientation
  have h2 := o.inner_eq_norm_mul_norm_mul_cos_oangle (stdBasisE i i' 0) (stdBasisE i i' 1)
  symm at h2
  simp only [Fin.isValue, inner_stdBasisE_0_1, norm_stdBasisE_0, norm_stdBasisE_1, mul_one,
    one_mul] at h2
  rw [←cos_pi_sub, Angle.cos_eq_real_cos_iff_eq_or_eq_neg] at h2
  cases h2 with
  | inl h2 =>
      exists o
  | inr h2 =>
      exists -o
      rw [Orientation.oangle_neg_orientation_eq_neg, h2, neg_neg]

theorem restrict_geomRepAux_left_eq_reflect :
  (geomRepAux i).restrict (geomRepAux_E_left i i') = reflect (norm_stdBasisE_0 i i') := by
  ext x : 1
  rw [@LinearMap.restrict_apply (hf := geomRepAux_E_left i i')]
  simp only [LinearEquiv.coe_coe]
  rw [reflect_apply, ←Subtype.coe_inj]
  simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, stdBasisE_0]
  rw [geomRepAux_apply]
  congr 3
  change (bil (stdBasis i)) x.val = bil.restrict (E i i') (stdBasisE i i' 0) x
  rw [LinearMap.BilinForm.restrict_apply, stdBasisE_0]
  rfl

theorem restrict_geomRepAux_right_eq_reflect :
  (geomRepAux i').restrict (geomRepAux_E_right i i') = reflect (norm_stdBasisE_1 i i') := by
  ext x : 1
  rw [@LinearMap.restrict_apply (hf := geomRepAux_E_right i i')]
  simp only [LinearEquiv.coe_coe]
  rw [reflect_apply, ←Subtype.coe_inj]
  simp only [Fin.isValue, AddSubgroupClass.coe_sub, SetLike.val_smul, stdBasisE_1]
  rw [geomRepAux_apply]
  congr 3
  change bil (stdBasis i') x.val = bil.restrict (E i i') (stdBasisE i i' 1) x
  rw [LinearMap.BilinForm.restrict_apply, stdBasisE_1]
  rfl

theorem restrict_geomRepAux_mul_geomRep_aux_eq_rotate : ∃ (o : Orientation ℝ (E i i') (Fin 2)),
  (geomRepAux i * geomRepAux i').restrict (geomRepAux_E_2 i i')
  = (o.rotation (2 * π / M i i' : ℝ)).toLinearMap := by
  have h := (inferInstance : Fact (M i i' ≥ 2)).out
  have ⟨o, ho⟩ := oangle_stdBasisE i i'
  exists o
  rw [restrict_geomRepAux_mul, restrict_geomRepAux_left_eq_reflect,
    restrict_geomRepAux_right_eq_reflect]
  simp only [Fin.isValue, LinearEquiv.comp_coe, LinearEquiv.toLinearMap_inj]
  rw [reflect_reflect o, Orientation.oangle_rev, ho, ←mul_div]
  conv in 2 • -Angle.coe (π - π / M i i') =>
    rw [Angle.coe_sub, smul_neg, smul_sub, neg_sub, ←Angle.coe_nsmul]
    simp
  rfl

theorem orderOf_geomRepAux_mul_geomRepAux₂ : orderOf (geomRepAux i * geomRepAux i') = M i i' := by
  have h := (inferInstance : Fact (M i i' ≥ 2)).out
  have ⟨o, ho⟩ := restrict_geomRepAux_mul_geomRep_aux_eq_rotate i i'
  have h2 := order_rotation_two_pi_div o (M i i') (by lia)
  rw [orderOf_eq_iff (by lia)] at h2 ⊢
  have rot_pow : ∀ (m : ℕ) (x : E i i'), (o.rotation (Angle.coe (2 * π / M i i')) ^ m) x
    = (⇑(o.rotation (Angle.coe (2 * π / M i i'))))^[m] x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
        rw [add_comm, pow_add, iterate_add, comp_apply, ←ih]
        rfl
  constructor
  · rw [orderOf_geomRepAux_mul_geomRepAux_eq_orderOf_restrict, ho]
    ext x : 1
    rw [Module.End.one_apply, Module.End.pow_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, ←rot_pow, h2.1]
    rfl
  · intro m hm1 hm2 h3
    apply h2.2 m hm1 hm2
    rw [orderOf_geomRepAux_mul_geomRepAux_eq_orderOf_restrict, ho] at h3
    ext x : 1
    have : ((o.rotation (Angle.coe (2 * π / M i i'))).toLinearEquiv.toLinearMap ^ m) x = x := by
      simp_all only [ge_iff_le, LinearEquiv.coe_toLinearMap_mul, ne_eq, Module.End.one_apply]
    rw [Module.End.pow_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv] at this
    nth_rw 2 [←this]
    apply rot_pow

end finite_order

theorem geomRepAux_liftable : (@M W).IsLiftable geomRepAux := by
  intro i i'
  rcases (show M i i' = 0 ∨ M i i' = 1 ∨ M i i' ≥ 2 by lia) with h | h | h
  · rw [h, pow_zero]
  · rw [h, ←(M.off_diagonal i i').mtr h]
    ext : 1
    apply geomRepAux_involutive i
  · have : Fact (M i i' ≥ 2) := { out := h }
    rw [←orderOf_geomRepAux_mul_geomRepAux₂ i i']
    apply pow_orderOf_eq_one

/-- The geometric representation -/
def geomRep : W →* (V W ≃ₗ[ℝ] V W) := cs.lift ⟨geomRepAux, geomRepAux_liftable⟩

theorem geomRep_simple (i : B W) : geomRep (cs.simple i) = geomRepAux i := cs.lift_apply_simple ..

theorem geomRep_simple_apply (i : B W) (x : V W) :
  geomRep (cs.simple i) x = x - (2 * bil (stdBasis i) x) • stdBasis i := by
  rw [geomRep_simple]
  rfl

theorem orderOf_geomRep_simple_mul_simple (i i' : B W) :
  orderOf (geomRep (cs.simple i * cs.simple i')) = M i i' := by
  rw [map_mul, geomRep_simple, geomRep_simple]
  rcases (show M i i' = 0 ∨ M i i' = 1 ∨ M i i' ≥ 2 by lia) with h | h | h
  · rw [h, orderOf_geomRepAux_mul_geomRepAux₀ i i' h]
  · rw [h, orderOf_geomRepAux_mul_geomRepAux₁ i i' h]
  · have : Fact (M i i' ≥ 2) := { out := h }
    exact orderOf_geomRepAux_mul_geomRepAux₂ i i'

theorem orderOf_simple_mul_simple (i i' : B W) : orderOf (cs.simple i * cs.simple i') = M i i' := by
  apply dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [cs.simple_mul_simple_pow]
  · rw [←orderOf_geomRep_simple_mul_simple]
    apply orderOf_map_dvd

theorem simple_inj : Injective ((@cs W).simple) := by
  intro i i'
  rw [←cs.inv_simple, inv_eq_iff_mul_eq_one, ←orderOf_eq_one_iff, orderOf_simple_mul_simple]
  exact (M.off_diagonal i i').mtr

theorem finite_generating_set [Finite W] : Finite (B W) := Finite.of_injective _ simple_inj

end

end Coxeter


end

section
/- Adapted from Ming Yean Lim, lean-coxeter, under Apache-2.0. -/
namespace Coxeter
open List Function CoxeterSystem CoxeterGroup
variable {W : Type*} [CoxeterGroup W]
theorem lifting_property {u w : W} {i : B W}
  (h1 : u ≤ w) (h2 : cs.IsLeftDescent w i) (h3 : ¬ cs.IsLeftDescent u i) :
  u ≤ cs.simple i * w ∧ cs.simple i * u ≤ w := by
  have ⟨ω, hω1, hω2⟩ := cs.exists_isReduced (cs.simple i * w)
  have h4 : cs.IsReduced (i :: ω) := by
    rwa [isReduced_cons hω1, ←hω2, ←isLeftDescent_iff_not_isLeftDescent_mul]
  rw [←eq_inv_mul_iff_mul_eq, inv_simple, ←wordProd_cons] at hω2
  have ⟨⟨μ, hμ1, hμ2⟩, hsub⟩ := exists_reduced_subword_of_le ⟨i :: ω, h4, hω2⟩ h1
  dsimp at hsub
  match μ, hsub with
  | [], _ =>
      rw [hμ2, wordProd_nil, mul_one]
      refine ⟨bot_le, le_of_reduced_subword ⟨[i], ⟨isReduced_singleton i, ?_⟩⟩ ⟨i :: ω, ⟨h4, hω2⟩⟩
        (Sublist.cons_cons _ (nil_sublist _))⟩
      rw [wordProd_singleton]
  | j :: μ, Sublist.cons _ hsub =>
      refine ⟨le_of_reduced_subword ⟨j :: μ, hμ1, hμ2⟩ ⟨ω, hω1, ?_⟩ hsub,
        le_of_reduced_subword ⟨i :: j :: μ, ?_, ?_⟩ ⟨i :: ω, h4, hω2⟩ (Sublist.cons_cons _ hsub)⟩
      · rw [hω2, wordProd_cons, simple_mul_simple_cancel_left]
      · rwa [isReduced_cons hμ1, ←hμ2]
      · rw [wordProd_cons, hμ2]
  | i :: μ, Sublist.cons_cons _ hsub =>
      absurd hμ1
      rwa [not_isReduced_cons, isLeftDescent_iff_not_isLeftDescent_mul, ←wordProd_cons, ←hμ2]
      exact hμ1.drop 1

end Coxeter

end

section

namespace BPProof
open Coxeter Coxeter.CoxeterGroup List
variable {W : Type*} [CoxeterGroup W]
abbrev P (J : Set (B W)) := Subgroup.closure (cs.simple '' J)
def Min (J : Set (B W)) (a : W) := ∀ x ∈ P J, cs.length a ≤ cs.length (a*x)
def Letters (J : Set (B W)) (l : List (B W)) := ∀ i ∈ l, i ∈ J

theorem par_simple {J : Set (B W)} {i} (h : i ∈ J) : cs.simple i ∈ P J :=
  Subgroup.subset_closure ⟨i,h,rfl⟩

theorem par_word {J : Set (B W)} {l} (h : Letters J l) : cs.wordProd l ∈ P J := by
  induction l with
  | nil => simpa using (P J).one_mem
  | cons i l ih =>
    rw [cs.wordProd_cons]
    exact (P J).mul_mem (par_simple (h i (by simp))) (ih fun j hj => h _ (by simp [hj]))

theorem par_expr {J : Set (B W)} {x : W} (hx : x ∈ P J) :
    ∃ l, Letters J l ∧ cs.wordProd l = x := by
  induction hx using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨i,hi,rfl⟩ := h
    exact ⟨[i],by simpa [Letters] using hi, by simp⟩
  | one => exact ⟨[],by simp [Letters],by simp⟩
  | mul x y _ _ h g =>
    obtain ⟨l,hl,rfl⟩ := h
    obtain ⟨k,hk,rfl⟩ := g
    exact ⟨l++k,fun i hi => (List.mem_append.mp hi).elim (hl i) (hk i), cs.wordProd_append ..⟩
  | inv x _ h =>
    obtain ⟨l,hl,rfl⟩ := h
    exact ⟨l.reverse, fun i hi => hl _ (by simpa using hi), by simp⟩

theorem par_reduced {J : Set (B W)} {x : W} (hx : x ∈ P J) :
    ∃ l : ReducedWord x, Letters J l.val := by
  obtain ⟨k,hk,he⟩ := par_expr hx
  obtain ⟨l,hl⟩ := exists_reduced_subword' he.symm
  exact ⟨l,fun i hi => hk _ (hl.subset hi)⟩

theorem exists_factor (J : Set (B W)) (x : W) :
    ∃ a b, Min J a ∧ b ∈ P J ∧ a*b=x := by
  classical
  have h : ∃ n, ∃ y ∈ P J, cs.length (x*y) = n := ⟨_,1,(P J).one_mem,rfl⟩
  obtain ⟨y,hy,he⟩ := Nat.find_spec h
  refine ⟨x*y,y⁻¹,?_,(P J).inv_mem hy,by simp⟩
  intro z hz
  rw [he,mul_assoc]
  exact Nat.find_min' h ⟨y*z,(P J).mul_mem hy hz,rfl⟩

/-- A shortest representative multiplies length-additively by every parabolic element. In the exchange argument, deleting a prefix letter would shorten the representative in its coset. -/
theorem min_add {J : Set (B W)} {a b : W} (ha : Min J a) (hb : b ∈ P J) :
    cs.length (a*b) = cs.length a + cs.length b := by
  obtain ⟨k,hk⟩ := par_reduced hb
  obtain ⟨l,hl,ea⟩ := cs.exists_isReduced a
  have claim (q : List (B W)) (hq : Letters J q) (rq : cs.IsReduced q) :
      cs.IsReduced (l++q) := by
    induction q using List.reverseRecOn with
    | nil => simpa using hl
    | append_singleton q i ih =>
      have hq' : Letters J q := fun j hj => hq j (by simp [hj])
      have hi : i ∈ J := hq i (by simp)
      have r := ih hq' (isReduced_of_append_left rq)
      have hnd : ¬ cs.IsRightDescent (cs.wordProd (l++q)) i := by
        intro hd
        obtain ⟨j,hj,eq⟩ := exchange_property_right hd
        by_cases hjl : j < l.length
        · rw [List.eraseIdx_append_of_lt_length hjl,cs.wordProd_append,cs.wordProd_append] at eq
          let d := cs.wordProd q * cs.simple i * (cs.wordProd q)⁻¹
          have hqmem := par_word hq'
          have hdmem : d ∈ P J := (P J).mul_mem ((P J).mul_mem hqmem (par_simple hi)) ((P J).inv_mem hqmem)
          have ed : a*d = cs.wordProd (l.eraseIdx j) := by
            rw [ea]; simpa [d,mul_assoc] using congrArg (fun z => z * (cs.wordProd q)⁻¹) eq
          have hm := ha d hdmem
          rw [ed,ea,hl] at hm
          have hh := cs.length_wordProd_le (l.eraseIdx j)
          rw [List.length_eraseIdx_of_lt hjl] at hh
          omega
        · rw [List.eraseIdx_append_of_length_le (by omega),cs.wordProd_append,cs.wordProd_append,mul_assoc] at eq
          have ee := mul_left_cancel eq
          have hlen := cs.length_wordProd_le (q.eraseIdx (j-l.length))
          have he : cs.wordProd (q++[i]) = cs.wordProd (q.eraseIdx (j-l.length)) := by
            simpa [cs.wordProd_append] using ee
          rw [←he,rq] at hlen
          simp only [List.length_append,List.length_singleton] at hj hlen
          rw [List.length_eraseIdx_of_lt (by omega)] at hlen
          omega
      change cs.length (cs.wordProd (l ++ (q ++ [i]))) = _
      rw [←List.append_assoc,cs.wordProd_append,cs.wordProd_singleton,cs.not_isRightDescent_iff.mp hnd,r]
      simp [Nat.add_assoc]
  have rr := claim k.val hk k.property.1
  rw [CoxeterSystem.IsReduced,cs.wordProd_append,←ea,k.wordProd_eq,List.length_append,←hl,←ea,k.length_eq] at rr
  exact rr
end BPProof

end

section

namespace BPProof
open Coxeter Coxeter.CoxeterGroup List
variable {W : Type*} [CoxeterGroup W]
theorem p_mono {J K : Set (B W)} (h : J ⊆ K) : P J ≤ P K :=
  Subgroup.closure_mono (Set.image_mono h)

theorem concat_word {a b : W} (u : ReducedWord a) (v : ReducedWord b)
    (h : cs.length (a*b) = cs.length a + cs.length b) :
    cs.IsReduced (u.val++v.val) := by
  simpa [CoxeterSystem.IsReduced,cs.wordProd_append,u.wordProd_eq,v.wordProd_eq,
    u.length_eq,v.length_eq] using h

theorem factor_le {a b : W} (h : cs.length (a*b) = cs.length a + cs.length b) :
    a ≤ a*b ∧ b ≤ a*b := by
  let u : ReducedWord a := Classical.ofNonempty
  let v : ReducedWord b := Classical.ofNonempty
  let z : ReducedWord (a*b) := ⟨u.val++v.val,concat_word u v h, by simp [cs.wordProd_append,u.wordProd_eq,v.wordProd_eq]⟩
  exact ⟨le_of_reduced_subword u z (List.sublist_append_left ..),
    le_of_reduced_subword v z (List.sublist_append_right ..)⟩

theorem factor_unique {J : Set (B W)} {a b c d : W} (ha : Min J a) (hc : Min J c)
    (hb : b ∈ P J) (hd : d ∈ P J) (he : a*b=c*d) : a=c ∧ b=d := by
  have eq1 : a * (b*d⁻¹) = c := by rw [←mul_assoc,he]; simp
  have eq2 : c * (d*b⁻¹) = a := by rw [←mul_assoc,←he]; simp
  have h1 := min_add ha ((P J).mul_mem hb ((P J).inv_mem hd))
  have h2 := hc _ ((P J).mul_mem hd ((P J).inv_mem hb))
  rw [eq1] at h1
  rw [eq2] at h2
  have hz : cs.length (b*d⁻¹) = 0 := by omega
  have e := mul_inv_eq_one.mp (cs.length_eq_zero_iff.mp hz)
  exact ⟨mul_right_cancel (e ▸ he),e⟩

/-- Every occupied parabolic coset has the same fiber as the identity coset after removing its shortest representative. -/
def Uniform (J : Set (B W)) (w : W) := ∀ a, Min J a → a ≤ w →
    ∀ t ∈ P J, (a*t ≤ w ↔ t ≤ w)

def simple_word (i : B W) : ReducedWord (cs.simple i) :=
  ⟨[i],isReduced_singleton i,by simp⟩

theorem mem_word_iff (i : B W) {x : W} (l : ReducedWord x) :
    i ∈ l.val ↔ cs.simple i ≤ x := by
  constructor
  · intro h
    exact le_of_reduced_subword (simple_word i) l (List.singleton_sublist.mpr h)
  · intro h
    obtain ⟨v,hv⟩ := exists_reduced_subword_of_le l h
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (v.length_eq.trans (cs.length_simple i))
    have eq : cs.simple j = cs.simple i := by simpa [hj] using v.wordProd_eq
    have := simple_inj eq
    rw [hj, this] at hv
    exact List.singleton_sublist.mp hv

theorem par_letters {J : Set (B W)} {x : W} (hx : x ∈ P J) (l : ReducedWord x) :
    Letters J l.val := by
  obtain ⟨k,hk⟩ := par_reduced hx
  exact fun i hi => hk _ ((mem_word_iff i k).mpr ((mem_word_iff i l).mp hi))

theorem par_down {J : Set (B W)} {x y : W} (hx : x ∈ P J) (hy : y ≤ x) : y ∈ P J := by
  let k : ReducedWord y := Classical.ofNonempty
  rw [←k.wordProd_eq]
  obtain ⟨l,hl⟩ := par_reduced hx
  exact par_word fun i hi => hl i ((mem_word_iff i l).mpr (((mem_word_iff i k).mp hi).trans hy))

theorem par_inter {J K : Set (B W)} {x : W} (hx : x ∈ P J) (hy : x ∈ P K) :
    x ∈ P (J ∩ K) := by
  let k : ReducedWord x := Classical.ofNonempty
  rw [←k.wordProd_eq]
  exact par_word fun i hi => ⟨par_letters hx k i hi,par_letters hy k i hi⟩

/-- Strip the J-prefix of an intersection-minimal element, then its K-prefix. The residual factor lies in both parabolics and minimality forces it to be the identity. -/
theorem inter_uniform {J K : Set (B W)} {w : W} (hJ : Uniform J w) (hK : Uniform K w) :
    Uniform (J ∩ K) w := by
  intro a ha haw t ht
  obtain ⟨b,c,hb,hc,e⟩ := exists_factor J a
  obtain ⟨d,f,hd,hf,g⟩ := exists_factor K c
  have hbc := min_add hb hc
  have hdf := min_add hd hf
  have ble := (factor_le hbc).1
  have cle := (factor_le hbc).2
  have fle := (factor_le hdf).2
  rw [g] at fle
  have hfI := par_inter (par_down hc fle) hf
  have hsmall := ha _ ((P _).inv_mem hfI)
  have hh : a*f⁻¹ = b*d := by rw [←e,←g]; group
  rw [hh] at hsmall
  have sub := cs.length_mul_le b d
  rw [e] at hbc ble cle
  rw [g] at hdf
  have ff := cs.length_eq_zero_iff.mp (show cs.length f = 0 by omega)
  have dc : d=c := by simpa [ff] using g
  subst d
  have htJ : t ∈ P J := p_mono Set.inter_subset_left ht
  have htK : t ∈ P K := p_mono Set.inter_subset_right ht
  rw [←e,mul_assoc]
  exact (hJ b hb (ble.trans haw) (c*t) ((P J).mul_mem hc htJ)).trans
    (hK c hd (cle.trans haw) t htK)
end BPProof

end

section

namespace BPProof
open Coxeter Coxeter.CoxeterGroup List
variable {W : Type*} [CoxeterGroup W]

/-- If r and a*r belong to the interval, the same uniform J- or K-fiber tests membership after one more simple generator. -/
theorem neighbor {U L : Set (B W)} {w a r : W} {i : B W} (hLU : L ⊆ U)
    (hL : Uniform L w) (ha : Min U a) (hr : r ∈ P U) (hi : i ∈ L)
    (har : a*r ≤ w) (hrw : r ≤ w) : a*(r*cs.simple i) ≤ w ↔ r*cs.simple i ≤ w := by
  obtain ⟨b,c,hb,hc,e⟩ := exists_factor L r
  have hbc := min_add hb hc
  have hbr := (factor_le hbc).1
  rw [e] at hbr
  have hbU := par_down hr hbr
  have hcU : c ∈ P U := p_mono hLU hc
  have hab := min_add ha hbU
  have harlen := min_add ha hr
  have habmin : Min L (a*b) := by
    intro z hz
    rw [mul_assoc,min_add ha ((P U).mul_mem hbU (p_mono hLU hz)), hab]
    exact Nat.add_le_add_left (hb z hz) _
  have hlen : cs.length ((a*b)*c) = cs.length (a*b) + cs.length c := by
    rw [mul_assoc,e,harlen,hab,←e,hbc,Nat.add_assoc]
  have habw := (factor_le hlen).1
  rw [mul_assoc,e] at habw
  have hcis := (P L).mul_mem hc (par_simple hi)
  have eq1 := hL _ habmin (habw.trans har) _ hcis
  have eq2 := hL _ hb (hbr.trans hrw) _ hcis
  simpa only [←e,mul_assoc] using eq1.trans eq2.symm

/-- Propagate fiber equality from the identity along reduced prefixes in the union parabolic. -/
theorem union_uniform {J K : Set (B W)} {w : W} (hJ : Uniform J w) (hK : Uniform K w) :
    Uniform (J ∪ K) w := by
  intro a ha haw t ht
  obtain ⟨q,hq⟩ := par_reduced ht
  suffices H : ∀ k : List (B W), Letters (J ∪ K) k → cs.IsReduced k →
      (a*cs.wordProd k ≤ w ↔ cs.wordProd k ≤ w) by
    simpa only [q.wordProd_eq] using H q.val hq q.property.1
  intro k
  induction k using List.reverseRecOn with
  | nil =>
    simp only [cs.wordProd_nil,mul_one]
    exact fun _ _ => ⟨fun _ => (bot_le : (⊥ : W) ≤ w),fun _ => haw⟩
  | append_singleton k i ih =>
    intro hu red
    have hk : Letters (J ∪ K) k := fun j hj => hu j (by simp [hj])
    have hi : i ∈ J ∪ K := hu i (by simp)
    have rk := isReduced_of_append_left red
    let r := cs.wordProd k
    let s := cs.simple i
    have hp : r ∈ P (J ∪ K) := par_word hk
    have hps : r*s ∈ P (J ∪ K) := (P _).mul_mem hp (par_simple hi)
    have hrs : cs.length (r*s) = cs.length r + cs.length s := by
      simpa [CoxeterSystem.IsReduced,cs.wordProd_append,r,s,cs.length_simple,rk.eq] using red
    have h1 := (factor_le hrs).1
    have h2 : cs.length ((a*r)*s) = cs.length (a*r) + cs.length s := by
      rw [mul_assoc,min_add ha hps,min_add ha hp,hrs,Nat.add_assoc]
    have h3 := (factor_le h2).1
    rw [mul_assoc] at h3
    have eq : a*r ≤ w ↔ r ≤ w := ih hk rk
    have step (har : a*r ≤ w) (hr : r ≤ w) : a*(r*s) ≤ w ↔ r*s ≤ w := by
      rcases hi with h|h
      · exact neighbor Set.subset_union_left hJ ha hp h har hr
      · exact neighbor Set.subset_union_right hK ha hp h har hr
    rw [cs.wordProd_append,cs.wordProd_singleton]
    constructor
    · intro h
      have hh := h3.trans h
      exact (step hh (eq.mp hh)).mp h
    · intro h
      have hh := h1.trans h
      exact (step (eq.mpr hh) hh).mpr h
end BPProof

end

section

namespace BPProof
open Coxeter Coxeter.CoxeterGroup List OMA.S_arxiv_2512_08168
variable {W : Type} [CoxeterGroup.{0,0} W]

theorem prod_le {u v x y : W} (ht : cs.length (u*v) = cs.length u + cs.length v)
    (hx : x ≤ u) (hy : y ≤ v) : x*y ≤ u*v := by
  let l : ReducedWord u := Classical.ofNonempty
  let k : ReducedWord v := Classical.ofNonempty
  let top : ReducedWord (u*v) := ⟨l.val++k.val,concat_word l k ht, by simp [cs.wordProd_append,l.wordProd_eq,k.wordProd_eq]⟩
  obtain ⟨a,ha⟩ := exists_reduced_subword_of_le l hx
  obtain ⟨b,hb⟩ := exists_reduced_subword_of_le k hy
  obtain ⟨m,hm⟩ := exists_reduced_subword' (show x*y = cs.wordProd (a.val++b.val) by simp [cs.wordProd_append,a.wordProd_eq,b.wordProd_eq])
  exact le_of_reduced_subword m top (hm.trans (ha.append hb))

theorem split_le {u v z : W} (ht : cs.length (u*v) = cs.length u + cs.length v)
    (hz : z ≤ u*v) : ∃ x y, x ≤ u ∧ y ≤ v ∧ x*y=z := by
  let l : ReducedWord u := Classical.ofNonempty
  let k : ReducedWord v := Classical.ofNonempty
  let top : ReducedWord (u*v) := ⟨l.val++k.val,concat_word l k ht, by simp [cs.wordProd_append,l.wordProd_eq,k.wordProd_eq]⟩
  obtain ⟨m,hm⟩ := exists_reduced_subword_of_le top hz
  obtain ⟨a,b,eq,ha,hb⟩ := List.sublist_append_iff.mp hm
  have red := m.property.1
  rw [eq] at red
  refine ⟨cs.wordProd a,cs.wordProd b,le_of_reduced_subword ⟨a,isReduced_of_append_left red,rfl⟩ l ha,
    le_of_reduced_subword ⟨b,isReduced_of_append_right red,rfl⟩ k hb,?_⟩
  rw [←cs.wordProd_append,←eq,m.wordProd_eq]

theorem stable_word {v y : W} (l : List (B W)) (h : ∀ i ∈ l, cs.IsLeftDescent v i)
    (hy : y ≤ v) : cs.wordProd l * y ≤ v := by
  induction l with
  | nil => simpa using hy
  | cons i l ih =>
    have hz := ih fun j hj => h _ (by simp [hj])
    rw [cs.wordProd_cons,mul_assoc]
    by_cases d : cs.IsLeftDescent (cs.wordProd l * y) i
    · exact ((simple_mul_lt_self_iff i _).mpr d).le.trans hz
    · exact (lifting_property hz (h i (by simp)) d).2

theorem one_min (J : Set (B W)) : Min J 1 := fun x _ => by simp

/-- Split a Bruhat subword at the BP factorization. The parabolic part of its prefix uses only left descents of the suffix and preserves the lower interval there. -/
theorem uniform_of_bp {J : Set (B W)} {w : W} (h : IsBPAt cs w J) : Uniform J w := by
  obtain ⟨u,v,rfl,hv,hu,hdes⟩ := h
  have hadd := min_add (J := J) hu hv
  have rect {z : W} (hz : z ≤ u*v) :
      ∃ a b, Min J a ∧ b ∈ P J ∧ a ≤ u ∧ b ≤ v ∧ a*b=z := by
    obtain ⟨x,y,hx,hy,e⟩ := split_le hadd hz
    obtain ⟨a,d,ha,hd,g⟩ := exists_factor J x
    have hh := factor_le (min_add ha hd)
    rw [g] at hh
    obtain ⟨l,hl⟩ := par_reduced hd
    have desc : ∀ i ∈ l.val, cs.IsLeftDescent v i := by
      intro i hi
      have hs := (((mem_word_iff i l).mp hi).trans hh.2).trans hx
      let k : ReducedWord u := Classical.ofNonempty
      exact hdes i (hl i hi) ⟨k.val,k.property.1,k.wordProd_eq,(mem_word_iff i k).mpr hs⟩
    have hdy := stable_word l.val desc hy
    rw [l.wordProd_eq] at hdy
    exact ⟨a,d*y,ha, (P J).mul_mem hd (par_down hv hy),hh.1.trans hx,hdy,by rw [←mul_assoc,g,e]⟩
  intro a ha haw t ht
  obtain ⟨a',b',ha',hb',hau,_,eq⟩ := rect haw
  have qa := factor_unique ha' ha hb' (P J).one_mem (eq.trans (mul_one a).symm)
  obtain ⟨rfl,_⟩ := qa
  constructor
  · intro hat
    obtain ⟨c,d,hc,hd,_,hdv,eq⟩ := rect hat
    have q := factor_unique hc ha hd ht eq
    exact (q.2 ▸ hdv).trans (factor_le hadd).2
  · intro htw
    obtain ⟨c,d,hc,hd,_,hdv,eq⟩ := rect htw
    have q := factor_unique hc (one_min J) hd ht (eq.trans (one_mul t).symm)
    exact prod_le hadd hau (q.2 ▸ hdv)

/-- A supported parabolic generator can be prepended to the suffix inside the identity fiber. Transfer the result to the top fiber and compare lengths. -/
theorem bp_of_uniform {J : Set (B W)} {w : W} (h : Uniform J w) : IsBPAt cs w J := by
  obtain ⟨u,v,hu,hv,e⟩ := exists_factor J w
  refine ⟨u,v,e.symm,hv,hu,?_⟩
  intro i hi hsup
  obtain ⟨k,hkr,hke,hki⟩ := hsup
  let l : ReducedWord u := ⟨k,hkr,hke.symm⟩
  have hs := (mem_word_iff i l).mp hki
  have hadd := min_add hu hv
  have huw := (factor_le hadd).1
  rw [e] at huw
  have hsv := prod_le hadd hs (le_refl v)
  rw [e] at hsv
  have hip := (P J).mul_mem (par_simple hi) hv
  have hx := length_le_of_le ((h u hu huw _ hip).mpr hsv)
  rw [←e,min_add hu hip,hadd] at hx
  have hne := cs.length_simple_mul_ne v i
  omega

end BPProof

end

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_08168.main := by
  intro I W g M cs w J K hJ hK
  letI : Coxeter.CoxeterGroup W := { toGroup := g, B := I, M := M, cs := cs }
  have uJ := BPProof.uniform_of_bp (W := W) (J := J) (w := w) hJ
  have uK := BPProof.uniform_of_bp (W := W) (J := K) (w := w) hK
  exact ⟨BPProof.bp_of_uniform (BPProof.inter_uniform uJ uK),
    BPProof.bp_of_uniform (BPProof.union_uniform uJ uK)⟩
