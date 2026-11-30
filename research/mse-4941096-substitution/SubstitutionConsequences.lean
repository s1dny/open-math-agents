import Substitution

namespace DigraphSubstitution

open DigraphTournamentAction

section Power

variable {I X : Type} (succ : I → I) (k : ℕ)

/-- The first through kth forward steps of a function. When the function is
cyclic successor, this gives the kth power of an arbitrary directed cycle. -/
def PowerStep (i j : I) : Prop := ∃ n : ℕ, 0 < n ∧ n ≤ k ∧ j = succ^[n] i

variable (A : CoherentAction (PowerStep succ k) X)

private def forward (x : X) : X := A.move (succ (A.color x)) x

private theorem unit_step (hk : 0 < k) (i : I) : PowerStep succ k i (succ i) :=
  ⟨1, by decide, hk, rfl⟩

private theorem color_forward (hk : 0 < k) (x : X) :
    A.color (forward succ k A x) = succ (A.color x) :=
  A.color_move _ _ (unit_step succ k hk _)

private theorem color_iterate (hk : 0 < k) (x : X) (n : ℕ) :
    A.color ((forward succ k A)^[n] x) = succ^[n] (A.color x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', color_forward succ k A hk, ih,
      Function.iterate_succ_apply']

private theorem long_step (hk : 0 < k) (x : X) (n : ℕ) (hn : n+1 ≤ k) :
    A.move (succ^[n+1] (A.color x)) x = (forward succ k A)^[n+1] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsmall : n + 1 ≤ k := by omega
    let v := succ^[n+1] (A.color x)
    have hav : PowerStep succ k (A.color x) v := ⟨n+1, by omega, hsmall, rfl⟩
    have haw : PowerStep succ k (A.color x) (succ v) :=
      ⟨n+2, by omega, hn, (Function.iterate_succ_apply' succ _ _).symm⟩
    have tri := A.triangle x v (succ v) hav (unit_step succ k hk v) haw
    calc
      A.move (succ^[n+2] (A.color x)) x = A.move (succ v) x := by
        rw [Function.iterate_succ_apply' succ (n+1)]
      _ = A.move (succ v) (A.move v x) := tri.symm
      _ = A.move (succ (A.color ((forward succ k A)^[n+1] x)))
            ((forward succ k A)^[n+1] x) := by
        rw [color_iterate succ k A hk, ← ih hsmall]
      _ = (forward succ k A)^[n+2] x :=
        (Function.iterate_succ_apply' (forward succ k A) _ _).symm

private theorem orbit (hk : 0 < k) {x y : X}
    (p : Relation.ReflTransGen A.Edge x y) : ∃ n : ℕ, y = (forward succ k A)^[n] x := by
  induction p with
  | refl => exact ⟨0,rfl⟩
  | tail _ edge ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨⟨n, hn, hnk, hncolor⟩, hstep⟩ := edge
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    refine ⟨(t+1) + m, ?_⟩
    rw [hncolor, long_step succ k A hk _ t hnk] at hstep
    rw [hstep, hm]
    exact (Function.iterate_add_apply (forward succ k A) (t+1) m x).symm

theorem power_rigid (hk : 0 < k) : Rigid (PowerStep succ k) := by
  intro X A hconn
  classical
  cases isEmpty_or_nonempty X with
  | inl => exact Finite.of_subsingleton
  | inr hn =>
    obtain ⟨x⟩ := hn
    let f := forward succ k A
    obtain ⟨m, hm⟩ := orbit succ k A hk (hconn (f x) x)
    have hper : Function.IsPeriodicPt f (m+1) x := by
      change f^[m+1] x = x
      rw [Function.iterate_succ_apply]
      exact hm.symm
    apply Finite.of_surjective (fun i : Fin (m+1) => f^[i.val] x)
    intro y
    obtain ⟨n, hn⟩ := orbit succ k A hk (hconn x y)
    exact ⟨⟨n % (m+1), Nat.mod_lt _ (by omega)⟩, (hper.iterate_mod_apply n).trans hn.symm⟩

end Power

/-- The earlier root-tournament theorem requires only that a root has a
predecessor and reaches each predecessor through one intermediary. -/
theorem king_tournament_rigid {I : Type} [Finite I] (H : I → I → Prop)
    (hirr : ∀ i, ¬ H i i) (hasym : ∀ i j, H i j → ¬ H j i)
    (htotal : ∀ i j, i ≠ j → H i j ∨ H j i)
    (hpred : ∀ i, ∃ j, H j i)
    (hking : ∀ i j, H j i → ∃ a, H i a ∧ H a j) : Rigid H := by
  intro X A hc
  classical
  cases isEmpty_or_nonempty X with
  | inl => exact Finite.of_subsingleton
  | inr hn =>
    obtain ⟨x⟩ := hn
    let r := A.color x
    have hmid : ∀ j, ∃ a, H j r → H r a ∧ H a j := by
      intro j
      by_cases h : H j r
      · exact (hking r j h).imp fun a ha _ => ha
      · exact ⟨r, fun hj => (h hj).elim⟩
    choose mid hm using hmid
    exact A.finite_of_strong_action hirr hasym htotal mid
      (fun j hj => (hm j hj).1) (fun j hj => (hm j hj).2)
      (hpred r) hc ⟨x, rfl⟩

/-- A source graph cannot have a tight finite base whose coherent actions
are all finite. This uses the exact first/strict-second counts in the
accepted MSE statement. -/
theorem source_excludes_rigid_base {V : Type} [DecidableEq V]
    (out : ℤ → Finset ℤ) (hG : Cover.Source.exampleGraph out)
    (base : V → Finset V) (color : ℤ → V)
    (ht : Cover.Tight base) (hr : Rigid (fun v w => w ∈ base v)) :
    ¬ Cover.LocalCover out base color := by
  intro hcov
  obtain ⟨_, _, hconn, _, htout⟩ := hG
  obtain ⟨A, _, harc⟩ := Cover.exists_coherent_action out base color hcov ht htout
  apply Infinite.not_finite (α := ℤ)
  apply hr _ A
  intro x y
  have p := hconn x y
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (harc _ _ h)

/-- Source-facing obstruction for an arbitrary finite generalized
lexicographic substitution with a rigid outer graph. -/
theorem source_excludes_substitution {I V : Type} [Finite V] [DecidableEq V]
    (H : I → I → Prop) (hn : ∀ i, ∃ j, H i j) (hr : Rigid H)
    (out : ℤ → Finset ℤ) (hG : Cover.Source.exampleGraph out)
    (base : V → Finset V) (color : ℤ → V) (ht : Cover.Tight base)
    (S : Substitution H (fun v w => w ∈ base v)) :
    ¬ Cover.LocalCover out base color :=
  source_excludes_rigid_base out hG base color ht (S.rigid hn hr)

theorem source_excludes_power_substitution {I V : Type} [Finite V] [DecidableEq V]
    (succ : I → I) (k : ℕ) (hk : 0 < k)
    (out : ℤ → Finset ℤ) (hG : Cover.Source.exampleGraph out)
    (base : V → Finset V) (color : ℤ → V) (ht : Cover.Tight base)
    (S : Substitution (PowerStep succ k) (fun v w => w ∈ base v)) :
    ¬ Cover.LocalCover out base color :=
  source_excludes_substitution _ (fun i => ⟨succ i, unit_step succ k hk i⟩)
    (power_rigid succ k hk) out hG base color ht S

/-- Degree-regular finite tournaments and every finite tight substitution
over them are excluded, including those with different graphs in each block. -/
theorem source_excludes_regular_tournament_substitution {I V : Type}
    [Finite I] [DecidableEq I] [Finite V] [DecidableEq V]
    (outer : I → Finset I) (d : ℕ) (hd : 0 < d)
    (hirr : ∀ i, i ∉ outer i) (hasym : ∀ i j, j ∈ outer i → i ∉ outer j)
    (htotal : ∀ i j, i ≠ j → j ∈ outer i ∨ i ∈ outer j)
    (hdegree : ∀ i, (outer i).card = d)
    (out : ℤ → Finset ℤ) (hG : Cover.Source.exampleGraph out)
    (base : V → Finset V) (color : ℤ → V) (ht : Cover.Tight base)
    (S : Substitution (fun i j => j ∈ outer i) (fun v w => w ∈ base v)) :
    ¬ Cover.LocalCover out base color := by
  have hn (i : I) : ∃ j, j ∈ outer i := Finset.card_pos.mp (by rw [hdegree]; exact hd)
  have hk := Cover.regular_predecessor_reachable outer d hirr hasym htotal hdegree
  have hp (i : I) : ∃ j, i ∈ outer j := by
    obtain ⟨j, hj⟩ := hn i
    obtain ⟨a, _, ha⟩ := hk j i hj
    exact ⟨a, ha⟩
  exact source_excludes_substitution _ hn
    (king_tournament_rigid _ hirr hasym htotal hp hk) out hG base color ht S

#print axioms source_excludes_substitution
#print axioms source_excludes_regular_tournament_substitution
#print axioms power_rigid
#print axioms king_tournament_rigid
#print axioms source_excludes_power_substitution
end DigraphSubstitution
