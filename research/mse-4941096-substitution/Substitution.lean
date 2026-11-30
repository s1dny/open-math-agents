import TournamentAction

/-!
# Tight outgoing covers of substituted oriented graphs

Archr's integer digraph problem, MSE 4941096. The earlier tournament-cover
result of vailKAKO supplies the coherent-action interface and the counting
argument that produces it from tightness. Here we prove that arbitrary finite
substitution into the vertices of an outer graph preserves its finiteness
obstruction for strongly connected coherent actions.
-/

namespace DigraphSubstitution

open DigraphTournamentAction

def Strong {X : Type} (R : X → X → Prop) : Prop :=
  ∀ x y, Relation.ReflTransGen R x y

def Rigid {I : Type} (H : I → I → Prop) : Prop :=
  ∀ (X : Type) (A : CoherentAction H X), Strong A.Edge → Finite X

/-- Different blocks see all or none of each other; inside each block arcs
can be arbitrary. The section picks a representative color for each block. -/
structure Substitution {I V : Type} (H : I → I → Prop) (E : V → V → Prop) where
  block : V → I
  rep : I → V
  block_rep : ∀ i, block (rep i) = i
  external : ∀ {u v}, H (block u) (block v) → E u v
  split : ∀ {u v}, E u v → block u = block v ∨ H (block u) (block v)

namespace Substitution

variable {I V X : Type} {H : I → I → Prop} {E : V → V → Prop}
  (S : Substitution H E) (A : CoherentAction E X)

abbrev Slice := {x : X // A.color x = S.rep (S.block (A.color x))}

def label (x : S.Slice A) : I := S.block (A.color x.val)

private theorem rep_arc (x : S.Slice A) (j : I) (h : H (S.label A x) j) :
    E (A.color x.val) (S.rep j) :=
  S.external (by simpa only [label, S.block_rep] using h)

noncomputable def step (j : I) (x : S.Slice A) : S.Slice A := by
  classical
  by_cases h : H (S.label A x) j
  · refine ⟨A.move (S.rep j) x.val, ?_⟩
    rw [A.color_move _ _ (S.rep_arc A x j h), S.block_rep]
  · exact x

theorem step_val (x : S.Slice A) (j : I) (h : H (S.label A x) j) :
    (S.step A j x).val = A.move (S.rep j) x.val := by
  classical
  simp [step, h]

theorem step_label (x : S.Slice A) (j : I) (h : H (S.label A x) j) :
    S.label A (S.step A j x) = j := by
  unfold label
  rw [S.step_val A x j h, A.color_move _ _ (S.rep_arc A x j h), S.block_rep]

private theorem reps_arc {i j : I} (h : H i j) : E (S.rep i) (S.rep j) :=
  S.external (by simpa only [S.block_rep] using h)

noncomputable def sliced : CoherentAction H (S.Slice A) where
  color := S.label A
  move := S.step A
  color_move := S.step_label A
  triangle := by
    intro x a b hxa hab hxb
    have hab' : H (S.label A (S.step A a x)) b := by rwa [S.step_label A x a hxa]
    apply Subtype.ext
    rw [S.step_val A _ _ hab', S.step_val A _ _ hxa, S.step_val A _ _ hxb]
    exact A.triangle x.val _ _ (S.rep_arc A x a hxa) (S.reps_arc hab) (S.rep_arc A x b hxb)
  diamond := by
    intro x a c b hxa hab hxc hcb
    have hab' : H (S.label A (S.step A a x)) b := by rwa [S.step_label A x a hxa]
    have hcb' : H (S.label A (S.step A c x)) b := by rwa [S.step_label A x c hxc]
    apply Subtype.ext
    rw [S.step_val A _ _ hab', S.step_val A _ _ hcb', S.step_val A _ _ hxa, S.step_val A _ _ hxc]
    exact A.diamond x.val _ _ _ (S.rep_arc A x a hxa) (S.reps_arc hab)
      (S.rep_arc A x c hxc) (S.reps_arc hcb)

private theorem step_edge (x : S.Slice A) (j : I) (h : H (S.label A x) j) :
    (S.sliced A).Edge x (S.step A j x) := by
  change H (S.label A x) (S.label A (S.step A j x)) ∧
    S.step A j x = S.step A (S.label A (S.step A j x)) x
  rw [S.step_label A x j h]
  exact ⟨h,rfl⟩

/-- A represented vertex lies one external arc beyond a representative path. -/
def Represented (root : S.Slice A) (y : X) : Prop :=
  ∃ z : S.Slice A, Relation.ReflTransGen (S.sliced A).Edge root z ∧
    H (S.label A z) (S.block (A.color y)) ∧ y = A.move (A.color y) z.val

theorem represented_closed {root : S.Slice A} {x y : X}
    (hx : S.Represented A root x) (hxy : A.Edge x y) : S.Represented A root y := by
  obtain ⟨z, hz, hzx, hxz⟩ := hx
  obtain ⟨hedge, hyx⟩ := hxy
  have ezx : E (A.color z.val) (A.color x) := S.external hzx
  rcases S.split hedge with h | h
  · have hzy := h ▸ hzx
    refine ⟨z, hz, hzy, ?_⟩
    calc
      y = A.move (A.color y) x := hyx
      _ = A.move (A.color y) (A.move (A.color x) z.val) := congrArg _ hxz
      _ = A.move (A.color y) z.val := A.triangle _ _ _ ezx hedge (S.external hzy)
  · let c := S.step A (S.block (A.color x)) z
    have hzc : (S.sliced A).Edge z c := S.step_edge A z _ hzx
    have hc : S.label A c = S.block (A.color x) := S.step_label A z _ hzx
    have hcy : H (S.label A c) (S.block (A.color y)) := hc ▸ h
    have ecy : E (S.rep (S.block (A.color x))) (A.color y) :=
      S.external (by simpa only [S.block_rep] using h)
    refine ⟨c, hz.tail hzc, hcy, ?_⟩
    calc
      y = A.move (A.color y) x := hyx
      _ = A.move (A.color y) (A.move (A.color x) z.val) := congrArg _ hxz
      _ = A.move (A.color y) (A.move (S.rep (S.block (A.color x))) z.val) :=
        A.diamond _ _ _ _ ezx hedge (S.rep_arc A z _ hzx) ecy
      _ = A.move (A.color y) c.val := congrArg _ (S.step_val A z _ hzx).symm

theorem all_represented (hconn : Strong A.Edge) (hn : ∀ i, ∃ j, H i j)
    (root : S.Slice A) (y : X) : S.Represented A root y := by
  obtain ⟨j, hj⟩ := hn (S.label A root)
  let z := S.step A j root
  have hz : S.Represented A root z.val := by
    have hzcolor : A.color z.val = S.rep j := by
      rw [show z.val = A.move (S.rep j) root.val from S.step_val A root j hj]
      exact A.color_move _ _ (S.rep_arc A root j hj)
    refine ⟨root, .refl, ?_, ?_⟩
    · simpa only [hzcolor, S.block_rep] using hj
    · rw [hzcolor]
      exact S.step_val A root j hj
  have p := hconn z.val y
  induction p with
  | refl => exact hz
  | tail _ edge ih => exact S.represented_closed A ih edge

theorem slice_strong (hc : Strong A.Edge) (hn : ∀ i, ∃ j, H i j) :
    Strong (S.sliced A).Edge := by
  intro root y
  obtain ⟨z, hz, hzy, hy⟩ := S.all_represented A hc hn root y.val
  apply hz.tail
  change H (S.label A z) (S.label A y) ∧ y = S.step A (S.label A y) z
  refine ⟨hzy, Subtype.ext ?_⟩
  change y.val = (S.step A (S.block (A.color y.val)) z).val
  rw [S.step_val A z _ hzy, ← y.property]
  exact hy

theorem finite_of_slice [Finite V] [Finite (S.Slice A)] (hc : Strong A.Edge)
    (hn : ∀ i, ∃ j, H i j) : Finite X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => exact Finite.of_subsingleton
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨j, hj⟩ := hn (S.block (A.color x))
    have e : E (A.color x) (S.rep j) := S.external (by simpa only [S.block_rep] using hj)
    let root : S.Slice A := ⟨A.move (S.rep j) x, by rw [A.color_move _ _ e, S.block_rep]⟩
    apply Finite.of_surjective (fun p : S.Slice A × V => A.move p.2 p.1.val)
    intro y
    obtain ⟨z, _, _, hzy⟩ := S.all_represented A hc hn root y
    exact ⟨⟨z, A.color y⟩, hzy.symm⟩

include S in
theorem rigid [Finite V] (hn : ∀ i, ∃ j, H i j) (hH : Rigid H) : Rigid E := by
  intro X A hc
  let _ := hH _ (S.sliced A) (S.slice_strong A hc hn)
  exact S.finite_of_slice A hc hn

end Substitution

#print axioms Substitution.rigid
end DigraphSubstitution
