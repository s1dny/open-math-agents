import OMAStatements.S_mo_211473

/-!
# Balanced prefixes of a binary word
Credit: @s1dny. Source: https://mathoverflow.net/questions/211473

We prove terminal-interval minimality for every finite sample size. A word is
represented by its set of one-bit positions. Splitting at the first sampled
balanced prefix yields a triangular renewal identity with the decreasing kernel
`u n = n.centralBinom / 4^n`. Summation by parts compares prefix sums of
first-hit probabilities with those for the consecutive terminal schedule.
-/

open Finset
namespace BalancedPrefixes

private def box (n : ℕ) := range (2*n)
private def bal (w : Finset ℕ) (s : ℕ) := (w ∩ box s).card = s
private def hit (s : ℕ → ℕ) (k : ℕ) (w : Finset ℕ) := ∃ i < k, bal w (s i)
private def first (s : ℕ → ℕ) (i : ℕ) (w : Finset ℕ) := bal w (s i) ∧ ¬hit s i w
private noncomputable def count (B : Finset ℕ) (P : Finset ℕ → Prop) := by
  classical exact (B.powerset.filter P).card
private noncomputable def prob (n : ℕ) (P : Finset ℕ → Prop) : ℚ :=
  count (box n) P / (4:ℚ)^n
private def u (n : ℕ) : ℚ := n.centralBinom / (4:ℚ)^n

private theorem splitCount (A B : Finset ℕ) (hd : Disjoint A B)
    (P Q : Finset ℕ → Prop) :
    count (A ∪ B) (fun w => P (w ∩ A) ∧ Q (w ∩ B)) = count A P * count B Q := by
  classical
  unfold count
  rw [← card_product]
  symm
  apply card_bij' (fun x _ => x.1 ∪ x.2) (fun w _ => (w ∩ A, w ∩ B))
  · rintro ⟨x,y⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h
    have e₁ : (x ∪ y) ∩ A = x := by
      ext z
      simp only [mem_inter, mem_union]
      by_cases hz : z ∈ x
      · simp [hz, h.1.1 hz]
      · have : z ∈ y → z ∉ A := fun hy ha => Finset.disjoint_left.mp hd ha (h.2.1 hy)
        tauto
    have e₂ : (x ∪ y) ∩ B = y := by
      ext z
      simp only [mem_inter, mem_union]
      by_cases hz : z ∈ y
      · simp [hz, h.2.1 hz]
      · have : z ∈ x → z ∉ B := fun hx => Finset.disjoint_left.mp hd (h.1.1 hx)
        tauto
    simp only [mem_filter, mem_powerset, e₁, e₂]
    exact ⟨union_subset_union h.1.1 h.2.1, by simpa [e₁] using h.1.2, by simpa [e₂] using h.2.2⟩
  · intro w hw
    simp only [mem_filter, mem_powerset] at hw
    obtain ⟨_, ha,hb⟩ := hw
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,ha⟩,
      mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,hb⟩⟩
  · rintro ⟨x,y⟩ h
    simp only [mem_product, mem_filter, mem_powerset] at h
    apply Prod.ext <;> dsimp
    · rw [union_inter_distrib_right, inter_eq_left.mpr h.1.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left h.2.1), union_empty]
    · rw [union_inter_distrib_right, inter_eq_left.mpr h.2.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left h.1.1), empty_union]
  · intro w h
    simp only [mem_filter, mem_powerset] at h
    have hw := h.1
    exact (inter_union_distrib_left _ _ _).symm.trans (inter_eq_left.mpr hw)

private theorem box_mono {a b : ℕ} (h : a ≤ b) : box a ⊆ box b :=
  range_mono (by omega)
private theorem splitBox {a b : ℕ} (h : a ≤ b) (P Q : Finset ℕ → Prop) :
    count (box b) (fun w => P (w ∩ box a) ∧ Q (w ∩ (box b \ box a))) =
      count (box a) P * count (box b \ box a) Q := by
  convert splitCount (box a) (box b \ box a) disjoint_sdiff_self_right P Q using 2
  exact (union_sdiff_of_subset (box_mono h)).symm

private theorem count_ext (B : Finset ℕ) {P Q : Finset ℕ → Prop}
    (h : ∀ w ⊆ B, P w ↔ Q w) : count B P = count B Q := by
  classical
  unfold count
  congr 1
  exact filter_congr fun w hw => h w (mem_powerset.mp hw)

private theorem earlier {a b : ℕ} (h : a ≤ b) (w : Finset ℕ) :
    bal (w ∩ box b) a ↔ bal w a := by
  simp [bal, inter_assoc, inter_eq_right.mpr (box_mono h)]

private theorem preFirst (s : ℕ → ℕ) (i : ℕ) (hs : ∀ j < i, s j ≤ s i) (w : Finset ℕ) :
    first s i (w ∩ box (s i)) ↔ first s i w := by
  simp only [first, hit, earlier (le_refl (s i))]
  have h : (∃ j < i, bal (w ∩ box (s i)) (s j)) ↔ ∃ j < i, bal w (s j) :=
    exists_congr fun j => and_congr_right fun hj => earlier (hs j hj) w
  rw [h]

private theorem count_card (B : Finset ℕ) (k : ℕ) :
    count B (fun w => w.card = k) = B.card.choose k := by
  classical
  unfold count
  rw [← card_powersetCard]
  congr 1
  ext
  simp [and_comm]

private theorem count_true (B : Finset ℕ) : count B (fun _ => True) = 2^B.card := by
  classical simp [count]

private theorem box_diff_card {a b : ℕ} (h : a ≤ b) :
    (box b \ box a).card = 2*(b-a) := by
  rw [card_sdiff_of_subset (box_mono h)]
  simp [box]; omega

private theorem prob_prefix {a b : ℕ} (h : a ≤ b) (P : Finset ℕ → Prop)
    (hP : ∀ w, P (w ∩ box a) ↔ P w) : prob b P = prob a P := by
  have e := splitBox h P (fun _ => True)
  rw [count_true, box_diff_card h] at e
  have eq := count_ext (box b) (P := fun w => P (w ∩ box a) ∧ True) (Q := P)
    fun w _ => by simpa only [and_true] using hP w
  rw [eq] at e
  unfold prob
  rw [e, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
  rw [show (4:ℚ)^b = 4^a * 4^(b-a) by rw [← pow_add]; congr 1; omega]
  norm_num
  field_simp

private theorem prob_bal (n : ℕ) : prob n (fun w => bal w n) = u n := by
  have eq := count_ext (box n) (P := fun w => bal w n) (Q := fun w => w.card = n)
    fun w hw => by simp [bal, inter_eq_left.mpr hw]
  unfold prob
  rw [eq, count_card]
  simp [box, u, Nat.centralBinom]

private theorem factor {a b : ℕ} (h : a ≤ b) (P : Finset ℕ → Prop)
    (hP : ∀ w, P (w ∩ box a) ↔ P w) (hb : ∀ w, P w → bal w a) :
    prob b (fun w => P w ∧ bal w b) = prob a P * u (b-a) := by
  have e := splitBox h P (fun w => w.card = b-a)
  rw [count_card, box_diff_card h] at e
  have eq := count_ext (box b) (P := fun w => P (w ∩ box a) ∧ (w ∩ (box b \ box a)).card = b-a)
    (Q := fun w => P w ∧ bal w b) (by
      intro w hw
      rw [hP]
      apply and_congr_right
      intro hp
      have ha := hb w hp
      have hd : Disjoint (w ∩ box a) (w ∩ (box b \ box a)) :=
        disjoint_sdiff_self_right.mono inter_subset_right inter_subset_right
      have he : (w ∩ box a) ∪ (w ∩ (box b \ box a)) = w := by
        rw [← inter_union_distrib_left, union_sdiff_of_subset (box_mono h), inter_eq_left.mpr hw]
      have hc := card_union_of_disjoint hd
      rw [he] at hc
      unfold bal at ha ⊢
      rw [inter_eq_left.mpr hw]
      omega)
  rw [eq] at e
  unfold prob u
  rw [e, Nat.cast_mul, show (4:ℚ)^b = 4^a * 4^(b-a) by rw [← pow_add]; congr 1; omega]
  unfold Nat.centralBinom
  ring

private theorem prob_partition (s : ℕ → ℕ) (n k : ℕ) (P : Finset ℕ → Prop) :
    prob n (fun w => P w ∧ hit s k w) =
      ∑ i ∈ range k, prob n (fun w => P w ∧ first s i w) := by
  classical
  induction k with
  | zero => simp [prob, count, hit]
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    unfold prob
    rw [← add_div]
    congr 1
    exact_mod_cast (show count (box n) (fun w => P w ∧ hit s (k+1) w) =
        count (box n) (fun w => P w ∧ hit s k w) + count (box n) (fun w => P w ∧ first s k w) from by
      unfold count
      rw [← card_union_of_disjoint]
      · congr 1
        ext w
        simp only [mem_filter, mem_union]
        have : hit s (k+1) w ↔ hit s k w ∨ bal w (s k) := by
          simp only [hit, Nat.lt_succ_iff, Nat.le_iff_lt_or_eq]
          grind
        unfold first
        tauto
      · apply disjoint_left.mpr
        intro w h₁ h₂
        simp only [mem_filter] at h₁ h₂
        exact h₂.2.2.2 h₁.2.2)

private noncomputable def mass (s : ℕ → ℕ) (i : ℕ) : ℚ := prob (s i) (first s i)

/-- Partition a balanced endpoint according to the first sampled balance. -/
private theorem renew (s : ℕ → ℕ) (j : ℕ) (hs : ∀ a b, a ≤ b → b ≤ j → s a ≤ s b) :
    u (s j) = ∑ i ∈ range (j+1), u (s j - s i) * mass s i := by
  have e := prob_partition s (s j) (j+1) (fun w => bal w (s j))
  have hl : (fun w => bal w (s j) ∧ hit s (j+1) w) = (fun w => bal w (s j)) := by
    funext w
    exact propext (and_iff_left_of_imp (fun h => ⟨j, by omega, h⟩))
  rw [hl, prob_bal] at e
  rw [e]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := by simpa using hi
  rw [mul_comm]
  unfold mass
  convert factor (hs i j hij (le_refl _)) (first s i)
    (preFirst s i fun l hl => hs l i hl.le hij) (fun w hw => hw.1) using 2
  funext w
  exact propext and_comm

private theorem total (s : ℕ → ℕ) (n k : ℕ)
    (hs : ∀ a b, a ≤ b → b < k → s a ≤ s b) (hn : ∀ i < k, s i ≤ n) :
    prob n (hit s k) = ∑ i ∈ range k, mass s i := by
  have e := prob_partition s n k (fun _ => True)
  simp only [true_and] at e
  rw [e]
  apply sum_congr rfl
  intro i hi
  exact prob_prefix (hn i (mem_range.mp hi)) _ (preFirst s i fun l hl => hs l i hl.le (mem_range.mp hi))

private theorem u_decreasing : Antitone u := by
  apply antitone_nat_of_succ_le
  intro n
  have he : ((n:ℚ)+1) * ((n+1).centralBinom:ℚ) = 2*(2*n+1)*n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  have hn : (0:ℚ) ≤ n.centralBinom := by positivity
  unfold u
  rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have H : ((n+1).centralBinom:ℚ) ≤ 4*n.centralBinom := by
    apply le_of_mul_le_mul_left (a := (n:ℚ)+1) _ (by positivity)
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right H (show (0:ℚ) ≤ 4^n by positivity)]

/-- The cumulative first-hit mass dominates that for the consecutive schedule. -/
private theorem compare_mass (s r : ℕ → ℕ) (k : ℕ)
    (hmono : ∀ a b, a ≤ b → b < k → s a + (b-a) ≤ s b)
    (hle : ∀ a < k, s a ≤ r a)
    (hr : ∀ a b, a ≤ b → b < k → r b - r a = b-a)
    (hrmono : Monotone r) :
    ∑ i ∈ range k, mass r i ≤ ∑ i ∈ range k, mass s i := by
  suffices H : ∀ l ≤ k, ∑ i ∈ range l, mass r i ≤ ∑ i ∈ range l, mass s i from H k le_rfl
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro hl
    cases l with
    | zero => simp
    | succ j =>
      have hj : j < k := by omega
      let w := fun i => u (j-i)
      have wr : u (r j) = ∑ i ∈ range (j+1), w i • mass r i := by
        rw [renew r j (fun a b hab _ => hrmono hab)]
        apply sum_congr rfl
        intro i hi
        simp [w, hr i j (by simpa using hi) hj, smul_eq_mul]
      have ws : u (s j) ≤ ∑ i ∈ range (j+1), w i • mass s i := by
        rw [renew s j (fun a b hab hb => by have := hmono a b hab (by omega); omega)]
        apply sum_le_sum
        intro i hi
        have hh := hmono i j (by simpa using hi) hj
        exact mul_le_mul_of_nonneg_right (u_decreasing (by omega)) (by unfold mass prob; positivity)
      have hw := wr.symm.le.trans ((u_decreasing (hle j hj)).trans ws)
      rw [sum_range_by_parts w (mass r), sum_range_by_parts w (mass s)] at hw
      simp only [Nat.add_sub_cancel, smul_eq_mul] at hw
      have we : w j = 1 := by simp [w, u]
      rw [we, one_mul, one_mul] at hw
      have hsums : ∑ i ∈ range j, (w (i+1) - w i) * (∑ a ∈ range (i+1), mass r a) ≤
          ∑ i ∈ range j, (w (i+1) - w i) * (∑ a ∈ range (i+1), mass s a) := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        exact mul_le_mul_of_nonneg_left (ih (i+1) (by omega) (by omega))
          (sub_nonneg.mpr (u_decreasing (by omega)))
      linarith

open OMA.S_mo_211473

private def ones {n : ℕ} (w : Fin (2*n) → Bool) : Finset ℕ :=
  (univ.filter fun i => w i = true).map Fin.valEmbedding

private theorem mem_ones {n : ℕ} (w : Fin (2*n) → Bool) (a : ℕ) :
    a ∈ ones w ↔ ∃ h : a < 2*n, w ⟨a,h⟩ = true := by
  simp [ones, Fin.exists_iff, Fin.valEmbedding]

private theorem bits_bal {n : ℕ} (w : Fin (2*n) → Bool) (t : ℕ) :
    BalancedAt w t ↔ bal (ones w) t := by
  unfold BalancedAt bal
  have e : (univ.filter fun i : Fin (2*n) => i.val < 2*t ∧ w i = true).map Fin.valEmbedding =
      ones w ∩ box t := by
    ext a
    simp [mem_ones, box, Fin.exists_iff, Fin.valEmbedding]
    grind
  rw [← e, card_map]

private theorem hit_eq_count (n : ℕ) (s : ℕ → ℕ) (k : ℕ) (T : Finset ℕ)
    (he : ∀ a, a ∈ T ↔ ∃ i < k, s i = a) :
    hitCount n T = count (box n) (hit s k) := by
  classical
  unfold hitCount count
  let bits := fun (w : Finset ℕ) (i : Fin (2*n)) => decide (i.val ∈ w)
  have e : ∀ w ⊆ box n, ones (bits w) = w := by
    intro w hw
    ext a
    simp only [mem_ones, bits, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_range.mp (hw h),h⟩⟩
  have eh (w : Fin (2*n) → Bool) :
      (∃ t ∈ T, BalancedAt w t) ↔ hit s k (ones w) := by
    simp only [he, bits_bal, hit]
    grind
  apply card_bij' (fun w _ => ones w) (fun w _ => bits w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    simp only [mem_filter, mem_powerset]
    refine ⟨?_, (eh w).mp hw⟩
    intro a ha
    obtain ⟨h,_⟩ := (mem_ones w a).mp ha
    exact mem_range.mpr h
  · intro w hw
    simp only [mem_filter, mem_powerset] at hw
    simp only [mem_filter, mem_univ, true_and, eh, e w hw.1, hw.2]
  · intro w _
    funext i
    simp [bits, mem_ones]
  · intro w hw
    simp only [mem_filter, mem_powerset] at hw
    exact e w hw.1

private theorem extremal (n k : ℕ) (hk : k ≤ n) (T : Finset ℕ)
    (hT : T ⊆ Icc 1 n) (hc : T.card = k) :
    hitCount n (terminalTimes n k) ≤ hitCount n T := by
  classical
  let s (i : ℕ) := if h : i < k then T.orderEmbOfFin hc ⟨i,h⟩ else 0
  let r (i : ℕ) := n+1-k+i
  have hs (a b : ℕ) (hab : a ≤ b) (hb : b < k) : s a + (b-a) ≤ s b := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hb' : b < k := by omega
      have gap : s b < s (b+1) := by
        simp only [s, dif_pos hb', dif_pos hb]
        exact (T.orderEmbOfFin hc).strictMono (show (⟨b,hb'⟩ : Fin k) < ⟨b+1,hb⟩ by exact Nat.lt_succ_self _)
      have := ih hb'
      omega
  have sn (i : ℕ) (hi : i < k) : s i ≤ n := by
    simp only [s, dif_pos hi]
    exact (mem_Icc.mp (hT (T.orderEmbOfFin_mem hc _))).2
  have sr (i : ℕ) (hi : i < k) : s i ≤ r i := by
    have h := hs i (k-1) (by omega) (by omega)
    have := sn (k-1) (by omega)
    dsimp [r]
    omega
  have rn (i : ℕ) (hi : i < k) : r i ≤ n := by dsimp [r]; omega
  have rm : Monotone r := by intro a b h; dsimp [r]; omega
  have cmp := compare_mass s r k hs sr (by intros; dsimp [r]; omega) rm
  rw [← total s n k (fun a b hab hb => by have := hs a b hab hb; omega) sn,
    ← total r n k (fun _ _ h _ => rm h) rn] at cmp
  unfold prob at cmp
  have cn := (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < 4^n)).mp cmp
  rw [hit_eq_count n r k _ (by
    intro a
    simp only [terminalTimes, mem_Icc, r]
    constructor
    · intro ⟨lo,hi⟩
      exact ⟨a-(n+1-k), by omega, by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega),
    hit_eq_count n s k _ (by
      intro a
      rw [← Finset.mem_coe, ← T.range_orderEmbOfFin hc]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,i.isLt,by simp [s,i.isLt]⟩
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,by simp [s,hi]⟩)]
  exact_mod_cast cn

end BalancedPrefixes

theorem OMA.solution : type_of% @OMA.S_mo_211473.main := by
  intro t ht
  obtain ⟨N₀,h₀⟩ := exists_nat_ge (t^2)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn' : t^2 ≤ (n:ℝ) := h₀.trans (by exact_mod_cast hn)
  have hs : t ≤ Real.sqrt (n:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n:ℝ)]
  have he : t * Real.sqrt (n:ℝ) ≤ n := by
    simpa [Real.mul_self_sqrt (Nat.cast_nonneg n)] using mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (n:ℝ))
  have hk : ⌊t * Real.sqrt (n:ℝ)⌋₊ ≤ n := by
    simpa using Nat.floor_le_floor he
  exact ⟨hk, BalancedPrefixes.extremal n _ hk⟩
