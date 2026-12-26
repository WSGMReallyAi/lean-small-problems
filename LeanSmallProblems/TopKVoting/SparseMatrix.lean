module

public import LeanSmallProblems.TopKVoting.SparseTransport

/-! # One bounded row per possible zero

Adding a vector zero at the common omitted name fixes the minimum gap to
one. Grouping all attacks by one of their zeros, then capping each entry
at two, gives a compact problem with the same value.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseMatrix
open SparseDual SparseDual.Election SparseTransport Decision Mixed Biased Paper TwoOmissions

variable {V S : Type} [Fintype V] [Fintype S] {n k : ℕ} [NeZero n]

abbrev Table (n : ℕ) := Fin n → Fin n → ℝ

def group (x : S → Attack n) (z : S → ℝ) (o : S → Fin n) (j : Fin n) (a : Fin n) :=
  ∑ s, if o s = j then z s * (x s).val a else 0

omit [NeZero n] in
lemma group_sum (x : S → Attack n) (z : S → ℝ) (o : S → Fin n) (a : Fin n) :
    ∑ j, group x z o j a = total x z a := by
  unfold group
  rw [sum_comm]
  simp [total]

variable (E : Election V k n) {x : S → Attack n} {z : S → ℝ} {o : S → Fin n}

def price (Y : Table n) := ∑ j, E.drop (Y j)

lemma group_cost (hz : ∀ s, 0 ≤ z s) :
    price E (group x z o) ≤ E.cost x z := by
  have h (j i) : inversion (E.b i) (group x z o j) ≤
      ∑ s, if o s = j then z s * inversion (E.b i) (x s).val else 0 := by
    apply max_le (sum_nonneg fun s _ => by
      split
      · exact mul_nonneg (hz s) (le_max_left _ _)
      exact le_rfl)
    apply sup'_le
    rintro ⟨a,b⟩ _
    simp only
    split
    next hab =>
      unfold group
      rw [← sum_sub_distrib]
      apply sum_le_sum
      intro s _
      split
      · rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (inversion_ge hab) (hz s)
      simp
    exact sum_nonneg fun s _ => by
      split
      · exact mul_nonneg (hz s) (le_max_left _ _)
      exact le_rfl
  unfold price Election.drop
  refine (sum_le_sum fun j _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h j i) (E.w0 i)).trans ?_
  rw [sum_comm]
  simp only [← mul_sum]
  simp_rw [show ∀ i, (∑ j, ∑ s, if o s = j then z s * inversion (E.b i) (x s).val else 0) =
    ∑ s, z s * inversion (E.b i) (x s).val from fun i => by rw [sum_comm]; simp]
  simp only [Election.cost,Election.drop,mul_sum]
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _)

lemma add_bound (y u : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    E.drop (fun a => y a + c * u a) ≤ E.drop y + c * E.drop u := by
  simp only [Election.drop,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm c,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (E.w0 i)
  have h0 : 0 ≤ inversion (E.b i) y + c * inversion (E.b i) u :=
    add_nonneg (le_max_left _ _) (mul_nonneg hc (le_max_left _ _))
  apply max_le h0
  apply sup'_le
  rintro ⟨a,b⟩ _
  simp only
  split
  next h =>
    linarith only [inversion_ge (x := y) h,mul_le_mul_of_nonneg_left (inversion_ge (x := u) h) hc]
  exact h0

lemma cap (y : Fin n → ℝ) : E.drop (fun a => min (y a) 2) ≤ E.drop y := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (E.w0 i)
  have h0 : 0 ≤ inversion (E.b i) y := le_max_left _ _
  apply max_le h0
  apply sup'_le
  rintro ⟨a,b⟩ _
  simp only
  split
  next h =>
    rw [sub_le_iff_le_add,add_min]
    exact le_min ((min_le_left _ _).trans (sub_le_iff_le_add.mp (inversion_ge h)))
      ((min_le_right _ _).trans (le_add_of_nonneg_left h0))
  exact h0

omit [NeZero n] in
lemma cap_sum (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) {u : ℝ} (hu : u ≤ 2)
    (h : u ≤ ∑ j, y j) : u ≤ ∑ j, min (y j) 2 := by
  by_cases he : ∀ j, y j ≤ 2
  · simpa only [min_eq_left (he _)] using h
  push Not at he
  obtain ⟨j,hj⟩ := he
  exact hu.trans ((min_eq_right hj.le).ge.trans
    (single_le_sum (f := fun j => min (y j) 2)
      (fun a _ => le_min (hy a) (by norm_num)) (mem_univ _)))

def domain : Set (Table n) :=
  {Y | Y ∈ Set.Icc 0 (fun _ _ => 2) ∧ (∀ j, Y j j = 0) ∧
    ∑ j, Y j E.d = 1 ∧ ∀ a, 1 + E.t a ≤ ∑ j, Y j a}

omit [NeZero n] in
lemma asAttacks {Y : Table n} (h : Y ∈ domain E) (j : Fin n) :
    (∀ a, 0 ≤ Y j a) ∧ ∃ a, Y j a = 0 := ⟨h.1.1 j, j, h.2.1 j⟩

theorem compress (hz : ∀ s, 0 ≤ z s) (hd : total x z E.d = 1) {g : ℝ}
    (hg : ∀ a, g ≤ total x z a - E.t a) :
    ∃ Y ∈ domain E, price E Y - 1 ≤ E.cost x z - g := by
  choose o ho using fun s => (x s).property.2
  have hu : 0 ≤ 1 - g := sub_nonneg.mpr (by simpa [hd] using hg E.d)
  let u (j) : ℝ := if j = E.d then 1 - g else 0
  let U (j a) := group x z o j a + u j * E.baseline.val a
  let Y (j a) := min (U j a) 2
  have h₀ (j) : 0 ≤ u j := by unfold u; split <;> first | exact hu | exact le_rfl
  have hU (j a) : 0 ≤ U j a := by
    refine add_nonneg (sum_nonneg fun s _ => ?_) (mul_nonneg (h₀ j) (E.baseline.property.1 _))
    split
    · exact mul_nonneg (hz s) ((x s).property.1 a)
    exact le_rfl
  have hsum (a) : ∑ j, U j a = total x z a + (1 - g) * E.baseline.val a := by
    simp only [U,sum_add_distrib,group_sum,← sum_mul]
    simp [u]
  have hY (a) : 1 + E.t a ≤ ∑ j, Y j a := by
    apply cap_sum _ (fun j => hU j a) (by linarith only [E.t1 a])
    rw [hsum]
    by_cases ha : a = E.d
    · simp [ha,hd,baseline]
    simp only [baseline,ite_eq_right ha]
    linarith only [hg a]
  refine ⟨Y,⟨⟨fun j a => le_min (hU j a) (by norm_num),fun j a => min_le_right _ _⟩,
    ?_,?_,hY⟩,?_⟩
  · intro j
    have h0 : group x z o j j = 0 := by
      apply sum_eq_zero
      intro s _
      split
      next he => rw [← he,ho,mul_zero]
      exact rfl
    simp only [Y,U,h0,zero_add,u,baseline]
    split <;> norm_num
  · refine le_antisymm ((sum_le_sum fun j _ => min_le_left (U j E.d) 2).trans ?_)
      (by simpa using hY E.d)
    simp [hsum,hd,baseline]
  have hp := sum_le_sum (s := univ) fun j _ =>
    (cap E (U j)).trans ((add_bound E (group x z o j) E.baseline.val _ (h₀ j)).trans
      (add_le_add le_rfl (mul_le_of_le_one_right (h₀ j) E.baseline_le)))
  change price E Y ≤ _ at hp
  rw [sum_add_distrib,show ∑ j, u j = 1 - g by simp [u]] at hp
  change price E Y ≤ price E (group x z o) + (1 - g) at hp
  linarith only [hp,group_cost E (x := x) (o := o) hz]

theorem compact_iff {c : ℝ} :
    E.Lower c ↔ ∀ Y ∈ domain E, 1 + c ≤ price E Y := by
  constructor
  · intro h Y hY
    let X (j) : Attack n := ⟨Y j,asAttacks E hY j⟩
    have ht (a) : total X 1 a = ∑ j, Y j a := by simp [total,X]
    obtain ⟨a,ha⟩ := h _ X 1 (fun _ => zero_le_one) ((ht E.d).trans hY.2.2.1)
      (fun a => (le_add_of_nonneg_right (E.t0 a)).trans ((hY.2.2.2 a).trans_eq (ht a).symm))
    have hm : E.cost X 1 = price E Y := by simp [Election.cost,X,price]
    linarith only [ha,hm,hY.2.2.2 a,ht a]
  intro h S _ x z hz hd _
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun a => total x z a - E.t a) univ_nonempty
  obtain ⟨Y,hY,he⟩ := compress E hz hd (fun j => ha j (mem_univ _))
  exact ⟨a,by linarith only [he,h Y hY]⟩

omit [NeZero n] in
lemma compact : IsCompact (domain E) := by
  let A := Set.Icc (0 : Table n) (fun _ _ => 2)
  let B := {Y : Table n | ∀ j, Y j j = 0}
  let C := {Y : Table n | ∑ j, Y j E.d = 1}
  let D := {Y : Table n | ∀ a, 1 + E.t a ≤ ∑ j, Y j a}
  change IsCompact (A ∩ (B ∩ (C ∩ D)))
  apply isCompact_Icc.inter_right
  apply IsClosed.inter
  · unfold B
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) continuous_const
  unfold D
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

omit [NeZero n] in
lemma nonempty (hne : ∃ a, a ≠ E.d) : (domain E).Nonempty := by
  obtain ⟨b,hb⟩ := hne
  let Y (j a) : ℝ := if a = E.d then (if j = b then 1 else 0) else
    (if j = E.d then 2 else 0)
  refine ⟨Y,⟨fun j a => ?_,fun j a => ?_⟩,?_,?_,?_⟩
  · change 0 ≤ Y j a
    unfold Y
    split_ifs <;> norm_num
  · change Y j a ≤ 2
    unfold Y
    split_ifs <;> norm_num
  · intro j
    by_cases hj : j = E.d <;> simp [Y,hj,Ne.symm hb]
  · simp [Y]
  intro a
  by_cases ha : a = E.d
  · simp [ha,Y]
  simp [Y,ha]
  linarith only [E.t1 a]

lemma cont : Continuous (price E) := by
  unfold price Election.drop
  apply continuous_finsetSum
  intro s _
  apply continuous_finsetSum
  intro i _
  apply Continuous.const_mul
  unfold inversion
  apply Continuous.max continuous_const
  apply Continuous.finset_sup'_apply
  rintro ⟨a,b⟩ _
  dsimp only
  split <;> fun_prop

lemma floor (hk : 0 < k) {Y : Table n} (hY : Y ∈ domain E) : 1 ≤ price E Y := by
  have h (i) : 1 ≤ ∑ j, inversion (E.b i) (Y j) := by
    let a := E.b i ⟨0,hk⟩
    refine (le_add_of_nonneg_right (E.t0 a)).trans ((hY.2.2.2 a).trans ?_)
    apply sum_le_sum
    intro j _
    by_cases he : a = j
    · rw [he,hY.2.1]
      exact le_max_left _ _
    have ha : Above (E.b i) a j :=
      Polar.first_above (r := fun _ : Unit => E.b i) (i := ()) hk he
    simpa [hY.2.1 j] using inversion_ge (x := Y j) ha
  unfold price Election.drop
  rw [sum_comm]
  apply E.w1.ge.trans
  apply sum_le_sum
  intro i _
  rw [← mul_sum]
  exact le_mul_of_one_le_right (E.w0 i) (h i)

/-- Simultaneous attainment with a bounded primal table and a single
distribution transported independently to every target. -/
theorem saddle [DecidableEq V] (hk : 0 < k) (hne : ∃ a, a ≠ E.d) :
    ∃ Y ∈ domain E, ∃ q ∈ simplex (Fin n), ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      (∀ s, Ships E q r s) ∧ price E Y - 1 = E.valueAt q - r ∧ E.Lower (price E Y - 1) := by
  obtain ⟨Y,hY,hm⟩ := (compact E).exists_isMinOn (nonempty E hne) (cont E).continuousOn
  have hl : E.Lower (price E Y - 1) := (compact_iff E).mpr fun Z hZ => by
    linarith only [show price E Y ≤ price E Z from hm hZ]
  obtain ⟨q,hq,r,h0,h1,he,hs⟩ :=
    (dual E (sub_nonneg.mpr (floor E hk hY)) hne).mp hl
  exact ⟨Y,hY,q,hq,r,h0,h1,hs,he,hl⟩

end TopKVoting.SparseMatrix
