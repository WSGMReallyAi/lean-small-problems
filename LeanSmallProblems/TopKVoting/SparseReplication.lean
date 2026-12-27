module

public import LeanSmallProblems.TopKVoting.SparseCover
public import LeanSmallProblems.TopKVoting.ReportFraction

/-! # Replication of an arbitrary compact sparse witness

No uniform row-cost assumption. The foreign radius is the local
omitted radius and may depend on the zero. Local excess costs are
nonnegative row by row, so the cost on a reporting subset can be
bounded by the total excess.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseReplication
open SparseDual SparseMatrix SparseCover Ballots Paper Mixed Biased TwoOmissions

variable {V : Type} [Fintype V] {k n N : ℕ} (E : Election V k n)
  (Y : Table n)

def key (i : Fin N × V) (a : Fin N × Fin n) : ℕ :=
  if i.1 = a.1 then rank (E.b i.2) a.2 else k

def radius (s a : Fin N × Fin n) :=
  if s.1 = a.1 then Y s.2 a.2 else Y s.2 E.d

variable [NeZero n]

def localCost (i : V) := ∑ j, inversion (E.b i) (Y j)

def row (i : Fin N × V) (s : Fin N × Fin n) :=
  if i.1 = s.1 then inversion (E.b i.2) (Y s.2) else Y s.2 E.d

variable {E Y}

omit [NeZero n] in
lemma hit (hk : 0 < k) (i : Fin N × V) (a : Fin N × Fin n) :
    key E i a ≤ k - 1 ↔ i.1 = a.1 ∧ a.2 ∈ univ.map (E.b i.2) := by
  by_cases h : i.1 = a.1
  · simp [key,h,seen _ hk]
  simp [key,h,show ¬ k ≤ k-1 by omega]

lemma drop (hk : 0 < k) (hY : Y ∈ domain E) (i : Fin N × V)
    (s a b : Fin N × Fin n) (ha : key E i a ≤ k - 1) (hb : key E i a ≤ key E i b) :
    radius E Y s a - radius E Y s b ≤ row E Y i s := by
  have he := ((hit hk _ _).mp ha).1
  by_cases hs : i.1 = s.1
  · rw [row,ite_eq_left hs,radius,ite_eq_left (hs.symm.trans he)]
    by_cases h : i.1 = b.1
    · rw [radius,ite_eq_left (hs.symm.trans h)]
      simp only [key,ite_eq_left he,ite_eq_left h] at ha hb
      exact rank_drop _ hk _ _ _ ha hb
    rw [radius,ite_eq_right (show s.1 ≠ b.1 from fun hg => h (hs.trans hg))]
    have hd := (original E hk Y hY).missed i.2
    simp only [key,ite_eq_left he] at ha
    exact rank_drop _ hk _ _ _ ha (ha.trans hd.le)
  rw [row,ite_eq_right hs,radius,ite_eq_right (show s.1 ≠ a.1 from fun hg => hs (he.trans hg.symm))]
  exact sub_le_self _ (by unfold radius; split <;> apply hY.1.1)

lemma each (hk : 0 < k) (hY : Y ∈ domain E) (i : V) : 1 ≤ localCost E Y i := by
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

lemma all_cost : ∑ i, E.w i * (localCost E Y i - 1) = price E Y - 1 := by
  simp only [localCost,mul_sub,mul_one,sum_sub_distrib,E.w1,price,Election.drop,mul_sum]
  rw [sum_comm]

omit [NeZero n] in
lemma col (hY : Y ∈ domain E) (a : Fin N × Fin n) :
    (N:ℝ) + E.t a.2 ≤ ∑ s : Fin N × Fin n, (1:ℝ) * radius E Y s a := by
  have he (l : Fin N) :
      (∑ j : Fin n, (1:ℝ) * radius E Y (l,j) a) =
      1 + (if l = a.1 then (∑ j, Y j a.2)-1 else 0) := by
    by_cases h : l = a.1 <;> simp [radius,h,hY.2.2.1]
  rw [Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith only [hY.2.2.2 a.2]

lemma price_row (hY : Y ∈ domain E) (i : Fin N × V) :
    ∑ s : Fin N × Fin n, (1:ℝ) * row E Y i s = (N:ℝ) + (localCost E Y i.2 - 1) := by
  have he (l : Fin N) :
      (∑ j : Fin n, (1:ℝ) * row E Y i (l,j)) =
      1 + (if i.1 = l then localCost E Y i.2 - 1 else 0) := by
    by_cases h : i.1 = l <;> simp [row,h,localCost,hY.2.2.1]
  rw [Fintype.sum_prod_type]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma total (hY : Y ∈ domain E) (N : ℕ) :
    (∑ i : Fin N × V, E.w i.2 * ∑ s, (1:ℝ) * row E Y i s) =
      N * ((N:ℝ) + (price E Y - 1)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [price_row hY]
  simp only [mul_add,sum_add_distrib,← sum_mul,E.w1,one_mul,
    all_cost,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma subset (hk : 0 < k) (hY : Y ∈ domain E) (a : Fin N × Fin n) :
    (∑ i : Fin N × V, E.w i.2 * (if key E i a ≤ k-1 then
      ∑ s, (1:ℝ) * row E Y i s else 0)) ≤ N * E.t a.2 + (price E Y - 1) := by
  let F (i : V) := E.w i * if a.2 ∈ univ.map (E.b i) then
    (N:ℝ) + (localCost E Y i - 1) else 0
  have he (l : Fin N) :
      (∑ i : V, E.w i * (if key E (l,i) a ≤ k-1 then
        ∑ s, (1:ℝ) * row E Y (l,i) s else 0)) =
        if l = a.1 then ∑ i, F i else 0 := by
    simp_rw [price_row hY]
    by_cases h : l = a.1 <;> simp [hit hk,F,h]
  rw [Fintype.sum_prod_type]
  simp only [he,sum_ite_eq',mem_univ,ite_true]
  rw [← all_cost (E := E) (Y := Y),Election.t,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold F
  split
  · exact le_of_eq (by ring)
  simp only [mul_zero,zero_add]
  exact mul_nonneg (E.w0 _) (sub_nonneg.mpr (each hk hY i))

/-- Finite bound, with the mean excess A alone in the error term. -/
theorem realize (hk : 0 < k) (hkn : k ≤ n) (hY : Y ∈ domain E)
    (hN : 0 < N) [NeZero (N * n)] :
    let A := price E Y - 1
    1 + 2 * (((N:ℝ)^2 - A) / (N * (N + A))) ≤ optimal k (N*n) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hA := sub_nonneg.mpr (SparseMatrix.floor E hk hY)
  have card : Fintype.card (Fin N × Fin n) = N*n := by simp
  refine SortedAttack.direct card hk (hkn.trans (Nat.le_mul_of_pos_left _ hN))
    (key E) (k-1) ?_ (radius E Y) (fun i : Fin N × V => E.w i.2) (fun _ => 1)
    (fun i => E.w0 i.2) (fun _ => zero_le_one) ?_ ?_ (row E Y) ?_
    (drop hk hY) (by positivity) (total hY N).le ?_
  · intro i
    refine ⟨⟨fun j => (i.1,E.b i.2 j),fun _ _ he =>
      (E.b i.2).injective (congrArg Prod.snd he)⟩,fun j => ?_⟩
    exact (hit hk _ _).mpr ⟨rfl,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩
  · intro s a
    unfold radius
    split <;> apply hY.1.1
  · intro s
    exact ⟨s,by simp [radius,hY.2.1]⟩
  · intro i s
    unfold row
    split <;> [exact le_max_left _ _; apply hY.1.1]
  intro a
  have hw : ∑ i : Fin N × V, E.w i.2 = (N:ℝ) := by simp [Fintype.sum_prod_type,E.w1]
  rw [hw]
  linarith only [mul_le_mul_of_nonneg_left (col hY a) hn.le,subset hk hY a]

theorem envelope (hk : 0 < k) (hkn : k ≤ n) (hY : Y ∈ domain E) (hN : 0 < N)
    {y : ℝ} (hy : y * N ≤ (k : ℝ) / n) :
    let A := price E Y - 1
    1 + 2 * (((N:ℝ)^2 - A) / (N * (N + A))) ≤ ReportFraction.F (1-y) := by
  let : NeZero (N*n) := ⟨(Nat.mul_pos hN (NeZero.pos n)).ne'⟩
  unfold ReportFraction.F
  rw [sub_sub_cancel]
  apply (realize hk hkn hY hN).trans
  apply le_csSup (ReportFraction.bounded y)
  refine ⟨k,N*n,inferInstance,hk,hkn.trans (Nat.le_mul_of_pos_left _ hN),?_,rfl⟩
  rw [Nat.cast_mul,mul_comm (N:ℝ),← div_div]
  exact (le_div_iff₀ (by exact_mod_cast hN : (0:ℝ) < N)).mpr hy

end TopKVoting.SparseReplication
