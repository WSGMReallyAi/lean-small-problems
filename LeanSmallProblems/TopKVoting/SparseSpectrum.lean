module

public import LeanSmallProblems.TopKVoting.SparsePairRate
public import LeanSmallProblems.TopKVoting.SparsePairUnion

/-! # Passing from genuine predecessor data to the degree tail -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseSpectrum
open SparseGreedy SparseRegions SparseEdges SparseGraphRate

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h r b c : ℝ}

omit [Fintype V] in
lemma graph (hx : ∀ a, 0 ≤ x a) (hr : 0 < r)
    (hp : ∀ a d, Disjoint (S a) (S d) → 0 < x a → 0 < x d →
      away S x a + away S x d ≤ r)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : ∀ t, 0 < t → t ≤ 1 / 2 →
      ∑ a ∈ univ.filter (fun a => t * r ≤ away S x a), x a ≤ b + c * (rate t - 1)) :
    edges S x ≤ r * (b/2 + c * (constant - 1/2)) := by
  classical
  let M (a d : A) := x a * (if Disjoint (S d) (S a) then x d else 0) / r
  have hM (a d) : 0 ≤ M a d := by
    unfold M
    split
    · exact div_nonneg (mul_nonneg (hx _) (hx _)) hr.le
    simp
  have hs (a d) : M a d = M d a := by
    unfold M
    by_cases hd : Disjoint (S d) (S a)
    · simp [hd,hd.symm,mul_comm]
    simp [hd,show ¬Disjoint (S a) (S d) from fun h => hd h.symm]
  let z a := away S x a / r
  have hw (a) : ∑ d, M a d = x a * z a := by simp only [M,z,← sum_div,← mul_sum,away,mul_div_assoc]
  have he (a d) (hm : 0 < M a d) : z a + z d ≤ 1 := by
    have hd : Disjoint (S d) (S a) := by by_contra hn; simp [M,hn] at hm
    have ha : 0 < x a := (hx a).lt_of_ne (by intro h; simp [M,← h] at hm)
    have hd' : 0 < x d := (hx d).lt_of_ne (by intro h; simp [M,← h] at hm)
    rw [show z a + z d = (away S x a + away S x d)/r by unfold z; rw [add_div]]
    exact (div_le_one hr).mpr (hp a d hd.symm ha hd')
  have hf : ∀ t, 0 < t → t ≤ 1/2 →
      ∑ a ∈ univ.filter (fun a => t ≤ z a), x a ≤ b + c * (rate t - 1) := by
    simpa only [z,le_div_iff₀ hr] using ht
  have hu := SparsePairRate.cap (z:=z) hx (fun a => div_nonneg (degree0 hx S a) hr.le)
    hM hs hw he hb hc hf
  simp only [z,← mul_div_assoc,← sum_div] at hu
  rw [mul_comm]
  exact (div_le_iff₀ hr).mp hu

theorem endpoint_pair (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hw' : 2 * h ≤ ∑ i, w i)
    (a d : A) (had : Disjoint (S a) (S d)) (ha : 0 < x a) (hd : 0 < x d) :
    away S x a + away S x d ≤ SparseDescent.slope h (∑ i, w i) := by
  classical
  have ha' := SparseHigh.mass hk hx hf hh ha
  have hd' := SparseHigh.mass hk hx hf hh hd
  have hu := SparsePairUnion.inclusion hk hw hx hf hh hw' _ _ ha'.le hd'.le
  change 2*h + away S x a + away S x d ≤ _ at hu
  unfold SparseDescent.slope
  by_cases hz : 0 < SparsePairUnion.avoid S x (S a ∪ S d)
  · have hv := SparsePairUnion.complement hk hw hx hf hh hz
    rw [sum_union had] at hv
    linarith only [hv,hu,ha',hd',le_max_left ((∑ i, w i) - 3*h) 0]
  linarith only [hu,hz,le_max_right ((∑ i, w i) - 3*h) 0]

theorem distribution (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) {s : ℝ}
    (hs : 0 < s) (hrt : s ≤ (∑ i, w i) - 2 * h) :
    ∑ a ∈ univ.filter (fun a => s ≤ away S x a), x a ≤
      (∑ i, w i) * ((∑ i, w i) - 2*h - s) / ((∑ i, w i) - h - s) := by
  let t := (∑ i, w i) - h - s
  have ht : h ≤ t := by unfold t; linarith
  have hp : 0 < t := hh.trans_le ht
  have hsub : univ.filter (fun a => s ≤ away S x a) ⊆
      univ.filter (fun a => ∑ i ∈ S a, w i ≤ t) := by
    intro a ha
    have ha' := (mem_filter.mp ha).2
    have ho := SparseEdges.outside hk hw hx hf hh a (hs.trans_le ha')
    exact mem_filter.mpr ⟨mem_univ _,by dsimp [t]; linarith only [ho,ha']⟩
  have hq := SparseReserve.quantile hk hw hx hf hh ht
  refine (sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hx a).trans ?_
  rw [le_div_iff₀ hp]
  dsimp [t] at *
  linarith only [hq]

end TopKVoting.SparseSpectrum
