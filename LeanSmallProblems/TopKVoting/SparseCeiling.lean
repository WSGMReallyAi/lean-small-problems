module

public import LeanSmallProblems.TopKVoting.SparseLines

/-! # Simultaneous upper bound on all local group certificates -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseCeiling
open SparseBlock SparseTerminal SparseAllowance SparseSharing SparseLines

variable {B : Block} {J D : Type} [Fintype J] [Fintype D]

open scoped Classical in
/-- The chosen occurrence on each ballot belongs to a complete
level set of disjoint names. -/
def Partition (B : Block) (t : ℝ) (u : B.V → B.A) :=
  Level B t u ∧ ∀ a ∈ univ.image u, t = ∑ i ∈ univ.filter (fun i => u i = a), B.w i

open scoped Classical in
lemma number {t : ℝ} {u : B.V → B.A} (H : Partition B t u) :
    (univ.image u).card * t = B.W := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_congr rfl H.2).trans ?_
  exact sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem u hi) B.w

variable {v : D → B.V → ℝ} {z : D → B.A → B.V → ℝ}
  {f : D → B.A} (G : ∀ j, Local B (v j))

theorem cut (hlin : Linear B)
    (ha : ∀ j i, 0 < v j i → 0 < B.key i (f j))
    (hz : ∀ j a i, 0 ≤ z j a i) (hc : ∀ a, ∑ j, ∑ i, z j a i ≤ 1)
    (hg : ∀ j a, Covers (names B) (rank B) (v j) a (G j).q (z j a))
    {t : ℝ} {u : B.V → B.A} (ht : 0 < t) (hl : Partition B t u) :
    ∑ j, load B (f j) (v j) (G j).q t ≤ B.W / t := by
  classical
  have h1 (j) := limit (G j) hlin
    (fun i hi => (mem_names B (f j) i).mpr (ha j i hi)) (hg j) (hz j) hl.1
  have h2 (j) : ∑ i, z j (u i) i ≤ ∑ a ∈ univ.image u, ∑ i, z j a i := by
    rw [sum_comm (f := fun a i => z j a i)]
    exact sum_le_sum fun i hi => single_le_sum (fun a _ => hz j a i) (mem_image_of_mem u hi)
  refine (sum_le_sum fun j _ => (h1 j).trans (h2 j)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun a _ => hc a).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (le_div_iff₀ ht).mpr (number hl).le

variable {t d : J → ℝ} {c : ℝ}

open scoped Classical in
lemma basis (f : B.A) (q w)
    (ht : ∀ a, mass B a = c + ∑ j, if t j < mass B a then d j else 0) :
    award B f w q =
    (∑ i, w i) * c + ∑ j, load B f w q (t j) * d j := by
  have he (j) : (∑ a ∈ univ \ small B (t j), q a) * d j =
      ∑ a, q a * (if t j < mass B a then d j else 0) := by
    rw [show univ \ small B (t j) = univ.filter (fun a => t j < mass B a) by
        ext; simp [small],sum_mul,sum_filter]
    simp only [mul_ite,mul_zero]
  have h1 : (∑ a, q a * mass B a) =
      (∑ a, q a) * c + ∑ j, (∑ a ∈ univ \ small B (t j), q a) * d j := by
    simp_rw [he]
    rw [sum_comm (f := fun j a => q a * if t j < mass B a then d j else 0),
      sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum,← mul_add,← ht]
  have h2 : (∑ j, (if t j < mass B f then (∑ i, w i) - ∑ a, q a else 0) * d j) =
      ((∑ i, w i) - ∑ a, q a) * (mass B f - c) := by
    rw [eq_sub_iff_add_eq.mpr (show (∑ j, if t j < mass B f then d j else 0) + c =
      mass B f by rw [add_comm,← ht]) |>.symm, mul_sum]
    simp only [ite_mul,zero_mul,mul_ite,mul_zero]
  unfold award load
  simp only [add_mul,sum_add_distrib]
  rw [h1,h2]
  ring

theorem ceiling (hlin : Linear B)
    (hs : ∀ i, ∑ j, v j i = B.w i)
    (ha : ∀ j i, 0 < v j i → 0 < B.key i (f j))
    (hz : ∀ j a i, 0 ≤ z j a i) (hc : ∀ a, ∑ j, ∑ i, z j a i ≤ 1)
    (hg : ∀ j a, Covers (names B) (rank B) (v j) a (G j).q (z j a))
    (h : ∀ a, mass B a = c + ∑ l, if t l < mass B a then d l else 0)
    (ht : ∀ l, 0 < t l) (hd : ∀ l, 0 ≤ d l)
    (hl : ∀ l, ∃ u, Partition B (t l) u) :
    (∑ j, award B (f j) (v j) (G j).q) ≤ B.W * (c + ∑ l, d l / t l) := by
  simp_rw [fun j => basis (f j) (G j).q (v j) h]
  rw [sum_add_distrib,← sum_mul,sum_comm (f := v),mul_add,mul_sum]
  simp_rw [hs]
  refine add_le_add le_rfl ?_
  rw [sum_comm]
  refine sum_le_sum fun l _ => ?_
  rw [← sum_mul]
  obtain ⟨u,hu⟩ := hl l
  refine (mul_le_mul_of_nonneg_right (cut G hlin ha hz hc hg (ht l) hu) (hd l)).trans_eq ?_
  ring

end TopKVoting.SparseCeiling
