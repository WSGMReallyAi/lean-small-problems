module

public import LeanSmallProblems.TopKVoting.SparsePressure

/-! # Exact domain of every reserve test, and a simple way of passing all of them -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePackingTest
open SparseWitness SparsePressure

variable {A V : Type} [Fintype A] [Fintype V]
  (S : A → Finset V) (w : V → ℝ) (h : ℝ) (x : A → ℝ) (F : Finset V)

def Pass :=
  ∀ r : V → ℝ, (∀ i, r i ≤ w i) → (∀ i, i ∉ F → 0 ≤ r i) →
    (∑ a, x a * SparseWitness.hit r h (S a)) ≤ bill w r

open scoped Classical in
def mask (S : A → Finset V) (T : Finset A) (a : A) := if a ∈ T then S a else ∅

variable {S w h x F}

theorem signed (hk : SparseGreedy.History S P k) (hx : ∀ a, 0 ≤ x a)
    (hf : SparseGreedy.Fits S P w h x) (hh : 0 < h) : Pass S w h x F :=
  fun r hr _ => one hk hx hf hh r hr

lemma lower_iff (hx : ∀ a, 0 ≤ x a) (hh : 0 < h) :
    Pass S w h x F ↔ ∀ T, Lower (mask S T) w h F (∑ a ∈ T, x a) := by
  classical
  constructor
  · intro hp T v hv he
    let r i := w i - v i
    have hur (i) : r i ≤ w i := sub_le_self _ (hv i).1
    have hlr (i) (hi : i ∉ F) : 0 ≤ r i := sub_nonneg.mpr ((hv i).2 hi)
    have hz := hp r hur hlr
    have hbill : bill w r = ∑ i, v i := by simp [bill,r,sum_sub_distrib]
    have hsub (a) (ha : a ∈ T) : (∑ i ∈ S a, r i) ≤ h := by
      have h₁ := he a
      rw [mask,ite_eq_left ha] at h₁
      simp only [r,sum_sub_distrib]
      linarith only [h₁]
    rw [hbill] at hz
    refine le_trans ?_ hz
    rw [← show (∑ a, if a ∈ T then x a else 0) = ∑ a ∈ T, x a by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : a ∈ T
    · simp [ha,SparseWitness.hit,hsub a ha]
    simp only [ite_eq_right ha,SparseWitness.hit]
    split <;> simp [hx a]
  intro hp r hr hl
  let T := univ.filter fun a => (∑ i ∈ S a, r i) ≤ h
  let v i := w i - r i
  have hv : Permitted w F v := fun i => ⟨sub_nonneg.mpr (hr i),fun hi => sub_le_self _ (hl i hi)⟩
  have he : Enough (mask S T) w h v := by
    intro a
    by_cases ha : a ∈ T
    · rw [mask,ite_eq_left ha]
      simp only [v,sum_sub_distrib]
      exact sub_le_sub_left (mem_filter.mp ha).2 _
    simp [mask,ha,hh.le]
  have he' := hp T v hv he
  simpa only [SparseWitness.hit,mul_ite,mul_one,mul_zero,bill,← sum_filter] using
    (show ∑ a ∈ T, x a ≤ (∑ i, w i) - ∑ i, r i by simpa [v,sum_sub_distrib] using he')

theorem exact (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a) (hh : 0 < h) :
    Pass S w h x F ↔
    ∀ T, ∃ g, Certificate (mask S T) w h F (∑ a ∈ T, x a) g := by
  rw [lower_iff hx hh]
  simp only [SparsePressure.exact hw hh]

theorem sparse_incidence (hx : ∀ a, 0 ≤ x a) {d : ℝ} (hd : 0 < d)
    (hs : ∀ a, 0 < x a → d * x a ≤ (∑ i ∈ S a, w i) - h)
    (hc : ∀ i, load S (fun _ => 1) i ≤ d) : Pass S w h x F := by
  classical
  intro r hr _
  let v (i : V) := w i - r i
  have hv (i) : 0 ≤ v i := sub_nonneg.mpr (hr i)
  have hb (a) : d * (x a * SparseWitness.hit r h (S a)) ≤ 1 * ∑ i ∈ S a, v i := by
    rw [one_mul,SparseWitness.hit]
    split
    next ha =>
      rw [mul_one]
      rcases (hx a).eq_or_lt with he|he
      · rw [← he,mul_zero]
        exact sum_nonneg fun i _ => hv i
      simp only [v,sum_sub_distrib]
      exact (hs a he).trans (sub_le_sub_left ha _)
    simpa using sum_nonneg (s:=S a) (fun i _ => hv i)
  have hz := sum_le_sum (s:=univ) fun a _ => hb a
  rw [← mul_sum,SparsePressure.transpose] at hz
  apply le_of_mul_le_mul_left _ hd
  refine hz.trans ((sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hc i) (hv i)).trans_eq ?_)
  rw [← sum_mul,mul_comm]
  simp only [v,sum_sub_distrib,bill]

end TopKVoting.SparsePackingTest
