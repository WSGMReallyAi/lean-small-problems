module

public import LeanSmallProblems.TopKVoting.Decision

/-! # Simultaneous lower bounds under independent finite budgets

The columns may have either sign. In particular one action can both
deliver a good and consume a resource shared across voters.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseOrders
open Decision

variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]

/-- One-sided version of the moment-image theorem, including signed outputs. -/
theorem dominate [Nonempty J] (v : J → I → ℝ) (x : I → ℝ) :
    (∃ p ∈ simplex J, ∀ i, x i ≤ ∑ j, p j * v j i) ↔
      ∀ c : I → ℝ, (∀ i, 0 ≤ c i) → ∃ j, ∑ i, c i * x i ≤ ∑ i, c i * v j i := by
  classical
  constructor
  · rintro ⟨p,hp,he⟩ c hc
    obtain ⟨j,hj⟩ := (moment_image v (fun i => ∑ t, p t * v t i)).mp
      ⟨p,hp,fun _ => rfl⟩ c
    exact ⟨j,(sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (he i) (hc i)).trans hj⟩
  intro h
  let a (m : J × (I → Bool)) (i : I) :=
    if m.2 i then v m.1 i else min (x i) (v m.1 i)
  have ha (c : I → ℝ) : ∃ m, ∑ i, c i * x i ≤ ∑ i, c i * a m i := by
    let d i := max (c i) 0
    obtain ⟨j,hj⟩ := h d (fun _ => le_max_right _ _)
    let m : J × (I → Bool) := (j,fun i => decide (0 ≤ c i))
    refine ⟨m,sub_nonneg.mp ?_⟩
    have he := sub_nonneg.mpr hj
    rw [← sum_sub_distrib] at he ⊢
    apply he.trans
    refine sum_le_sum fun i _ => ?_
    by_cases hi : 0 ≤ c i
    · simp [a,m,d,hi]
    simp only [a,m,d,decide_eq_true_eq,ite_eq_right hi,max_eq_right (le_of_not_ge hi),
      zero_mul,sub_self]
    exact sub_nonneg.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) (le_of_not_ge hi))
  obtain ⟨p,hp,he⟩ := (moment_image a x).mpr ha
  refine ⟨fun j => ∑ t, p (j,t),⟨fun j => sum_nonneg fun t _ => hp.1 _,?_⟩,?_⟩
  · rw [← Fintype.sum_prod_type p,hp.2]
  intro i
  simp_rw [sum_mul]
  apply (he i).symm.le.trans
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro j _
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hp.1 _)
  unfold a
  split <;> [exact le_rfl; exact min_le_right _ _]

variable (v : J → D → I → ℝ) (w : J → ℝ) (x : I → ℝ)

/-- Absolute books. The action set may contain a zero column for idling. -/
def Funded := ∃ f : J → D → ℝ, (∀ j d, 0 ≤ f j d) ∧
  (∀ j, ∑ d, f j d = w j) ∧ ∀ i, x i ≤ ∑ j, ∑ d, f j d * v j d i

lemma weak (h : Funded v w x) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (M : J → ℝ)
    (hm : ∀ j d, ∑ i, c i * v j d i ≤ M j) :
    ∑ i, c i * x i ≤ ∑ j, w j * M j := by
  obtain ⟨f,hf,hw,hx⟩ := h
  apply (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hx i) (hc i)).trans
  simp only [← hw,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  simp only [mul_left_comm (c _) (f _ _),← mul_sum]
  exact mul_le_mul_of_nonneg_left (hm j d) (hf j d)

/-- Any mixture of signs and any number of side constraints have the same
support-function dual. The row budgets need not sum to one. -/
theorem exact_iff [Nonempty D] (hw : ∀ j, 0 ≤ w j) :
    Funded v w x ↔ ∀ (c : I → ℝ), (∀ i, 0 ≤ c i) → ∀ (M : J → ℝ),
      (∀ j d, ∑ i, c i * v j d i ≤ M j) → ∑ i, c i * x i ≤ ∑ j, w j * M j := by
  classical
  refine ⟨weak v w x,fun h => ?_⟩
  let V (m : J → D) (i : I) := ∑ j, w j * v j (m j) i
  have ht (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) :
      ∃ m, ∑ i, c i * x i ≤ ∑ i, c i * V m i := by
    choose m _ hm using fun j => exists_max_image univ
      (fun d => ∑ i, c i * v j d i) univ_nonempty
    refine ⟨m,(h c hc _ (fun j d => hm j d (mem_univ d))).trans_eq ?_⟩
    simp only [V,mul_sum]
    rw [sum_comm (s := (univ : Finset I))]
    simp only [mul_left_comm (c _) (w _)]
  obtain ⟨p,hp,he⟩ := (dominate V x).mpr ht
  let f (j : J) (d : D) := ∑ m : J → D, if m j = d then p m * w j else 0
  refine ⟨f,fun j d => sum_nonneg fun m _ => ?_,?_,fun i => (he i).trans_eq ?_⟩
  · split
    · exact mul_nonneg (hp.1 m) (hw j)
    exact le_rfl
  · intro j
    unfold f
    rw [sum_comm]
    simp [← sum_mul,hp.2]
  simp only [f,V,sum_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset (J → D)))]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  simp [ite_mul,mul_assoc]

end TopKVoting.SparseOrders
