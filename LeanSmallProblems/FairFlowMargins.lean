module

public import LeanSmallProblems.FairFlowMinimum

/-! The two margins suffice, and every admissible pair of margins lifts
to a matrix. The full matrix is still available as a prescribed input. -/
@[expose] public section
namespace FairMany.PairBlock

variable {I G : Type*} [Fintype I] {k l b : ℕ} {D : I → PairBlock G k}
  {a : I} {q : I → I → ℕ} {r v : I → ℕ}

def Margins (k : ℕ) (a : I) (r v : I → ℕ) (l : ℕ) : Prop :=
  (∑ i, r i) = (∑ i, v i) ∧ (∀ i, r i ≤ 2 * k + 1) ∧ 2 ≤ r a ∧
    (∀ i, (r i = 0 ∨ v i = 0) ∧ v i < r a) ∧
    ∀ i, i ≠ a → need k (r a) (r i) ≤ l

lemma matrix_of_margins (h : Margins k a r v l) :
    ∃ q, (∀ i, ∑ j, q i j = 2 * k + 1) ∧ sent k q = r ∧ incoming q = v := by
  classical
  let e : (Σ i, Fin (r i)) ≃ (Σ i, Fin (v i)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using h.1)
  let f (i j : I) := ∑ x : Fin (r i), if (e ⟨i,x⟩).1 = j then (1 : ℕ) else 0
  have row (i) : ∑ j, f i j = r i := by
    unfold f
    rw [Finset.sum_comm]
    simp
  have col (j) : ∑ i, f i j = v j := by
    let g (x : Σ i, Fin (v i)) := if x.1 = j then (1 : ℕ) else 0
    have t := Fintype.sum_equiv e (fun x ↦ g (e x)) g (fun _ ↦ rfl)
    rw [Fintype.sum_sigma,Fintype.sum_sigma g] at t
    change (∑ i, f i j) = (∑ i, ∑ _ : Fin (v i), if i = j then (1 : ℕ) else 0) at t
    rw [t]
    simp [Finset.sum_const]
  have self (i) : f i i = 0 := by
    rcases (h.2.2.2.1 i).1 with m|m
    · have := (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i)).trans_eq (row i)
      omega
    have := (Finset.single_le_sum (f := fun j ↦ f j i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans_eq (col i)
    omega
  let q i j := f i j + if i = j then 2 * k + 1 - r i else 0
  refine ⟨q,?_,?_,?_⟩
  · intro i
    have := h.2.1 i
    simp [q,Finset.sum_add_distrib,row]
    omega
  · funext i
    have := h.2.1 i
    simp [sent,q,self]
    omega
  funext i
  simp [incoming,q,Finset.sum_add_distrib,col,self]

lemma margin_test (rows : ∀ i, ∑ j, q i j = 2 * k + 1) :
    Margins k a (sent k q) (incoming q) l ↔ Balanced k a q ∧ threshold k a q ≤ l := by
  have total : ∑ i, sent k q i = ∑ i, incoming q i := by
    have hr (i) : sent k q i + q i i = ∑ j, q i j := by
      have := Finset.single_le_sum (f := q i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      unfold sent
      rw [rows i] at this ⊢
      omega
    have hc (i) : incoming q i + q i i = ∑ j, q j i :=
      Nat.sub_add_cancel (Finset.single_le_sum (f := fun j ↦ q j i)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    apply Nat.add_right_cancel (m := ∑ i, q i i)
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    simp_rw [hr,hc]
    exact Finset.sum_comm
  rw [threshold_le]
  exact ⟨fun h ↦ ⟨⟨rows,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩,
    fun h ↦ ⟨total,fun _ ↦ Nat.sub_le _ _,h.1.2.1,h.1.2.2,h.2⟩⟩

theorem Family.margins_iff [Finite G] (d : Family D) (hk : 0 < k) (hl : l ≤ k)
    (hb : 0 < b) :
    (∃ q U X, Network D a U ∧ Counts D U q ∧ sent k q = r ∧ incoming q = v ∧
      Matches D a U X ∧ Partitioned X ∧ Efficient (market D) X ∧
      Observers b l X (contours (market D) X)) ↔ Margins k a r v l := by
  constructor
  · rintro ⟨q,U,X,u,c,rfl,rfl,m,p,po,h⟩
    exact (margin_test (u.rows c)).mpr
      ((d.budget_iff hk hl hb).mp ⟨U,X,u,c,m,p,po,h⟩)
  intro h
  obtain ⟨q,rows,rfl,rfl⟩ := matrix_of_margins h
  obtain ⟨U,X,u,c,m,p,po,f⟩ := (d.budget_iff hk hl hb).mpr ((margin_test rows).mp h)
  exact ⟨q,U,X,u,c,rfl,rfl,m,p,po,f⟩

end FairMany.PairBlock
