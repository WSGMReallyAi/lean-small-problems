module
public import LeanSmallProblems.CHSH.SharedBoxColumn

/-! # The two smallest endpoints give the best common row answer

The alphabets of different settings may be different types. The signed
movements of all columns must have one common row marginal. Repeated
values in the endpoint list are counted at their individual indices. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.BoxPrice

section Endpoints

variable {A : Type*} (z : A → ℝ) (i j : A)

def FirstTwo : Prop := i ≠ j ∧ (∀ k, z i ≤ z k) ∧ ∀ k, k ≠ i → z j ≤ z k

variable [Fintype A]

theorem first_two (h : 2 ≤ Fintype.card A) : ∃ i j, FirstTwo z i j := by
  classical
  obtain ⟨i,hi,h0⟩ := exists_min_image univ z
    (card_pos.mp (by rw [card_univ]; omega))
  obtain ⟨j,hj,h1⟩ := exists_min_image (univ.erase i) z
    (card_pos.mp (by rw [card_erase_of_mem hi, card_univ]; omega))
  refine ⟨i,j,(mem_erase.mp hj).1.symm,fun k => h0 k (mem_univ _),?_⟩
  exact fun k hki => h1 _ (mem_erase.mpr ⟨hki, mem_univ _⟩)

def payout (s : ℝ) := s - (∑ k, hinge (z k) s) / 2

theorem pair_upper (h : i ≠ j) (s : ℝ) : payout z s ≤ (z i + z j) / 2 := by
  classical
  have h1 : hinge (z i) s + hinge (z j) s ≤ ∑ k, hinge (z k) s := by
    rw [← sum_pair (f := fun k => hinge (z k) s) h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  unfold payout
  linarith [show s - z i ≤ hinge (z i) s from le_max_left _ _,
    show s - z j ≤ hinge (z j) s from le_max_left _ _]

theorem pair_value (h : FirstTwo z i j) : payout z (z j) = (z i + z j) / 2 := by
  classical
  have he : (∑ k, hinge (z k) (z j)) = z j - z i := by
    rw [sum_eq_single i, hinge, max_eq_left (sub_nonneg.mpr (h.2.1 _))]
    · exact fun k _ hk => max_eq_right (sub_nonpos.mpr (h.2.2 k hk))
    simp
  rw [payout, he]
  ring

end Endpoints

variable {J : Type*} [Fintype J] {I : J → Type*}
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (S : ∀ j, Finset (I j)) (v : ∀ j, I j → ℝ)

def endpoints : J ⊕ J → ℝ
  | .inl j => amount (v j) (S j)
  | .inr j => 2 - amount (v j) (S j)ᶜ

def value (p : ℝ) (y : ∀ j, I j → ℝ) :=
  (∑ j, ∑ i ∈ S j, y j i) - ((Fintype.card J : ℝ) - 1) * p

def feasible (p : ℝ) (y : ∀ j, I j → ℝ) : Prop :=
  ∀ j, (∑ i, y j i) = p ∧ context (v j) (y j) ≤ 1

def base := (Fintype.card J : ℝ) - 1 + ∑ j, low (S j) (v j)

variable (hS : ∀ j, (S j).Nonempty) (hN : ∀ j, (S j)ᶜ.Nonempty)
    (hv : ∀ j, ∑ i, v j i = 0) (hL : ∀ j, variation (v j) ≤ 1)

theorem price_sum (p : ℝ) :
    (∑ j, best (v j) (S j) p) - ((Fintype.card J : ℝ) - 1) * p =
      base S v + payout (endpoints S v) (1 + p) := by
  unfold base payout best
  rw [Fintype.sum_sum_type]
  simp only [endpoints, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_const, card_univ,
    nsmul_eq_mul]
  ring

omit [Fintype J] in
theorem endpoint_range (h : ∀ j, variation (v j) ≤ 1) (k : J ⊕ J) :
    0 ≤ endpoints S v k ∧ endpoints S v k ≤ 2 := by
  cases k with
  | inl j =>
    obtain ⟨ha,hb,hc⟩ := edge_bounds (v j) (S j) (h j)
    exact ⟨ha,hb.trans hc⟩
  | inr j =>
    obtain ⟨ha,hb,hc⟩ := edge_bounds (v j) (S j) (h j)
    exact ⟨ha.trans hb,hc⟩

include hS hN hv hL

/-- At fixed signed binary marginal p, all the column maxima occur together. -/
theorem best_given_mean (p : ℝ) (hp : |p| ≤ 1) :
    IsGreatest {w | ∃ y, feasible v p y ∧ value S p y = w}
      (base S v + payout (endpoints S v) (1 + p)) := by
  rw [← price_sum]
  have hb (j : J) := column_best (v j) (S j) (hS j) (hN j) (hv j) (hL j) hp
  constructor
  · have hex (j : J) : ∃ y : I j → ℝ, ∑ i, y i = p ∧
        ∑ i ∈ S j, y i = best (v j) (S j) p ∧ context (v j) y ≤ 1 := (hb j).1
    choose f hf hg hh using hex
    exact ⟨f, fun j => ⟨hf j, hh j⟩, by unfold value; simp_rw [hg]⟩
  rintro w ⟨y,hy,rfl⟩
  refine sub_le_sub ?_ le_rfl
  exact sum_le_sum fun j _ => (hb j).2 ⟨y j,(hy j).1,rfl,(hy j).2⟩

/-- Exact value and simultaneous attainment for an arbitrary heterogeneous
row, using the raw sum of absolute entries in the definition of context. -/
theorem row_price [Nonempty J] {i j : J ⊕ J} (h : FirstTwo (endpoints S v) i j) :
    IsGreatest {w | ∃ p y, feasible v p y ∧ value S p y = w}
      (base S v + (endpoints S v i + endpoints S v j) / 2) := by
  constructor
  · obtain ⟨ha,hb⟩ := endpoint_range S v hL j
    let p := endpoints S v j - 1
    have hp : |p| ≤ 1 := by rw [abs_le]; unfold p; constructor <;> linarith
    obtain ⟨y,hy,he⟩ := (best_given_mean S v hS hN hv hL p hp).1
    rw [show 1 + p = endpoints S v j by unfold p; ring,
      pair_value (endpoints S v) i j h] at he
    exact ⟨p,y,hy,he⟩
  rintro w ⟨p,y,hy,rfl⟩
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hp := mean_le (v j₀) (y j₀) (hv j₀) (hy j₀).2
  rw [(hy j₀).1] at hp
  exact ((best_given_mean S v hS hN hv hL p hp).2 ⟨y,hy,rfl⟩).trans
    (add_le_add le_rfl (pair_upper _ _ _ h.1 _))

omit hS hN hv hL in
theorem payout_le_mean (hr : 2 ≤ Fintype.card J) (s : ℝ) :
    (Fintype.card J : ℝ) * payout (endpoints S v) s ≤ ∑ j, amount (v j) (S j) := by
  let z := endpoints S v
  have h1 : (∑ _j : J, s) ≤ (∑ j : J, amount (v j) (S j)) +
      ∑ j : J, hinge (z (.inl j)) s := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    have h : s - amount (v j) (S j) ≤ hinge (z (.inl j)) s := le_max_left _ _
    linarith
  have h2 (f : J → J ⊕ J) : 0 ≤ ∑ j, hinge (z (f j)) s :=
    sum_nonneg fun _ _ => le_max_right _ _
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  have hr' : 2 ≤ (Fintype.card J : ℝ) := by exact_mod_cast hr
  change _ * (s - (∑ k, hinge (z k) s) / 2) ≤ _
  rw [Fintype.sum_sum_type]
  linarith [h2 Sum.inr, mul_le_mul_of_nonneg_right hr'
    (add_nonneg (h2 Sum.inl) (h2 Sum.inr))]

theorem row_upper (hr : 2 ≤ Fintype.card J) {p : ℝ} {y : ∀ j, I j → ℝ}
    (hy : feasible v p y) :
    (Fintype.card J : ℝ) * (value S p y - base S v) ≤ ∑ j, amount (v j) (S j) := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card J)
  have hp := mean_le (v j) (y j) (hv j) (hy j).2
  rw [(hy j).1] at hp
  have h := (best_given_mean S v hS hN hv hL p hp).2 ⟨y,hy,rfl⟩
  apply le_trans _ (payout_le_mean S v hr (1 + p))
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem attained [Nonempty J] :
    ∃ i j, FirstTwo (endpoints S v) i j ∧
      IsGreatest {w | ∃ p y, feasible v p y ∧ value S p y = w}
        (base S v + (endpoints S v i + endpoints S v j) / 2) := by
  have h : 2 ≤ Fintype.card (J ⊕ J) := by
    rw [Fintype.card_sum]
    have : 0 < Fintype.card J := Fintype.card_pos
    omega
  obtain ⟨i,j,h⟩ := first_two (endpoints S v) h
  exact ⟨i,j,h,row_price S v hS hN hv hL h⟩

end CHSH.Quantum.Shared.BoxPrice
