module

public import LeanSmallProblems.FairPoolTrade
public import Mathlib.Tactic.Linarith

/-! An odd supply forces a one-unit pair. Its trade with any idle pair
bounds the aggregate amount of private stock that can move. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] {a : I} {h : ℕ}

lemma small_zero (P : PairBlock G k) {A : Set G} (hk : 0 < k) (i : Bool)
    (sm : P.localSize A ≤ k) : P.rank C i A < 1 := by
  have n : P.localSize (P.view C A) ≤ k := by rw [localSize,P.view_private]; exact sm
  apply P.value_zero hk i (A := P.view C A) (by omega)
  intro w
  have t : (P.W i).ncard ≤ P.localSize (P.view C A) :=
    ncard_le_ncard fun _ x ↦ ⟨w x,P.sub _ x⟩
  rw [P.small] at t
  omega

lemma Supply.active (s : Supply D C) (e : Perfect D C X) (hk : 0 < k)
    (h : 0 < take C X a) :
    2 * k + 2 + take C X a ≤ mass X a ∧ mass X a ≤ 4 * k + 2 + take C X a := by
  let S := X (a, true) ∪ X (a, false)
  have pos : (S ∩ C).Nonempty := (ncard_pos (toFinite _)).mp
    (by rw [← take_size e.1.1] at h; exact h)
  have gap := s.has_gap e.1.1 e.2.1 e.2.2 pos
  have sub : S ⊆ (D a).M ∪ C := by
    intro x t
    by_cases u : x ∈ (D a).M
    · exact .inl u
    rcases t with q|q
    · exact .inr (s.no_spare e.1 e.2.1 gap true q u).1
    exact .inr (s.no_spare e.1 e.2.1 gap false q u).1
  obtain ⟨x,m,y⟩ := pos
  obtain ⟨i,q⟩ : ∃ i, x ∈ X (a,i) := m.elim (fun t ↦ ⟨true,t⟩) (fun t ↦ ⟨false,t⟩)
  have r := (s.no_spare e.1 e.2.1 gap i q (fun b ↦ disjoint_left.mp (s.sep a) b y)).2.2
  have big : k < (D a).localSize (X (a,i)) :=
    lt_of_not_ge fun t ↦ r.not_ge (Nat.lt_one_iff.mp (small_zero (C := C) (D a) hk i t)).le
  have both (j) : k < (D a).localSize (X (a,j)) := by
    by_contra! t
    have low := small_zero (C := C) (D a) hk j t
    have le : (D a).pooled C j (X (a,i)) ≤ (D a).pooled C j (X (a,j)) := e.2.2 (a,j) (a,i)
    have := (D a).rank_le le
    have := ((D a).local_tie le (by omega)).1
    omega
  have small := ncard_lt_ncard (show S ∩ (D a).M ⊂ (D a).M from
    ⟨inter_subset_right,fun t ↦ gap (t.trans inter_subset_left)⟩)
  rw [(D a).size] at small
  have lo : 2 * k + 2 ≤ (S ∩ (D a).M).ncard := by
    unfold S
    rw [union_inter_distrib_right,ncard_union_eq
      ((pair_dis e.1.1 a).mono inter_subset_left inter_subset_left)]
    have := both true
    have := both false
    unfold localSize at *
    omega
  have total : (S ∩ (D a).M).ncard + take C X a = mass X a := by
    rw [← take_size e.1.1,← ncard_union_eq
      ((s.sep a).mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
      inter_eq_self_of_subset_left sub]
    exact ncard_union_eq (pair_dis e.1.1 a)
  omega

theorem Supply.odd_bound [Finite I] [Nonempty I] (s : Supply D C)
    (hk : 0 < k) (size : C.ncard = 2 * h + 1) (e : Perfect D C X) :
    h + 1 ≤ 2 * k * (Nat.card I - (h + 2)) := by
  classical
  let := Fintype.ofFinite I
  let R := Finset.univ.filter fun i ↦ take C X i = 0
  let S := Finset.univ \ R
  have idle (i) : i ∈ R ↔ take C X i = 0 := by simp [R]
  have busy (i) : i ∈ S ↔ 0 < take C X i := by simp [S,idle,Nat.pos_iff_ne_zero]
  have cap (i) : take C X i ≤ 2 :=
    Nat.add_le_add (s.at_most_one e i true) (s.at_most_one e i false)
  have split (f : I → ℕ) : (∑ i ∈ S, f i) + ∑ i ∈ R, f i = ∑ i, f i :=
    Finset.sum_sdiff (Finset.subset_univ R)
  have sum : ∑ i ∈ S, take C X i = 2 * h + 1 := by
    have t := split (take C X)
    rw [Finset.sum_eq_zero (s := R) (fun i m ↦ (idle i).mp m),Nat.add_zero] at t
    exact t.trans ((Supply.total_common e.1 C).trans size)
  have low : h + 1 ≤ S.card := by
    have t := Finset.sum_le_sum (s := S) (fun i _ ↦ cap i)
    rw [sum,Finset.sum_const,smul_eq_mul] at t
    omega
  obtain ⟨a,ma,one⟩ : ∃ a ∈ S, take C X a = 1 := by
    by_contra! no
    have t : ∑ i ∈ S, take C X i = ∑ _ ∈ S, 2 := by
      apply Finset.sum_congr rfl
      intro i m
      have := (busy i).mp m
      have := no i m
      have := cap i
      omega
    rw [sum,Finset.sum_const,smul_eq_mul] at t
    omega
  let δ := 4 * k + 3 - mass X a
  obtain ⟨l,u⟩ := s.active e hk (show 0 < take C X a by omega)
  have price : δ ≤ 2 * k := by unfold δ; omega
  have cost : mass X a + δ = 4 * k + 3 := by unfold δ; omega
  have rest := Finset.sum_le_sum (s := S.erase a) (fun i m ↦
    (s.active e hk ((busy i).mp (Finset.mem_erase.mp m).2)).2)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
    Finset.card_erase_of_mem ma] at rest
  have idleCost := Finset.sum_le_sum (s := R)
    (show ∀ i ∈ R, mass X i ≤ 4 * k + 3 + δ from fun i m ↦ by
      have := s.trade_bound e one ((idle i).mp m)
      omega)
  rw [Finset.sum_const,smul_eq_mul] at idleCost
  have all := split (mass X)
  have full : (⋃ i, X i) = univ := eq_univ_of_forall fun x ↦ mem_iUnion.mpr (e.1.2 x)
  rw [total e.1.1,full,ncard_univ,s.goods,size,← Finset.sum_erase_add _ _ ma] at all
  rw [← Finset.sum_erase_add _ _ ma,one] at sum
  have count : S.card + R.card = Nat.card I := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
  have pred : S.card - 1 + 1 = S.card := by omega
  have budget : S.card + δ ≤ R.card * δ := by
    rw [← count] at all
    rw [← pred] at all ⊢
    nlinarith
  have many : 1 ≤ R.card := by
    by_contra! n
    rw [show R.card = 0 by omega,zero_mul] at budget
    omega
  have net : S.card ≤ (R.card - 1) * δ := by
    rw [Nat.sub_mul,one_mul]; omega
  exact low.trans (net.trans (by rw [mul_comm]; exact Nat.mul_le_mul price (by omega)))

end FairMany.PairBlock
