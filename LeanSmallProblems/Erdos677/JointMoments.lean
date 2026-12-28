module

public import LeanSmallProblems.Erdos677.ParabolicWindow

/-!
# 任意多段共用同一个整数时的位置二阶矩

每个素数和每个区间只选一次命中，所有两两差和整个位置和都用同一组选择。
-/

@[expose] public section
namespace Erdos677.JointMoments
open Finset Real ProjectionCap ParabolicWindow
noncomputable section
variable {m n k a b B D N : ℕ} {S : Finset ℕ}

def pos (N k a p : ℕ) : ℕ := by
  classical
  exact if h : ∃ y ∈ Ioc a (a+k), atom N p ∣ y then h.choose else 0

theorem pos_spec (hd : N ∣ lcmInterval a k) {p : ℕ} (hp : p ∈ N.primeFactors) :
    pos N k a p ∈ Ioc a (a+k) ∧ atom N p ∣ pos N k a p := by
  unfold pos
  rw [dite_eq_left (hit hd hp)]
  exact (hit hd hp).choose_spec

def center (N k a p : ℕ) := (pos N k a p:ℝ) - (a+((k:ℝ)+1)/2)

def moment (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  12 * ∑ p ∈ N.primeFactors, (f p)^2 * wt N p

theorem row (hk : 0 < k) (hm : k ≤ m) (ha : a ≤ m) (hd : N ∣ lcmInterval a k) :
    moment N (center N k a) ≤ ((k:ℝ)^3-k) * height m k + 12*(k:ℝ)^3 := by
  have h := row_bound hk hm ha (pos N k a) (fun _ hp ↦ pos_spec hd hp)
  unfold moment center
  linarith

theorem projected (hk : 0 < k) (hN : 0 < N) (hB : k ≤ B) (ha : a ≤ b)
    (hb : b ≤ D * B) (Y : ℕ → ℕ)
    (hy : ∀ p ∈ N.primeFactors, Y p ∈ Ioc a b ∧ atom N p ∣ Y p)
    {x : ℝ} (hx : 0 ≤ x) (c : ℝ) :
    3*x^2*k^2*log N - (2*x^3*(k:ℝ)^3 + (b-a:ℕ))*height B k - 3*x^2*D*k^3 ≤
      moment N (fun p ↦ (Y p:ℝ) - c) := by
  have h := cap_bound hk hB ha hb Y hy (by positivity : 0 ≤ x*k/2) c
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, total hN] at h
  rw [Nat.cast_sub ha]
  unfold moment
  linarith

theorem diff_ordered (hk : 0 < k) (hN : 0 < N) (hm : m + k ≤ n)
    (ha : N ∣ lcmInterval n k) (hb : N ∣ lcmInterval m k) {x : ℝ} (hx : 0 ≤ x) :
    3*x^2*k^2*log N - (2*x^3*(k:ℝ)^3 + 2*k)*height (n-m) k - 6*x^2*k^3 ≤
      moment N (fun p ↦ center N k n p - center N k m p) := by
  let Y := fun p ↦ pos N k n p - pos N k m p
  have hy : ∀ p ∈ N.primeFactors, Y p ∈ Ioc (n-m-k) (n-m+k) ∧ atom N p ∣ Y p := by
    intro p hp
    obtain ⟨hi,hi'⟩ := pos_spec ha hp
    obtain ⟨hj,hj'⟩ := pos_spec hb hp
    simp only [mem_Ioc] at hi hj
    exact ⟨mem_Ioc.mpr (by unfold Y; omega), Nat.dvd_sub hi' hj'⟩
  have h := projected hk hN (show k ≤ n-m by omega)
    (show n-m-k ≤ n-m+k by omega) (show n-m+k ≤ 2*(n-m) by omega) Y hy hx ((n:ℝ)-m)
  rw [show n-m+k-(n-m-k) = 2*k by omega] at h
  push_cast at h
  refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
  unfold moment
  congr 1
  apply sum_congr rfl
  intro p hp
  have hi := mem_Ioc.mp (pos_spec ha hp).1
  have hj := mem_Ioc.mp (pos_spec hb hp).1
  dsimp only [Y, center]
  rw [Nat.cast_sub (by omega)]
  ring

theorem diff (hk : 0 < k) (hN : 0 < N) (hm : k ≤ Nat.dist m n)
    (ha : N ∣ lcmInterval n k) (hb : N ∣ lcmInterval m k) {x : ℝ} (hx : 0 ≤ x) :
    3*x^2*k^2*log N - (2*x^3*(k:ℝ)^3 + 2*k)*height (Nat.dist m n) k - 6*x^2*k^3 ≤
      moment N (fun p ↦ center N k n p - center N k m p) := by
  rcases le_total m n with h|h
  · rw [Nat.dist_eq_sub_of_le h] at hm ⊢
    exact diff_ordered hk hN (by omega) ha hb hx
  · rw [Nat.dist_eq_sub_of_le_right h] at hm ⊢
    have e := diff_ordered hk hN (show n+k ≤ m by omega) hb ha hx
    refine e.trans_eq ?_
    unfold moment
    congr 1
    apply sum_congr rfl
    intro p _
    dsimp
    ring

theorem whole (hs : S.Nonempty) (hk : 0 < k) (hN : 0 < N) (hm : k ≤ m)
    (ha : ∀ a ∈ S, a ≤ m) (hd : ∀ a ∈ S, N ∣ lcmInterval a k) :
    3*(k:ℝ)^2*log N - (2*(k:ℝ)^3 + S.card*k)*height m k - 6*S.card*(k:ℝ)^3 ≤
      moment N (fun p ↦ ∑ a ∈ S, center N k a p) := by
  let A := ∑ a ∈ S, a
  let Y := fun p ↦ ∑ a ∈ S, pos N k a p
  have hy : ∀ p ∈ N.primeFactors, Y p ∈ Ioc A (A+S.card*k) ∧ atom N p ∣ Y p := by
    intro p hp
    have h₁ : ∀ a ∈ S, a < pos N k a p ∧ pos N k a p ≤ a+k :=
      fun a h ↦ mem_Ioc.mp (pos_spec (hd a h) hp).1
    refine ⟨mem_Ioc.mpr ⟨sum_lt_sum_of_nonempty hs (fun a h ↦ (h₁ a h).1), ?_⟩,
        dvd_sum (fun a h ↦ (pos_spec (hd a h) hp).2)⟩
    simpa [sum_add_distrib,A,Y] using sum_le_sum (s := S) (fun a h ↦ (h₁ a h).2)
  have hb : A + S.card*k ≤ 2*S.card*m := by
    have h' : A ≤ S.card*m := by simpa [A] using sum_le_card_nsmul S id m ha
    nlinarith [Nat.mul_le_mul_left S.card hm]
  have h := projected hk hN hm (Nat.le_add_right A (S.card*k)) hb Y hy
    (by norm_num : (0:ℝ) ≤ 1) ((A:ℝ)+S.card*((k:ℝ)+1)/2)
  rw [Nat.add_sub_cancel_left] at h
  push_cast at h
  refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
  unfold moment
  congr 1
  apply sum_congr rfl
  intro p _
  simp only [Y, A, center, Nat.cast_sum, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring


theorem gram {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (f j - f i)^2) + 2*(∑ i ∈ s, f i)^2 =
      2*s.card*(∑ i ∈ s, (f i)^2) := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
    ← mul_sum]
  ring

theorem joint (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, moment N (fun p ↦ f j p - f i p)) +
      2 * moment N (fun p ↦ ∑ i ∈ S, f i p) =
      2 * S.card * (∑ i ∈ S, moment N (f i)) := by
  have he : (∑ i ∈ S, ∑ j ∈ S.erase i, moment N (fun p ↦ f j p - f i p)) =
      ∑ i ∈ S, ∑ j ∈ S, moment N (fun p ↦ f j p - f i p) := by
    apply sum_congr rfl
    intro i hi
    rw [sum_erase_eq_sub hi]
    simp [moment]
  rw [he]
  unfold moment
  simp only [← mul_sum]
  conv_lhs =>
    lhs; rhs; arg 2; ext i; rw [sum_comm]
  rw [sum_comm (s := S) (t := N.primeFactors), sum_comm (s := S) (t := N.primeFactors)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have h := gram S (fun i ↦ f i p)
  simp only [← mul_sum, ← sum_mul]
  linear_combination 12 * wt N p * h

def logSum (S : Finset ℕ) (k : ℕ) :=
  ∑ i ∈ S, ∑ j ∈ S.erase i, height (Nat.dist i j) k

theorem differences (hs : S.Nonempty) (hk : 0 < k) (hN : 0 < N)
    (hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → k ≤ Nat.dist i j)
    (hd : ∀ i ∈ S, N ∣ lcmInterval i k) {x : ℝ} (hx : 0 ≤ x) :
    S.card * ((S.card:ℝ)-1) * (3*x^2*k^2*log N - 6*x^2*k^3) -
      (2*x^3*(k:ℝ)^3 + 2*k)*logSum S k ≤
      ∑ i ∈ S, ∑ j ∈ S.erase i, moment N (fun p ↦ center N k j p - center N k i p) := by
  have hb := sum_le_sum (s := S) fun i hi ↦ sum_le_sum (s := S.erase i) fun j hj ↦
    diff hk hN (hg i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm)
      (hd j (mem_erase.mp hj).2) (hd i hi) hx
  refine le_trans (le_of_eq ?_) hb
  have hc : ∀ i ∈ S, ((S.erase i).card:ℝ) = S.card - (1:ℝ) := by
    intro i hi
    rw [card_erase_of_mem hi, Nat.cast_sub hs.card_pos, Nat.cast_one]
  have he : (∑ i ∈ S, ((S.erase i).card:ℝ)) = S.card * ((S.card:ℝ) - 1) := by
    rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  unfold logSum
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← mul_sum, he]
  ring

end
end Erdos677.JointMoments
