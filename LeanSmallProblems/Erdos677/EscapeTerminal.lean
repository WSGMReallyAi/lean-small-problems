module

public import LeanSmallProblems.Erdos677.EscapeTotal

/-!
# 公共整数递降的终点

起始整数只须被所有潜在公共值整除。每一次非平凡变化至少减半。
终点等于 1 当且仅当没有碰撞，否则正是按整除排序最大的碰撞值。
-/

@[expose] public section
namespace Erdos677.EscapeTerminal
open EscapeTotal Function
variable {m n d g t : ℕ}

theorem iter_pos (m n d : ℕ) (hg : 0 < g) (r : ℕ) : 0 < (trim m n d)^[r] g := by
  cases r with
  | zero => exact hg
  | succ r => rw [iterate_succ_apply']; exact shared_pos _ _ _

theorem iter_keep (ht : t ≤ d) (he : lcmInterval m t = lcmInterval n t)
    (hg : lcmInterval m t ∣ g) (r : ℕ) : lcmInterval m t ∣ (trim m n d)^[r] g := by
  induction r with
  | zero => exact hg
  | succ r ih => rw [iterate_succ_apply']; exact persistent ht he ih

theorem decay (m n d : ℕ) (hg : 0 < g) (r : ℕ) :
    let D := trim m n d
    D (D^[r] g) = D^[r] g ∨ 2 ^ r * D^[r] g ≤ g := by
  dsimp only
  induction r with
  | zero => right; simp
  | succ r ih =>
    rw [iterate_succ_apply']
    rcases ih with h|h
    · left; rw [h,h]
    by_cases hs : trim m n d ((trim m n d)^[r] g) = (trim m n d)^[r] g
    · left; rw [hs,hs]
    right
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (halves (iter_pos _ _ _ hg r) hs)).trans h

def terminal (m n d g : ℕ) := (trim m n d)^[Nat.log 2 g] g

theorem stops (m n d : ℕ) (hg : 0 < g) :
    trim m n d (terminal m n d g) = terminal m n d g := by
  let r := Nat.log 2 g
  rcases decay m n d hg r with h|h
  · exact h
  by_contra! hn
  have ht : 2 ≤ terminal m n d g :=
    (Nat.le_mul_of_pos_right _ (shared_pos _ _ _)).trans (halves (iter_pos _ _ _ hg r) hn)
  have hl : 2 ^ r * 2 ≤ g := (Nat.mul_le_mul_left _ ht).trans h
  rw [← pow_succ] at hl
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) g).not_ge hl

theorem zero_length (hm : 0 < m) (he : lcmInterval m t = 1) : t = 0 := by
  by_contra! h
  have hd : m + 1 ∣ lcmInterval m t := dvd_lcmInterval (by omega) (by omega)
  rw [he,Nat.dvd_one] at hd
  omega

theorem exact_test (hm : 0 < m) (hg : 0 < g) :
    terminal m n d g = 1 ↔ ∀ i, 0 < i → i ≤ d → lcmInterval m i ∣ g →
      lcmInterval m i ≠ lcmInterval n i := by
  constructor
  · intro h i hi hid hd he
    have hc := iter_keep hid he hd (Nat.log 2 g)
    change lcmInterval m i ∣ terminal m n d g at hc
    rw [h,Nat.dvd_one] at hc
    exact hi.ne' (zero_length hm hc)
  · intro h
    obtain ⟨i,hid,h₁,h₂⟩ := stable.mp (stops m n d hg)
    have hd (r : ℕ) : (trim m n d)^[r] g ∣ g := by
      induction r with
      | zero => exact dvd_rfl
      | succ r ih => rw [iterate_succ_apply']; exact (divides _ _ _ _).trans ih
    rcases Nat.eq_zero_or_pos i with hi|hi
    · rw [← h₁,hi]; simp [lcmInterval]
    exact (h i hi hid (h₁.symm ▸ hd (Nat.log 2 g) : lcmInterval m i ∣ g)
      (h₁.trans h₂.symm)).elim

def cap (d : ℕ) := Nat.lcmUpto (2 * d - 1)

theorem universal (ht : 0 < t) (hm : n + t ≤ m)
    (he : lcmInterval m t = lcmInterval n t) : lcmInterval m t ∣ cap (m - n) := by
  refine (lcmInterval_dvd_lcmInterval_diff ht hm he).trans ?_
  rw [cap,← lcmInterval_zero_eq_lcmUpto]
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hx
  exact dvd_lcmInterval (by simp only [id]; omega) (by simp only [id]; omega)

theorem statement :
    StatementFC ↔ ∀ m n, n < m → terminal m n (m - n) (cap (m - n)) = 1 := by
  constructor
  · intro h m n hm
    apply (exact_test (by omega : 0 < m) (Nat.lcmUpto_pos _)).mpr
    intro i hi hid _
    exact h m n i hi (by omega)
  · intro h m n i hi hm he
    have hs := (exact_test (by omega : 0 < m) (Nat.lcmUpto_pos _)).mp (h m n (by omega))
    exact hs i hi (by omega) (universal hi hm he) he

end Erdos677.EscapeTerminal
