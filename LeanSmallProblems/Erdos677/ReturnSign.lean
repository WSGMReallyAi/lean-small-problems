module

public import LeanSmallProblems.Erdos677.ReturnFirst

/-!
# 由平移后的符号读取原来的整数商

两个乘积比的相对变化在一个显式区间中。若这个区间窄于待测有理数和
下一个整数之间的间隔，就能在不同损耗相位间双向传递比较。
-/

@[expose] public section
namespace Erdos677.ReturnSign
open Period

variable {x y d k t N u C D : ℕ}

def low (x y t k : ℕ) := prodI (y + t) k * prodI x k
def high (x y t k : ℕ) := prodI y k * prodI (x + t) k

theorem step (hy : y = x + d) (i t : ℕ) :
    (y + i + 1) * (x + t + i + 1) = (y + t + i + 1) * (x + i + 1) + d * t := by rw [hy]; ring

theorem strict (hy : y = x + d) (hd : 0 < d) (ht : 0 < t) (hk : 0 < k) :
    low x y t k < high x y t k := by
  have h (i : ℕ) : (y + t + i + 1) * (x + i + 1) < (y + i + 1) * (x + t + i + 1) := by
    rw [step hy]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hd ht)
  unfold low high
  induction k, hk using Nat.le_induction with
  | base => simpa [prodI] using h 0
  | succ k _ ih =>
    simp only [prodI]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (y + k + 1)]
    exact Nat.mul_lt_mul_of_lt_of_lt (h k) ih

/-- 每个因子最多损失 dt/N，乘积的相对损失至多是逐项之和。 -/
theorem total (hy : y = x + d) (hn : N ≤ (y + 1) * (x + t + 1)) (k : ℕ) :
    N * high x y t k ≤ N * low x y t k + k * (d * t) * high x y t k := by
  induction k with
  | zero => simp [low,high,prodI]
  | succ k ih =>
    let a := (y + k + 1) * (x + t + k + 1)
    let b := (y + t + k + 1) * (x + k + 1)
    have he : a = b + d * t := step hy k t
    have ha : N ≤ a := hn.trans (Nat.mul_le_mul (by omega) (by omega))
    have hb : b ≤ a := by rw [he]; exact Nat.le_add_right _ _
    have hh : high x y t (k + 1) = a * high x y t k := by
      simp only [high,prodI,a]; ring
    have hl : low x y t (k + 1) = b * low x y t k := by
      simp only [low,prodI,b]; ring
    rw [hh,hl]
    calc
      _ = b * (N * high x y t k) + d * t * N * high x y t k := by rw [he]; ring
      _ ≤ b * (N * low x y t k + k * (d * t) * high x y t k) +
          d * t * a * high x y t k := Nat.add_le_add (Nat.mul_le_mul_left _ ih)
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha))
      _ = N * (b * low x y t k) + b * (k * (d * t) * high x y t k) +
          d * t * a * high x y t k := by ring
      _ ≤ N * (b * low x y t k) + a * (k * (d * t) * high x y t k) +
          d * t * a * high x y t k :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _ |> fun h => Nat.add_le_add_right h _
      _ = _ := by ring

theorem narrow (hy : y = x + d)
    (hw : (C + 1) * (k * (d * t)) < (y + 1) * (x + t + 1)) :
    C * high x y t k < (C + 1) * low x y t k := by
  let N := (y + 1) * (x + t + 1)
  have ht := Nat.mul_le_mul_left (C + 1) (total hy (le_refl N) k)
  have hp : 0 < high x y t k := Nat.mul_pos (PascalClose.prod_pos _ _) (PascalClose.prod_pos _ _)
  have hs := Nat.mul_lt_mul_of_pos_right hw hp
  change (C + 1) * (k * (d * t)) * high x y t k < N * high x y t k at hs
  apply Nat.lt_of_mul_lt_mul_left (a := N)
  nlinarith only [ht,hs]

/-- 把 u 和 C/D 比较。C/D 是平移前后两个损耗比之商，可先约分。 -/
theorem read (hy : y = x + d) (hd : 0 < d) (ht : 0 < t) (hk : 0 < k)
    (hu : lcmInterval y k = u * lcmInterval x k)
    (hD : 0 < D)
    (he : D * (loss (y + t) k * loss x k) = C * (loss y k * loss (x + t) k))
    (hw : (C + 1) * (k * (d * t)) < (y + 1) * (x + t + 1)) :
    (D * u ≤ C → lcmInterval (y + t) k < lcmInterval (x + t) k) ∧
    (C < D * u → lcmInterval (x + t) k < lcmInterval (y + t) k) := by
  let F := loss y k * loss (x + t) k * lcmInterval x k
  have hp : 0 < F := Nat.mul_pos (Nat.mul_pos (loss_pos _ _) (loss_pos _ _)) (lcmInterval_pos _ _)
  have hl : D * low x y t k = F * (C * lcmInterval (y + t) k) := by
    rw [low,← recover,← recover,mul_mul_mul_comm,← mul_assoc,he]
    unfold F
    ring
  have hh : D * high x y t k = F * (D * u * lcmInterval (x + t) k) := by
    rw [high,← recover,← recover,hu]
    unfold F
    ring
  constructor
  · intro h
    have h₀ := Nat.mul_lt_mul_of_pos_left (strict hy hd ht hk) hD
    rw [hl,hh] at h₀
    exact Nat.lt_of_mul_lt_mul_left ((Nat.lt_of_mul_lt_mul_left h₀).trans_le
      (Nat.mul_le_mul_right _ h))
  intro h
  have h₀ := Nat.mul_lt_mul_of_pos_left (narrow hy hw) hD
  rw [mul_left_comm D C,hh,mul_left_comm D (C + 1),hl,mul_left_comm C F,
    mul_left_comm (C + 1) F,mul_left_comm (C + 1) C] at h₀
  exact Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right _ h).trans_lt
    (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h₀)))

/-- 损耗比变化在 [1,2) 中且相对移动足够小，下降等价于原来取等。 -/
theorem detect (hk : 0 < k) (hd : k ≤ d) (hy : y = x + d) (ht : 0 < t)
    (hv : lcmInterval x k ∣ lcmInterval y k)
    (h₁ : D ≤ C) (h₂ : C < 2 * D)
    (he : D * (loss (y + t) k * loss x k) = C * (loss y k * loss (x + t) k))
    (hw : (C + 1) * (k * (d * t)) < (y + 1) * (x + t + 1)) :
    lcmInterval x k = lcmInterval y k ↔ lcmInterval (y + t) k < lcmInterval (x + t) k := by
  obtain ⟨u,hu⟩ := hv
  rw [mul_comm] at hu
  obtain ⟨hl,hr⟩ := read hy (hk.trans_le hd) ht hk hu (by omega) he hw
  constructor
  · intro h
    have h₀ : u = 1 := Nat.eq_of_mul_eq_mul_right (lcmInterval_pos x k)
      (hu.symm.trans (h.symm.trans (one_mul _).symm))
    exact hl (by simpa [h₀] using h₁)
  intro h
  have h₀ : u ≠ 0 := by
    intro hz
    have hp := lcmInterval_pos y k
    simp [hu,hz] at hp
  by_cases hs : u = 1
  · simp [hu,hs]
  have h₃ := Nat.mul_le_mul_left D (by omega : 2 ≤ u)
  exact ((hr (by omega)).not_ge h.le).elim

theorem period (hk : 0 < k) (hd : k ≤ d)
    (hv : lcmInterval x k ∣ lcmInterval (x + d) k)
    (hx : 2 * k * Nat.lcmUpto (k - 1) ≤ x + 1) :
    lcmInterval x k = lcmInterval (x + d) k ↔
      lcmInterval (x + d + Nat.lcmUpto (k - 1)) k < lcmInterval (x + Nat.lcmUpto (k - 1)) k := by
  let T := Nat.lcmUpto (k - 1)
  have hm (z : ℕ) : loss (z + T) k = loss z k := periodic (by simp [T])
  refine detect hk hd rfl (Nat.lcmUpto_pos _) hv (C := 1) (D := 1) le_rfl (by decide) ?_ ?_
  · rw [hm,hm]
  calc
    _ = d * (2 * k * T) := by unfold T; ring
    _ ≤ d * (x + T + 1) := Nat.mul_le_mul_left _ (hx.trans (by omega))
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- 只沿碰撞推出下降时不需要窄区间。 -/
theorem transfer (hk : 0 < k) (hd : 0 < d) (hy : y = x + d) (ht : 0 < t)
    (hv : lcmInterval x k = lcmInterval y k)
    (he : loss y k * loss (x + t) k ≤ loss (y + t) k * loss x k) :
    lcmInterval (y + t) k < lcmInterval (x + t) k := by
  have h := strict hy hd ht hk
  rw [low,high,← recover,← recover,← recover,← recover,← hv,
    mul_mul_mul_comm,mul_mul_mul_comm (loss y k),mul_comm (lcmInterval x k)] at h
  by_contra! hn
  exact h.not_ge (Nat.mul_le_mul he (Nat.mul_le_mul_right _ hn))

end Erdos677.ReturnSign
