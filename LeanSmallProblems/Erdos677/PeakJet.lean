module

public import LeanSmallProblems.Erdos677.PeakCover

/-!
# 任意阶的格子读数

从常数项出发递推，只保留总次数小于 h 的项。左右两侧共用同一个次数上限。
整个计算在整数中进行，适用于偶素数和小素数的高层。
-/

@[expose] public section
namespace Erdos677.PeakJet
open Finset PeakUnit Packets
variable {m n k i j g x d h t : ℕ}

/-- 乘上 l 个一次因子。f 给出进入本侧前各个截断阶的结果。 -/
def side (q c : ℤ) (b : ℕ → ℤ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, h => f h
  | _+1, 0 => 0
  | l+1, h+1 => c * side q c b f l (h+1) + q * (b (l+1) * side q c b f l h)

theorem side_correct {q c : ℤ} {b f F : ℕ → ℤ} {l : ℕ}
    (h₀ : ∀ h, f h ≡ F 0 [ZMOD q ^ h])
    (hs : ∀ i < l, F (i + 1) = (c + q * b (i + 1)) * F i) (h : ℕ) :
    side q c b f l h ≡ F l [ZMOD q ^ h] := by
  induction l generalizing h with
  | zero => exact h₀ h
  | succ l ih =>
    cases h with
    | zero => simp [Int.modEq_iff_dvd]
    | succ h =>
      have hh := ih (fun i hi ↦ hs i (by omega))
      have he := (hh (h+1)).mul_left c
      have ht : q * (b (l+1) * side q c b f l h) ≡ q * (b (l+1) * F l) [ZMOD q ^ (h+1)] := by
        rw [pow_succ']
        exact ((hh h).mul_left _).mul_left'
      rw [side, hs l (by omega), add_mul, mul_assoc q]
      exact he.add ht

def den (k g : ℕ) := Nat.lcmUpto k / g.gcd (Nat.lcmUpto k)
def block (k g : ℕ) := g / g.gcd (Nat.lcmUpto k)
def limb (k g x d : ℕ) : ℤ := ↑(Nat.lcmUpto k / d) * ↑(x / g)

theorem limb_eq (hd : 0 < d) (hk : d ≤ k) (hx : g ∣ x) :
    (d : ℤ) * (block k g * limb k g x d) = (den k g : ℤ) * x := by
  let L := Nat.lcmUpto k
  have he : block k g * L = den k g * g := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right g (Nat.lcmUpto_pos k))
    rw [← mul_assoc, ← mul_assoc, block, den, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), mul_comm]
  unfold limb
  norm_cast
  rw [mul_left_comm, ← mul_assoc d, Nat.mul_div_cancel' (Cross.upto hd hk), ← mul_assoc,
    he, mul_assoc, Nat.mul_div_cancel' hx]

def seed : ℕ → ℤ
  | 0 => 0
  | _+1 => 1

def left (k g x l : ℕ) :=
  side (block k g) (-(den k g : ℤ)) (limb k g x) seed l

def cut (k g x l r : ℕ) :=
  side (block k g) (den k g) (limb k g x) (left k g x l) r

theorem left_correct {l : ℕ} (hk : l ≤ k) (hl : l < x) (hx : g ∣ x) (h : ℕ) :
    left k g x l h ≡ (den k g : ℤ) ^ l * ((x-1).choose l : ℤ) [ZMOD (block k g : ℤ) ^ h] := by
  apply side_correct (F := fun a ↦ (den k g : ℤ) ^ a * ((x-1).choose a : ℤ))
  · intro a
    cases a <;> simp [seed, Int.modEq_iff_dvd]
  intro a ha
  have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (x-1) a)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : a ≤ x-1),
    Nat.cast_sub (by omega : 1 ≤ x)] at he
  have ht := limb_eq (Nat.succ_pos a) (by omega : a+1 ≤ k) hx
  apply mul_left_cancel₀ (show (↑(a+1 : ℕ) : ℤ) ≠ 0 by positivity)
  rw [pow_succ]
  push_cast at he ht ⊢
  linear_combination (den k g : ℤ) ^ a * den k g * he -
    (den k g : ℤ) ^ a * ((x-1).choose a : ℤ) * ht

theorem cut_correct {l r : ℕ} (hk : l + r = k - 1) (hl : l < x) (hx : g ∣ x) (h : ℕ) :
    cut k g x l r h ≡ (den k g : ℤ) ^ (k-1) * (Cross.rest x l r : ℤ)
      [ZMOD (block k g : ℤ) ^ h] := by
  let A := (den k g : ℤ) ^ l * ((x-1).choose l : ℤ)
  rw [← hk, pow_add, Cross.rest, Nat.cast_mul, mul_mul_mul_comm]
  apply side_correct (F := fun a ↦ A * ((den k g : ℤ) ^ a * ((x+a).choose a : ℤ)))
  · intro a
    simpa [A] using left_correct (by omega : l ≤ k) hl hx a
  intro a ha
  have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (x+a) a)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add] at he
  have ht := limb_eq (Nat.succ_pos a) (by omega : a+1 ≤ k) hx
  apply mul_left_cancel₀ (show (↑(a+1 : ℕ) : ℤ) ≠ 0 by positivity)
  rw [pow_succ, ← Nat.add_assoc x]
  push_cast at he ht ⊢
  linear_combination -A * (den k g : ℤ) ^ a * den k g * he -
    A * (den k g : ℤ) ^ a * ((x+a).choose a : ℤ) * ht


def digit (m n k i j h : ℕ) : ℤ :=
  let g := (m+i).gcd (n+j)
  (lead m n k i j : ℤ) * ↑((m+i)/g) * cut k g (m+i) (i-1) (k-i) h

theorem digit_correct (hi : i ∈ Ioc 0 k) (ht : t ∣ packet m n k (i, j) ^ h) :
    digit m n k i j h ≡ ↑(den k ((m+i).gcd (n+j)) ^ (k-1) * read m n k i j) [ZMOD (t : ℤ)] := by
  obtain ⟨hp,hq⟩ := mem_Ioc.mp hi
  have he := cut_correct (by omega : i-1 + (k-i) = k-1) (by omega : i-1 < m+i)
    (Nat.gcd_dvd_left (m+i) (n+j)) h
  have ht' : (t : ℤ) ∣ (block k ((m+i).gcd (n+j)) : ℤ) ^ h := by
    exact_mod_cast ht
  unfold digit
  refine (Int.ModEq.mul_left _ (he.of_dvd ht')).trans ?_
  unfold PeakUnit.read rest
  push_cast
  apply congrArg (fun a : ℤ ↦ a % (t : ℤ))
  ring

/-- 同一格两端只各读取 h 阶，在任意子模数上都不损失精度。 -/
theorem digit_iff (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (ht : t ∣ packet m n k (i, j) ^ h) :
    digit m n k i j h ≡ digit n m k j i h [ZMOD (t : ℤ)] ↔ t ∣ defect m n k := by
  have hm := digit_correct hi ht
  have hn := digit_correct hj (m := n) (n := m) (j := i) (h := h) (t := t) (by
    simpa only [packet, cell, Nat.gcd_comm (n+j)] using ht)
  rw [Nat.gcd_comm (n+j)] at hn
  have hc := Nat.coprime_div_gcd_div_gcd
    (Nat.gcd_pos_of_pos_right ((m+i).gcd (n+j)) (Nat.lcmUpto_pos k))
  have hu : t.Coprime (den k ((m+i).gcd (n+j)) ^ (k-1)) :=
    Nat.Coprime.of_dvd_left ht ((hc.pow_left h).pow_right _)
  rw [← read_iff hi hj m n h ht]
  constructor
  · intro e
    exact Nat.ModEq.cancel_left_of_coprime hu.gcd_eq_one
      (Int.natCast_modEq_iff.mp (hm.symm.trans (e.trans hn)))
  · intro e
    exact hm.trans ((Int.natCast_modEq_iff.mpr (e.mul_left _)).trans hn.symm)

end Erdos677.PeakJet
