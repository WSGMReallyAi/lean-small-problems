module

public import LeanSmallProblems.Erdos677.ReturnLabel

/-!
# 首次覆盖与任意预先指定的低位

同一个早段可让所有不相交覆盖推迟。只要余数投影容许覆盖，
在这个余数类中确实存在最早者。
-/

@[expose] public section
namespace Erdos677.ReturnFirst
open PascalPeak ReturnClass
open scoped Nat

variable {k a b x y G Q r h : ℕ}

def cover (x k y : ℕ) := x + k ≤ y ∧ lcmInterval x k ∣ lcmInterval y k

def first (x k : ℕ) (P : ℕ → Prop) (y : ℕ) :=
  cover x k y ∧ P y ∧ ∀ z, cover x k z → P z → y ≤ z

theorem least {P : ℕ → Prop} (h : ∃ y, cover x k y ∧ P y) : ∃ y, first x k P y := by
  classical
  obtain ⟨hy,hp⟩ := Nat.find_spec h
  exact ⟨Nat.find h,hy,hp,fun _ hz hq => Nat.find_min' h ⟨hz,hq⟩⟩

theorem residue (hk : 0 < k) (hQ : 0 < Q) (hx : x ≡ a [MOD Q]) (b : ℕ) :
    (∃ y, first x k (fun y => y ≡ b [MOD Q]) y) ↔
      (lcmInterval a k).gcd Q ∣ lcmInterval b k := by
  rw [← project hk hQ hx,← ReturnClass.lift hk (lcmInterval_pos _ _) hQ b (x+k)]
  constructor
  · rintro ⟨y,⟨hy,hd⟩,hb,_⟩
    exact ⟨y,hy,hb,hd⟩
  rintro ⟨y,hy,hb,hd⟩
  exact least ⟨y,⟨hy,hd⟩,hb⟩

theorem label (x : ℕ) :
    (∃ y, first x (r+1) (fun y => top y r = h) y) ↔ h ∣ budget r := by
  rw [← ReturnLabel.covers (lcmInterval_pos x (r+1)) (x+(r+1))]
  constructor
  · rintro ⟨y,⟨hy,hd⟩,hh,_⟩
    exact ⟨y,hy,hd,hh⟩
  rintro ⟨y,hy,hd,hh⟩
  exact least ⟨y,⟨hy,hd⟩,hh⟩

/-- 最早者已经严格超过时，同标号的其余覆盖不可能给出相等。 -/
theorem reduction (x r : ℕ) :
    (∀ y, x + (r+1) ≤ y → lcmInterval x (r+1) ≠ lcmInterval y (r+1)) ↔
    ∀ h, h ∣ budget r → ∀ y, first x (r+1) (fun z => top z r = h) y →
      2 * lcmInterval x (r+1) ≤ lcmInterval y (r+1) := by
  constructor
  · rintro hn _ _ y ⟨⟨hy,hd⟩,_,_⟩
    obtain ⟨u,hu⟩ := hd
    have hp := lcmInterval_pos y (r+1)
    have ht : 2 ≤ u := by
      by_contra! hh
      have h₁ : u ≠ 0 := by rintro rfl; simp [hu] at hp
      rw [show u = 1 by omega,mul_one] at hu
      exact hn y hy hu.symm
    rw [hu,mul_comm]
    exact Nat.mul_le_mul_left _ ht
  intro hf y hy he
  obtain ⟨z,hz⟩ := (label x).mpr (top_dvd y r)
  have hl := hz.2.2 y ⟨hy,he.dvd⟩ rfl
  rcases hl.eq_or_lt with h|h
  · subst z
    have := hf _ (top_dvd y r) _ hz
    have := lcmInterval_pos y (r+1)
    omega
  exact (RelayExit.first hz.1.2 hz.2.1 h).ne he

theorem scaled (hk : 0 < k) (hy : k ≤ y) (V : ℕ) (h : 4 * V * (x + k) ≤ y) :
    V ^ k * lcmInterval x k < lcmInterval y k := by
  have ht : (4 * V) ^ k * prodI x k < prodI y k := calc
    _ ≤ (4 * V * (x+k)) ^ k := by
      rw [mul_pow (4 * V)]
      exact Nat.mul_le_mul_left _ (prodI_le_pow _ _)
    _ < (y+1) ^ k := Nat.pow_lt_pow_left (by omega) hk.ne'
    _ ≤ _ := pow_le_prodI _ _
  rw [prodI_eq_factorial_mul_choose,prodI_eq_factorial_mul_choose,
    mul_left_comm ((4 * V)^k)] at ht
  have ht' := lt_of_mul_lt_mul_left' ht
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (QuotientHeights.bound x k)) ?_
  rw [← mul_assoc,← mul_pow,mul_comm V 4]
  exact ht'.trans_le ((Nat.le_mul_of_pos_left _ hk).trans (RelayBox.lower hk hy).1)

/-- 任意倍长的平移前缀内，所有覆盖上的增长倍数都可同时任意大。 -/
theorem initial (hk : 2 ≤ k) (hQ : 0 < Q) (a N V T : ℕ) :
    ∃ x, N ≤ x ∧ x ≡ a [MOD Q] ∧ ∀ y, cover x k y → ∀ t, t ≤ T * (x+k) →
      V ^ k * lcmInterval (x+t) k < lcmInterval (y+t) k := by
  obtain ⟨x,hx,he,hd⟩ := ReturnGap.far hk hQ a N (4 * V * (T+1))
  refine ⟨x,hx,he,fun y hy t ht => scaled (by omega) (by have := hy.1; omega) V ?_⟩
  calc
    _ ≤ 4 * V * ((T+1)*(x+k)) := by
      apply Nat.mul_le_mul_left
      rw [add_mul,one_mul]
      omega
    _ = 4 * V * (T+1) * (x+k) := by ring
    _ ≤ y+t := (hd y hy.1 hy.2).le.trans (Nat.le_add_right _ _)

end Erdos677.ReturnFirst
