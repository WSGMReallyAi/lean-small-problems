module

public import LeanSmallProblems.Erdos677.Anchor

/-!
# 消去尺度检验中整行的首项

只保留区间末端的商和余数。零首项与正首项不能在同一侧混合。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Signal

variable {m n k Z x : ℕ} {r u : ℕ → ℕ}

theorem low_cover (m k x : ℕ) :
    (∀ i ∈ Ioc 0 k, low m k i ∣ x) ↔ Nat.lcmUpto k ∣ x := by
  constructor
  · intro h
    rw [← Cross.recover (base_dvd m k)]
    apply Finset.lcm_dvd
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hy
    have hd := h (y-m) (mem_Ioc.mpr (by omega))
    rwa [low,Nat.add_sub_of_le h₁.le,Nat.gcd_comm] at hd
  exact fun h _ _ ↦ (Nat.gcd_dvd_right _ _).trans h

def admissible (m k Z : ℕ) :=
  Nat.lcmUpto k ∣ (m + k) / Z ∧
  ∀ i ∈ Ioc 0 k, k - i ≤ (m + k) % Z ∧
    Nat.lcmUpto k * ((m + k) % Z - (k - i)) + low m k i * k ≤ low m k i * Z

theorem compressed (h : ∀ i ∈ Ioc 0 k, m + i = low m k i * u i) :
    (∀ i ∈ Ioc 0 k, close k Z (r i) (u i)) ↔
    admissible m k Z ∧ ∀ i ∈ Ioc 0 k, r i = (m+k) / Z / low m k i := by
  have hp (i : ℕ) : 0 < low m k i := Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k)
  have key (i) (hi : i ∈ Ioc 0 k) (he : low m k i * r i = (m+k) / Z) :
      close k Z (r i) (u i) ↔ k - i ≤ (m+k) % Z ∧
        Nat.lcmUpto k * ((m+k) % Z - (k-i)) + low m k i * k ≤ low m k i * Z := by
    have ht := Nat.mod_add_div (m+k) Z
    rw [← he,mul_left_comm Z] at ht
    have hh := h i hi
    have hi' := mem_Ioc.mp hi
    have heq : Z * r i ≤ u i ↔ k-i ≤ (m+k) % Z := by
      rw [← Nat.mul_le_mul_left_iff (hp i)]
      omega
    have hsub : (m+k) % Z - (k-i) = low m k i * (u i - Z * r i) := by
      rw [Nat.mul_sub]
      omega
    unfold close
    rw [heq,hsub,mul_left_comm (Nat.lcmUpto k),← mul_add,Nat.mul_le_mul_left_iff (hp i)]
  constructor
  · intro hc
    have hh (i) (hi : i ∈ Ioc 0 k) : low m k i * r i = (m+k) / Z :=
      extract hi (h i hi) (hc i hi)
    refine ⟨⟨(low_cover _ _ _).mp (fun i hi ↦ ⟨_,(hh i hi).symm⟩),
      fun i hi ↦ (key i hi (hh i hi)).mp (hc i hi)⟩,?_⟩
    intro i hi
    rw [← hh i hi,Nat.mul_div_cancel_left _ (hp i)]
  rintro ⟨⟨hd,hb⟩,hr⟩ i hi
  apply (key i hi ?_).mpr (hb i hi)
  rw [hr i hi,Nat.mul_div_cancel' ((low_cover _ _ _).mpr hd i hi)]

theorem scale_bound (hk : 0 < k) (h : ∀ i ∈ Ioc 0 k, m + i = low m k i * u i)
    (hc : ∀ i ∈ Ioc 0 k, close k Z (r i) (u i)) :
    (∀ i ∈ Ioc 0 k, r i = 0) ∨
    ((∀ i ∈ Ioc 0 k, 0 < r i) ∧ Z * Nat.lcmUpto k ≤ m + 1) := by
  obtain ⟨⟨hd,hb⟩,hr⟩ := (compressed h).mp hc
  by_cases hz : (m+k) / Z = 0
  · exact .inl fun i hi ↦ by rw [hr i hi,hz,Nat.zero_div]
  right
  constructor
  · intro i hi
    exact Nat.pos_of_mul_pos_left (show 0 < low m k i * r i by
      rw [show low m k i * r i = (m+k) / Z from extract hi (h i hi) (hc i hi)]
      exact Nat.pos_of_ne_zero hz)
  · have h₁ := Nat.mul_le_mul_left Z (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)
    have h₂ := (hb 1 (mem_Ioc.mpr ⟨by decide,hk⟩)).1
    have h₃ := Nat.mod_add_div (m+k) Z
    omega

/-- 长度至少为二时，不可能所有低层余数都为零。 -/
theorem scale_lower (hk : 2 ≤ k) (h : ∀ i ∈ Ioc 0 k, m + i = low m k i * u i)
    (hc : ∀ i ∈ Ioc 0 k, close k Z (r i) (u i)) : Nat.lcmUpto k + k ≤ Z := by
  by_contra! hz
  have eq (i) (hi : i ∈ Ioc 0 k) : m + i = Z * ((m+k) / Z) := by
    obtain ⟨hl,hh⟩ := hc i hi
    have hu : u i = Z * r i := by
      by_contra hne
      have := Nat.le_mul_of_pos_right (Nat.lcmUpto k) (by omega : 0 < u i - Z * r i)
      omega
    rw [h i hi,hu,mul_left_comm]
    exact congrArg (Z * ·) (extract hi (h i hi) (hc i hi))
  have h₁ := eq 1 (mem_Ioc.mpr (by omega))
  have h₂ := eq 2 (mem_Ioc.mpr (by omega))
  omega

/-- 两侧均有正首项的尺度只有一个显式有限区间需要考虑。 -/
theorem scale_interval (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hs : ∀ j ∈ Ioc 0 k, 0 < r j ∧ close k Z (r j) (cols m n k j)) :
    Nat.lcmUpto k + k ≤ Z ∧ Z * Nat.lcmUpto k ≤ n + 1 := by
  have h (j) (hj : j ∈ Ioc 0 k) : n + j = low n k j * cols m n k j := (edges he hj).2
  have t := (left_start hk hm he).1
  have hc := fun j hj ↦ (hs j hj).2
  refine ⟨scale_lower (by omega) h hc,?_⟩
  rcases scale_bound hk h hc with ha|ha
  · have hi : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨by decide,hk⟩
    exact False.elim ((hs 1 hi).1.ne' (ha 1 hi))
  exact ha.2

end Erdos677.Height
