module

public import LeanSmallProblems.Erdos677.Quotients
public import LeanSmallProblems.Erdos677.Robust

/-!
# 正反窗口与任意删格规则

每格可使用各自的尺度族。删格后若还要求保留图满足向上封闭的性质，
只需试删所有未通过检验的格子。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets

def windows (m n k i j Z R S u : ℕ) :=
  let a := low m k i * (R % Z)
  let b := low n k j * (S % Z)
  (m + i ≡ n + j [MOD Z] → a ≡ b [MOD Z] ∧ (a = b ∨ a + Z ≤ b ∨ b + Z ≤ a)) ∧
  (Z ∣ (m + i) + (n + j) → ¬ Z ∣ u → Z ≤ a + b)

theorem windows_of_eq {m n k i j : ℕ} (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) (Z : ℕ) :
    windows m n k i j Z (rows m n k i) (cols m n k j) (packet m n k (i,j)) := by
  have gap {a b : ℕ} (h : a ≡ b [MOD Z]) (hl : a < b) : a + Z ≤ b := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp h)
    omega
  constructor
  · intro hz
    have h := normal_carry hi hj he hz
    refine ⟨h,?_⟩
    rcases lt_trichotomy (low m k i * (rows m n k i % Z)) (low n k j * (cols m n k j % Z)) with
      hl|hl|hl
    · exact .inr (.inl (gap h hl))
    · exact .inl hl
    · exact .inr (.inr (gap h.symm hl))
  exact fun hz hu ↦ (reverse_carry hi hj he hz hu).1

/-- P 可以是所有正反窗口的合取，或再加入其他逐格检验。
keep 可以要求严格 Hall 扩张，同时容许增加保留边。 -/
theorem minimal_deletion {ι : Type*} [DecidableEq ι] (E : Finset ι)
    (P : ι → Prop) [DecidablePred P] (allow keep : Finset ι → Prop)
    (down : ∀ {A B}, A ⊆ B → allow B → allow A)
    (up : ∀ {A B}, A ⊆ B → keep A → keep B) :
    (∃ D, allow D ∧ keep (E \ D) ∧ ∀ z ∈ E \ D, P z) ↔
      allow (E.filter fun z ↦ ¬ P z) ∧ keep (E.filter P) := by
  constructor
  · rintro ⟨D,hD,hK,h⟩
    constructor
    · apply down _ hD
      intro z hz
      obtain ⟨he,hp⟩ := mem_filter.mp hz
      exact Classical.byContradiction fun hn ↦ hp (h z (mem_sdiff.mpr ⟨he,hn⟩))
    · exact up (fun z hz ↦ mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h z hz⟩) hK
  rintro ⟨hd,hk⟩
  refine ⟨_,hd,up ?_ hk,?_⟩
  · intro z hz
    obtain ⟨he,hp⟩ := mem_filter.mp hz
    exact mem_sdiff.mpr ⟨he,fun ht ↦ (mem_filter.mp ht).2 hp⟩
  · intro z hz
    obtain ⟨he,hn⟩ := mem_sdiff.mp hz
    exact Classical.byContradiction fun hp ↦ hn (mem_filter.mpr ⟨he,hp⟩)

end Erdos677.Height
