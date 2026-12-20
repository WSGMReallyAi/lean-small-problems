module

public import LeanSmallProblems.Erdos677.Blend

/-!
# 有限高度和部分格子的幂界

只给起点上限时保留两个周期编号。若任意子集通过了足量的格子，
原来的较弱幂界就足以去掉两个编号并决定相等性。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Signal Period Readout

variable {k m n : ℕ} {U : Plan k} {S : Finset (ℕ × ℕ)}

theorem finite_height (H : ℕ) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ m ≤ H ∧ U.realizes m n ∧ P m n) ↔
    ∃ a ≤ H / U.W, ∃ b ≤ H / U.W,
      let x := U.right + U.W * a
      let y := U.left + U.W * b
      y + k ≤ x ∧ x ≤ H ∧ U.realizes x y ∧ P x y := by
  constructor
  · rintro ⟨m,n,hm,hh,hu,hp⟩
    obtain ⟨hx,hy⟩ := Plan.residues hu
    refine ⟨m / U.W,Nat.div_le_div_right hh,n / U.W,Nat.div_le_div_right (by omega),?_⟩
    dsimp only
    rw [← hx,← hy,Nat.mod_add_div,Nat.mod_add_div]
    exact ⟨hm,hh,hu,hp⟩
  · rintro ⟨a,_,b,_,hh⟩
    exact ⟨_,_,hh⟩

lemma rough (hk : 0 < k) (hm : n + k ≤ m) :
    2 ^ k * Nat.lcmUpto k * coef m n k ≤ 32 ^ k := by
  have hl := lcmUpto_le_four_pow k
  calc
    _ ≤ 2 ^ k * 4 ^ k * 4 ^ k :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) ((coef_le hk hm).trans hl)
    _ = 32 ^ k := by simp only [← mul_pow]; rfl

theorem dense {c : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (hc : 32 ^ k ≤ c ^ S.card)
    (hu : ∀ z ∈ S, c ≤ packet m n k z) :
    2 ^ k * Nat.lcmUpto k * coef m n k ≤ Overlap.mass m n k S := by
  calc
    _ ≤ 32 ^ k := rough hk hm
    _ ≤ c ^ S.card := hc
    _ = ∏ _z ∈ S, c := (prod_const c).symm
    _ ≤ _ := prod_le_prod hu

/-- 选定一部分格子。若其指定质量足够，其余条件可统一留到解码后。 -/
theorem weak_inverse (hk : 0 < k) (hs : S ⊆ grid k)
    (ht : 32 ^ k ≤ ∏ z ∈ S, U.u z) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.realizes m n ∧ P m n ∧
      coef n m k < coef m n k ∧ fits m n k S (coef n m k) (coef m n k) ∧
      (m + 1) ^ k ≤ limit k U.W) ↔
    U.passes ∧ P U.right U.left := by
  rw [← Plan.inverse hk]
  apply exists_congr
  intro m
  apply exists_congr
  intro n
  refine and_congr_right fun hm ↦ and_congr_right fun hu ↦ and_congr_right fun _ ↦ ?_
  have he : 2 ^ k * Nat.lcmUpto k * coef m n k ≤ Overlap.mass m n k S :=
    ((rough hk hm).trans ht).trans_eq (prod_congr rfl fun z hz ↦ (hu _ (hs hz)).symm)
  rw [region_iff hs hk hm he,Plan.total_eq hu]

/-- 对整族允许的起点给出严格幂界的充要判据，包括没有可行起点的情况。 -/
theorem strict_family (hk : 0 < k) (hs : S ⊆ grid k)
    (ht : 32 ^ k ≤ ∏ z ∈ S, U.u z) (P : ℕ → ℕ → Prop) :
    (∀ m n, n + k ≤ m → U.realizes m n → P m n →
      coef n m k < coef m n k → fits m n k S (coef n m k) (coef m n k) →
      limit k U.W < (m + 1) ^ k) ↔ ¬ (U.passes ∧ P U.right U.left) := by
  rw [← weak_inverse hk hs ht]
  simp only [not_exists,not_and,not_le]

end Erdos677.Height
