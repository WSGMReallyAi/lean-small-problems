module

public import LeanSmallProblems.Erdos677.Restriction

/-!
# 弱幂界的短区间与唯一候选

总量足够大时，无需格子通过。总量小的例外只可能在长度的线性范围内。
-/

@[expose] public section
namespace Erdos677.Height
open scoped Nat
open Signal Packets Period Readout
variable {m n k W : ℕ} {U : Plan k}

theorem cutoff (hk : 0 < k) : (k - 1)! * Nat.lcmUpto k ≤ (16 * k) ^ (k - 1) := by
  by_cases h : k = 1
  · subst k
    rw [← lcmInterval_zero_eq_lcmUpto,lcmInterval_eq_lcmI]
    simp [lcmI]
  have hh : Nat.lcmUpto k ≤ 16 ^ (k - 1) := by
    apply (lcmUpto_le_four_pow k).trans
    rw [show 16 = (4 : ℕ) ^ 2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_pow,mul_comm]
  exact Nat.mul_le_mul hh ((Nat.factorial_le_pow _).trans
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

theorem short (hk : 0 < k) (hb : (m + 1) ^ k ≤ limit k W) : m < max (16 * k) W := by
  have hl : limit k W ≤ max (16 * k) W ^ k := by
    calc
      _ = ((k - 1)! * Nat.lcmUpto k) * W := by unfold limit; ring
      _ ≤ max (16 * k) W ^ (k - 1) * max (16 * k) W :=
        Nat.mul_le_mul ((cutoff hk).trans (Nat.pow_le_pow_left (le_max_left _ _) _))
          (le_max_right _ _)
      _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hk]
  by_contra! hm
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_of_le hm) hk.ne').not_ge (hb.trans hl)

theorem weak_direct (hk : 0 < k) (ht : 16 * k ≤ U.W) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.realizes m n ∧ P m n ∧ (m + 1) ^ k ≤ limit k U.W) ↔
    U.left + k ≤ U.right ∧ U.realizes U.right U.left ∧ P U.right U.left ∧
      (U.right + 1) ^ k ≤ limit k U.W := by
  constructor
  · rintro ⟨m,n,hm,hu,hp,hb⟩
    have hh := short hk hb
    rw [max_eq_right ht] at hh
    obtain ⟨hx,hy⟩ := Plan.residues hu
    rw [Nat.mod_eq_of_lt hh] at hx
    rw [Nat.mod_eq_of_lt (by omega : n < U.W)] at hy
    exact hx ▸ hy ▸ (show n + k ≤ m ∧ U.realizes m n ∧ P m n ∧
      (m + 1) ^ k ≤ limit k U.W from ⟨hm,hu,hp,hb⟩)
  · exact fun h ↦ ⟨_,_,h⟩

def allFit (m n k : ℕ) := fits m n k (grid k) (coef n m k) (coef m n k)

/-- 任意附加条件下，低处保留原来的弱幂界，高处只读标准代表元的行列等式。 -/
theorem split (hk : 0 < k) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.realizes m n ∧ P m n ∧ allFit m n k ∧ (m + 1) ^ k ≤ limit k U.W) ↔
    (U.left + k ≤ U.right ∧ U.aligned U.right U.left ∧ P U.right U.left) ∨
    (∃ m n, m + 1 < 65 * k ∧ n + k ≤ m ∧ U.realizes m n ∧ P m n ∧ allFit m n k ∧
      (m + 1) ^ k ≤ limit k U.W) := by
  rw [← Plan.direct hk]
  constructor
  · rintro ⟨m,n,hm,hu,hp,hf,hb⟩
    rcases lt_or_ge (m + 1) (65 * k) with ht|ht
    · exact .inr ⟨m,n,ht,hm,hu,hp,hf,hb⟩
    · rw [← Plan.total_eq hu] at hb
      exact .inl ⟨m,n,hm,hu,hp,(high hk hm ht).mpr ⟨hf,hb⟩⟩
  · rintro (⟨m,n,hm,hu,hp,he⟩|⟨m,n,_,h⟩)
    · obtain ⟨⟨_,hf⟩,hb⟩ := necessary hk hm he
      rw [Plan.total_eq hu] at hb
      exact ⟨m,n,hm,hu,hp,hf,hb⟩
    · exact ⟨m,n,h⟩

end Erdos677.Height
