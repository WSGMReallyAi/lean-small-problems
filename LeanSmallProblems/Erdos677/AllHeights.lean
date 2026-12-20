module

public import LeanSmallProblems.Erdos677.Anchor

/-!
# 任意高度的补充同余

全表通过给出低位相同。只需再比较两个商模 q 的余数，q 由高度差额决定。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Period Packets Signal Readout
open scoped Nat

variable {m n k q : ℕ}

def baseMod (m n k : ℕ) := (k - 1)! * Signal.total m n k * Signal.total m n k

def nextDigit (m n k q : ℕ) :=
  coef n m k * prodI m k / baseMod m n k ≡
    coef m n k * prodI n k / baseMod m n k [MOD q]

def enough (m n k q : ℕ) :=
  max (coef n m k) (coef m n k) * Nat.lcmUpto k * (m + k) ^ k <
    (Signal.total m n k * (m + 1) ^ k) * q

theorem join_digits {x y d : ℕ} (h : x ≡ y [MOD d]) (h' : x / d ≡ y / d [MOD q]) :
    x ≡ y [MOD d * q] := by
  have e : x % d = y % d := h
  have a := (h'.mul_left' d).add_left (x % d)
  rwa [Nat.mod_add_div,e,Nat.mod_add_div] at a

theorem any_height (hk : 0 < k) (hm : n + k ≤ m) (hq : enough m n k q) :
    lcmInterval m k = lcmInterval n k ↔
      allFit m n k ∧ (m + 1) ^ k ≤ limit k (Signal.total m n k) ∧ nextDigit m n k q := by
  constructor
  · intro he
    have hh := necessary hk hm he
    refine ⟨hh.1.2,hh.2,?_⟩
    unfold nextDigit
    rw [mul_comm (coef n m k),mul_comm (coef m n k),(exact_ratio m n k).mp he]
  rintro ⟨hf,hb,hd⟩
  have hs := score_mod (S := grid k) Subset.rfl hk (coef n m k) (coef m n k) (m := m) (n := n)
  unfold allFit at hf
  rw [score_full hf] at hs
  have hh : max (coef n m k) (coef m n k) * (m+k)^k < baseMod m n k * q := by
    apply Nat.lt_of_mul_lt_mul_right (a := Nat.lcmUpto k)
    calc
      _ = max (coef n m k) (coef m n k) * Nat.lcmUpto k * (m+k)^k := by ring
      _ < _ := hq
      _ ≤ Signal.total m n k * limit k (Signal.total m n k) * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hb)
      _ = _ := by unfold limit baseMod; ring
  have he := (join_digits (d := baseMod m n k) hs hd).eq_of_lt_of_lt
    ((Nat.mul_le_mul (le_max_left _ _) (prodI_le_pow m k)).trans_lt hh)
    ((Nat.mul_le_mul (le_max_right _ _)
      ((prodI_le_pow n k).trans (Nat.pow_le_pow_left (by omega) k))).trans_lt hh)
  apply (exact_ratio m n k).mpr
  rwa [mul_comm (prodI m k),mul_comm (prodI n k)]

def radix (m n k : ℕ) :=
  max (coef n m k) (coef m n k) * Nat.lcmUpto k * (m + k) ^ k /
    (Signal.total m n k * (m + 1) ^ k) + 1

theorem min_radix : enough m n k q ↔ radix m n k ≤ q := by
  have hp : 0 < Signal.total m n k := prod_pos fun _ hz ↦ packet_pos _ _ _ hz
  unfold enough radix
  rw [mul_comm _ q,← Nat.div_lt_iff_lt_mul (Nat.mul_pos hp (pow_pos (Nat.succ_pos m) k))]
  rfl

theorem Plan.check_all {U : Plan k} (hk : 0 < k) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.aligned m n ∧ P m n) ↔
    18 * k ≤ U.W ∧ U.left + k ≤ U.right ∧ U.aligned U.right U.left ∧ P U.right U.left := by
  constructor
  · rintro ⟨m,n,hm,hu,hp⟩
    obtain ⟨hr,he⟩ := Plan.recover_iff.mp hu
    have ht := mass_floor hk hm he
    rw [Plan.total_eq hr] at ht
    exact ⟨ht,(Plan.direct hk P).mp ⟨m,n,hm,hr,hp,he⟩⟩
  · exact fun h ↦ ⟨_,_,h.2⟩

end Erdos677.Height
