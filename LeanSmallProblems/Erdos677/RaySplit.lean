module

public import LeanSmallProblems.Erdos677.RayRootUnit

/-!
# 平方变量在联合模数上的互素分解

当根与模数不互素时也能把每个完整素数幂分配给一边。
非零分支要求 x 是单位，因此两根重合的素数归入零分支。
-/

@[expose] public section
namespace Erdos677.Ray
open Period RatioGap

variable {S x t a b k m n p q g : ℕ} {R : ℤ}

/-- a 是零分支，b 是单位分支。 -/
def rootSplit (S : ℕ) (R : ℤ) (x a b : ℕ) : Prop :=
  a * b = S ∧ a.Coprime b ∧ a ∣ x ∧ (b : ℤ) ∣ (x : ℤ) - R ∧ b.Coprime x

/-- 若公共素因子在模数中的次数至多为二，平方性排除同一素数幂分摊到两边。 -/
theorem residue_split (hs : 0 < S)
    (hr : ∀ l : ℕ, l.Prime → (l : ℤ) ∣ R → ¬ l ^ 3 ∣ S)
    (h : residueHit S R (t ^ 2)) :
    rootSplit S R (t ^ 2) (S.gcd (t ^ 2)) (S / S.gcd (t ^ 2)) := by
  let x := t ^ 2
  let a := S.gcd x
  let b := S / a
  have ha : 0 < a := Nat.gcd_pos_of_pos_left x hs
  have had : a ∣ x := Nat.gcd_dvd_right _ _
  have hS : a * b = S := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hx : a * (x / a) = x := Nat.mul_div_cancel' had
  have hc : b.Coprime (x / a) := Nat.coprime_div_gcd_div_gcd ha
  have hb : (b : ℤ) ∣ (x : ℤ) - R := by
    apply hc.isCoprime.dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_left (show (a : ℤ) ≠ 0 by positivity)).mp
    rw [← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul, hx, hS]
    exact h
  have hab : a.Coprime b := by
    apply Nat.coprime_of_dvd
    intro l hl hla hlb
    have hlx : l ∣ x := hla.trans had
    have hlR := dvd_sub (Int.natCast_dvd_natCast.mpr hlx)
      ((Int.natCast_dvd_natCast.mpr hlb).trans hb)
    rw [sub_sub_cancel] at hlR
    have hla₂ : l ^ 2 ∣ a := by
      apply Nat.dvd_gcd
      · rw [← hS, sq]
        exact mul_dvd_mul hla hlb
      · exact pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow (show l ∣ t ^ 2 from hlx)) 2
    apply hr l hl hlR
    rw [pow_succ, ← hS]
    exact mul_dvd_mul hla₂ hlb
  refine ⟨hS, hab, had, hb, ?_⟩
  change b.Coprime x
  rw [← hx]
  exact hab.symm.mul_right hc

theorem rootSplit.hit (h : rootSplit S R x a b) : residueHit S R x := by
  unfold residueHit
  rw [← h.1, Nat.cast_mul]
  exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr h.2.2.1) h.2.2.2.1

theorem rootSplit.unique (hs : 0 < S) (h : rootSplit S R x a b) :
    a = S.gcd x ∧ b = S / S.gcd x := by
  have ha : S.gcd x = a := by
    rw [← h.1, h.2.2.2.2.gcd_mul_right_cancel, Nat.gcd_eq_left h.2.2.1]
  rw [ha, ← h.1]
  exact ⟨rfl, (Nat.div_eq_of_eq_mul_left
    (Nat.pos_of_dvd_of_pos ((dvd_mul_right a b).trans h.1.dvd) hs) (mul_comm _ _)).symm⟩

theorem rootSplit.coprime_root (h : rootSplit S R x a b) : b.Coprime R.natAbs := by
  apply Nat.coprime_of_dvd
  intro l hl hlb hlR
  have hd := dvd_add ((Int.natCast_dvd_natCast.mpr hlb).trans h.2.2.2.1) (Int.natCast_dvd.mpr hlR)
  rw [sub_add_cancel] at hd
  exact hl.not_dvd_one ((Nat.dvd_gcd hlb (Int.natCast_dvd_natCast.mp hd)).trans
    h.2.2.2.2.gcd_eq_one.dvd)

/-- 在同一个 t 上，对所有可用的 D 同时存在唯一的两块。 -/
theorem joint_splits (hk : 3 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    ∃ t : ℕ, 0 < t ∧ g * t = spanCap k A B p q ∧ t ^ 2 ≤ squareCeiling k A B p q ∧
      ∀ D : ℕ, usable k A B p q D →
        let S := jointMod k A B p q D
        rootSplit S (jointRoot k A B p q D) (t ^ 2) (S.gcd (t ^ 2)) (S / S.gcd (t ^ 2)) := by
  intro A B
  obtain ⟨t,ht,hg,hu,hh⟩ := joint_hits hk hm he hx hy
  refine ⟨t,ht,hg,hu,fun D hd ↦ ?_⟩
  have hG : 0 < spanCap k A B p q :=
    unitCap_pos _ _ _ (Nat.pos_of_dvd_of_pos (spanBudget_dvd _ _ _ _ _) (offsetLcm_pos _))
  exact residue_split (jointMod_pos hG hd.1)
    (fun _ hl ↦ jointRoot_thin hk hm he hx hy hd hl) (hh D hd)

end Erdos677.Ray
