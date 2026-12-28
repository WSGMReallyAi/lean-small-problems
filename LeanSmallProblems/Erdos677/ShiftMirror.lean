module

public import LeanSmallProblems.Erdos677.ShiftGlue
public import LeanSmallProblems.Erdos677.MirrorTotal

/-!
# 同时约束损耗指数和所有镜像位置

同一素数通过全部镜像位置等价于它在两段的最高幂相等。
-/

@[expose] public section
namespace Erdos677.ShiftMirror
open Finset MirrorCost MirrorTotal ShiftPeak ShiftRatio ShiftBinary

variable {s : Finset ℕ} {a b p k d n : ℕ}

theorem side (hp : p.Prime) (ha : 0 < a) (hb : 0 < b) :
    ¬p ∣ debt a b ↔ a.factorization p ≤ b.factorization p := by
  have hd : 0 < debt a b :=
    Nat.div_pos (Nat.gcd_le_left _ ha) (Nat.gcd_pos_of_pos_left _ ha)
  have he := hp.pow_dvd_iff_le_factorization hd.ne' (k := 1)
  rw [pow_one] at he
  rw [he,debt,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd ha.ne' hb.ne',Finsupp.inf_apply]
  omega

theorem rows (hd : k ≤ d) (hp : p.Prime) :
    (∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i) ↔ agree n k d p := by
  have hm : n + k ≤ n + d := by omega
  have h : (∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i) ↔
      ¬p ∣ ∏ i ∈ Icc 1 k, cost (n + d) n k i := by
    simp only [hp.prime.dvd_finsetProd_iff,not_exists,not_and]
  rw [h,total hm,distance,hp.dvd_mul,not_or,side hp (lcmInterval_pos _ _) (lcmInterval_pos _ _),
    side hp (lcmInterval_pos _ _) (lcmInterval_pos _ _),agree]
  omega

theorem joint (hk : 0 < k) (hd : k ≤ d) (hs : ∀ p ∈ s, Nat.Prime p) (h₂ : 2 ∈ s)
    (w : ℕ → ℤ) (H : ℕ) :
    (∃ n, H ≤ n ∧ ∀ p ∈ s, (∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i) ∧
      (p ≠ 2 → amount n k d p = w p)) ↔
    ¬bad k d ∧ ∀ p ∈ s, p ≠ 2 → |w p| ≤ limit k d p := by
  rw [← ShiftGlue.joint hk hs h₂ w H]
  apply exists_congr
  intro n
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  rw [rows hd (hs p hp)]

theorem any_finite (hk : 0 < k) (hd : k ≤ d) (hs : ∀ p ∈ s, Nat.Prime p)
    (h₂ : 2 ∈ s) (H : ℕ) :
    (∃ n, H ≤ n ∧ ∀ p ∈ s, ∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i) ↔ ¬bad k d := by
  rw [← ShiftGlue.finite hk hs h₂ H]
  apply exists_congr
  intro n
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun hp => ?_
  exact rows hd (hs p hp)

end Erdos677.ShiftMirror
