module

public import LeanSmallProblems.Erdos677.Exclusive

/-!
# 独占层与行列式的联合检验

放大逐格模数，保留真实约分比对共同尺度及正反窗口的全部检验。
-/

@[expose] public section
namespace Erdos677.Exclusive
open Finset Packets Readout Period Auxiliary

variable {m n k A B C F c : ℕ} {S : Finset (ℕ × ℕ)}

def weight (m n k : ℕ) (S : Finset (ℕ × ℕ)) := ∏ z ∈ S, part m n k z

def accepts (m n k : ℕ) (S : Finset (ℕ × ℕ)) (A B : ℕ) :=
  ∀ z ∈ S, (A : ℤ) * (point m n k z).1 ≡ B * (point m n k z).2
    [ZMOD (part m n k z : ℤ)]

/-- 任意保留区域的所有加强同余合并成一次行列式整除。 -/
theorem criterion (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * F)
    (hc : C.Coprime F) :
    accepts m n k S A B ↔ weight m n k S ∣ (det A B C F).natAbs := by
  have h₁ : ∀ z ∈ S,
      ((A : ℤ) * (point m n k z).1 ≡ B * (point m n k z).2 [ZMOD (part m n k z : ℤ)]) ↔
        part m n k z ∣ (det A B C F).natAbs := by
    intro z hz
    have h := Lift.forms_eq (primitive_point m n (hs hz)) hc.isCoprime
      (sample (hs hz) hp) (A : ℤ) (-(B : ℤ))
    rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg] at h
    have hsymm (u v q : ℤ) : (u ≡ v [ZMOD q]) ↔ (v ≡ u [ZMOD q]) :=
      ⟨Int.ModEq.symm,Int.ModEq.symm⟩
    rw [hsymm,Int.modEq_iff_dvd,Int.natCast_dvd,
      ← Nat.gcd_eq_left_iff_dvd,h,Nat.gcd_eq_left_iff_dvd]
    rfl
  constructor
  · intro h
    exact prod_dvd_of_isRelPrime (fun _ hz _ hw hne ↦ Nat.coprime_iff_isRelPrime.mp
      (coprime m n (hs hz) (hs hw) hne)) (fun z hz ↦ (h₁ z hz).mp (h z hz))
  exact fun h z hz ↦ (h₁ z hz).mpr ((dvd_prod_of_mem _ hz).trans h)

theorem periodic_test (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * F)
    (hc : C.Coprime F) :
    accepts m n k S (coef n m k) (coef m n k) ↔ weight m n k S ∣ delta m n k C F := by
  rw [criterion hs hp hc,delta,show det (coef n m k) (coef m n k) C F =
    -det C F (coef n m k) (coef m n k) by unfold det; ring, Int.natAbs_neg]

/-- 代入旧的行列式上界，可容许的删除乘积也乘上 L_k / D。 -/
theorem retained (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * F)
    (hc : C.Coprime F) (hm : n + k < m)
    (ht : c * delta m n k C F < Signal.total m n k)
    (hd : weight m n k (grid k \ S) ≤ Nat.lcmUpto k / D m n k * c) :
    universal m n k C F ∧ accepts m n k S C F ∧
    delta m n k C F < weight m n k S ∧
    (accepts m n k S (coef n m k) (coef m n k) ↔ lcmInterval m k = lcmInterval n k) := by
  have hdvd := (D_dvd m n k).trans (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1))
  have hpos := Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos k) hdvd) (D_pos m n k)
  have hu : delta m n k C F < weight m n k S := by
    apply Nat.lt_of_mul_lt_mul_left (a := weight m n k (grid k \ S))
    rw [weight,weight,prod_sdiff hs,gain]
    apply (Nat.mul_le_mul_right _ hd).trans_lt
    rw [mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left ht hpos
  refine ⟨(universal_iff hm).mpr hp,fun _ hz ↦ sample (hs hz) hp,hu,?_⟩
  rw [periodic_test hs hp hc,← zero_iff hp hc]
  constructor
  · intro h
    by_contra! hh
    exact hu.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hh) h)
  exact fun he ↦ he.symm ▸ dvd_zero _

/-- 同一对辅助系数用于所有尺度、所有窗口、所有允许删除的区域。 -/
theorem simultaneous (hk : 0 < k) (hm : n + k < m) (hl : Signal.large m n k)
    (hb : 24 * c * k ≤ m + 1) :
    ∃ C F, C.Coprime F ∧ universal m n k C F ∧
      ∀ S ⊆ grid k, weight m n k (grid k \ S) ≤ Nat.lcmUpto k / D m n k * c ^ k →
      accepts m n k S C F ∧ delta m n k C F < weight m n k S ∧
      (accepts m n k S (coef n m k) (coef m n k) ↔ lcmInterval m k = lcmInterval n k) := by
  obtain ⟨C,F,hp,hc⟩ := reduced m n k
  have ht := strong_bound hk hm.le hp hc hl hb
  exact ⟨C,F,hc,(universal_iff hm).mpr hp,fun _ hs hd ↦ (retained hs hp hc hm ht hd).2⟩

end Erdos677.Exclusive
