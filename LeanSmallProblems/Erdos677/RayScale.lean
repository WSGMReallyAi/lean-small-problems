module

public import LeanSmallProblems.Erdos677.RationalProfile
public import LeanSmallProblems.Erdos677.ExactRay

/-!
# 缩放后的共同因数

缩放系数任取互素的一对。把共同因数分成原来的共同部分与两个互素的因子。
若不限制系数大小，则任意正开区间内都能同时实现这两个因子的任意允许值。
-/

@[expose] public section
namespace Erdos677.RayScale
open JetDefect RationalFive

variable {x y k A B U V G a b u v m n : ℕ} {l h : ℝ}

def weight (A B a b : ℕ) := Nat.gcd (a * A) (b * B)

def extra (U V a b : ℕ) := a.gcd U * b.gcd V

theorem cross (hc : a.Coprime b) (hd : U.Coprime V) :
    (a * V).gcd (b * U) = extra U V a b := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) ?_)
  · obtain ⟨r,s,hr,hs,he⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_left (a * V) (b * U))
    have ht : r * s ∣ b * U := he ▸ Nat.gcd_dvd_right _ _
    rw [← he]
    exact Nat.mul_dvd_mul
      (Nat.dvd_gcd hr ((hc.of_dvd_left hr).dvd_mul_left.mp ((dvd_mul_right _ _).trans ht)))
      (Nat.dvd_gcd ((hd.symm.of_dvd_left hs).dvd_mul_right.mp
        ((dvd_mul_left _ _).trans ht)) hs)
  unfold extra
  rw [mul_comm]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

theorem formula (hc : a.Coprime b) (hd : U.Coprime V) (G : ℕ) :
    weight (V * G) (U * G) a b = extra U V a b * G := by
  unfold weight
  rw [← mul_assoc,← mul_assoc,Nat.gcd_mul_right,cross hc hd]

theorem interval (hc : a.Coprime b) (x y k : ℕ) :
    weight (lcmInterval x k) (lcmInterval y k) a b =
      extra (defect y x k) (defect x y k) a b * common x y k := by
  have hg : common y x k = common x y k := Nat.gcd_comm _ _
  rw [← split x y k,← split y x k,hg,formula hc (coprime y x k)]

lemma bounds (hc : a.Coprime b) (ha : 0 < A) :
    A.gcd B ∣ weight A B a b ∧ weight A B a b ∣ A.lcm B := by
  have ht : 0 < A.gcd B := Nat.gcd_pos_of_pos_left _ ha
  have he := formula hc (Nat.coprime_div_gcd_div_gcd ht).symm (A.gcd B)
  have hl := Nat.lcm_mul_right (A / A.gcd B) (A.gcd B) (B / A.gcd B)
  rw [(Nat.coprime_div_gcd_div_gcd ht).lcm_eq_mul] at hl
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
    Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)] at he hl
  rw [he,hl,mul_comm (A / A.gcd B)]
  exact ⟨dvd_mul_left _ _,Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)) (dvd_refl _)⟩

lemma same (hu : u.Coprime v) (ha : a.Coprime b)
    (hd : u * b ≡ a * v [MOD U * V]) :
    u.gcd U = a.gcd U ∧ v.gcd V = b.gcd V := by
  have he := (RationalProfile.complete hu ha).mp hd
  have h₁ (d : ℕ) (ht : d ∣ U) : d ∣ u ↔ d ∣ a := by
    simpa [RationalRead.align,Nat.modEq_zero_iff_dvd] using
      he d (ht.trans (dvd_mul_right _ _)) 1 0
  have h₂ (d : ℕ) (ht : d ∣ V) : d ∣ v ↔ d ∣ b := by
    have hf := he d (ht.trans (dvd_mul_left _ _)) 0 1
    simp only [RationalRead.align,mul_zero,mul_one] at hf
    exact ⟨fun hv => Nat.modEq_zero_iff_dvd.mp ((hf.mp hv.zero_modEq_nat).symm),
      fun hb => Nat.modEq_zero_iff_dvd.mp ((hf.mpr hb.zero_modEq_nat).symm)⟩
  constructor
  · exact Nat.dvd_antisymm
      (Nat.dvd_gcd ((h₁ _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((h₁ _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _))
        (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((h₂ _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ((h₂ _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _))
      (Nat.gcd_dvd_right _ _))

theorem realize (hd : U.Coprime V) (hU : 0 < U) (hV : 0 < V)
    (hl : 0 ≤ l) (hh : l < h) (hm : m ∣ U) (hn : n ∣ V) :
    ∃ a b, valid l h (a,b) ∧ a.gcd U = m ∧ b.gcd V = n := by
  have hc := (hd.of_dvd_left hm).of_dvd_right hn
  obtain ⟨a,b,hab,he⟩ := RationalProfile.lift hc (Nat.pos_of_dvd_of_pos hm hU)
    (Nat.pos_of_dvd_of_pos hn hV) (Nat.mul_pos hU hV) hl hh
  obtain ⟨hf,hg⟩ := same hc hab.2.2.1 he
  exact ⟨a,b,hab,hf.symm.trans (Nat.gcd_eq_left hm), hg.symm.trans (Nat.gcd_eq_left hn)⟩

/-- 方向的实数范围不限制多出的因子，若要限制它就必须利用其他信息。 -/
theorem spectrum (hd : U.Coprime V) (hU : 0 < U) (hV : 0 < V)
    (hl : 0 ≤ l) (hh : l < h) (t : ℕ) :
    (∃ a b, valid l h (a,b) ∧ extra U V a b = t) ↔ t ∣ U * V := by
  constructor
  · rintro ⟨a,b,_,rfl⟩
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  intro ht
  obtain ⟨m,n,hm,hn,rfl⟩ := Nat.dvd_mul.mp ht
  obtain ⟨a,b,hab,he,hf⟩ := realize hd hU hV hl hh hm hn
  exact ⟨a,b,hab,by rw [extra,he,hf]⟩

end Erdos677.RayScale
