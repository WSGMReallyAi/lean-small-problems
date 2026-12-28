module

public import LeanSmallProblems.Erdos677.QuotientSpread
public import LeanSmallProblems.Erdos677.QuotientEnds

/-!
# 余量乘积的任何公共分母均给出间距上界
-/

@[expose] public section
namespace Erdos677.QuotientTwo
open Finset Period QuotientReal QuotientSquare QuotientEnds QuotientGap

variable {A B n k d y w Z : ℕ}

def limit (k Z : ℕ) :=
  let L := Nat.lcmUpto k
  Z^k * (L * (L*k*(2*L)^(k-1))) * (2*L*L^k)

theorem discrete {t : ℝ} (hk : 2 ≤ k) (ha : 0 < A) (hab : A < B)
    (hh : A.Coprime B) (ht : k * B ∣ Nat.lcmUpto k)
    (hz : 0 < Z) (hx : ∃ X : ℕ, t ^ 2 * Z = X) :
    1 ≤ (Z : ℝ)^k * |h A B k t| * |h A B k (-t)| := by
  obtain ⟨X,hx⟩ := hx
  obtain ⟨g,x,z,hg,hc,h₁,h₂⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right X hz)
  have hv : t^2 * z = (x : ℝ) := by
    rw [h₁,h₂] at hx
    push_cast at hx
    rw [← mul_assoc] at hx
    exact mul_right_cancel₀ (by positivity : (g : ℝ) ≠ 0) hx
  apply (lower hk ha hab hh ht hc hv).trans
  have hw : (z : ℝ) ≤ Z := by
    exact_mod_cast (show z ≤ Z by rw [h₂]; exact Nat.le_mul_of_pos_right _ hg)
  gcongr

theorem near (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B)
    (hy : y ∈ Ioc n (n + k)) :
    point A B d (n+1) ≤ point A B d y ∧ point A B d y ≤ point A B d (n+k) := by
  have hv : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₀ := linear hk hd ha he (mem_Ioc.mpr (by omega) : n+1 ∈ Ioc n (n+k))
  have h₁ := linear hk hd ha he (mem_Ioc.mpr (by omega) : n+k ∈ Ioc n (n+k))
  have h₂ := linear hk hd ha he hy
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
  have hb := sub_nonneg.mpr (show (A : ℝ) ≤ B by exact_mod_cast hab.le)
  constructor
  · rw [← mul_le_mul_iff_left₀ hv,h₀,h₂]
    gcongr
    exact hl
  rw [← mul_le_mul_iff_left₀ hv,h₂,h₁]
  gcongr

theorem span (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B) (ht : k * B ∣ Nat.lcmUpto k) :
    (d : ℝ) * (point A B d (n+k) - point A B d (n+1)) ≤ Nat.lcmUpto k ∧
    point A B d (n+k) ≤ Nat.lcmUpto k := by
  have hv : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₀ := linear hk hd ha he (mem_Ioc.mpr (by omega) : n+1 ∈ Ioc n (n+k))
  have h₁ := linear hk hd ha he (mem_Ioc.mpr (by omega) : n+k ∈ Ioc n (n+k))
  have hu : (k : ℝ) * B ≤ Nat.lcmUpto k := by
    exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos k) ht
  constructor
  · rw [mul_comm,sub_mul,h₀,h₁]
    push_cast
    linarith [show (A : ℝ) ≤ B by exact_mod_cast hab.le,
      show 0 ≤ (k : ℝ)*A by positivity]
  apply le_trans _ hu
  rw [point,div_le_iff₀ hv]
  exact_mod_cast (small hk hd hab he (mem_Ioc.mpr (by omega) : n+k ∈ Ioc n (n+k))).le

theorem threshold (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B) (ht : k * B ∣ Nat.lcmUpto k)
    (hh : A.Coprime B) (hy : y ∈ Ioc n (n + k)) (hw : w ∈ Ioc n (n + k))
    (hz : 0 < Z) (hf : d ^ 2 ∣ Z * (gap A B d y * gap A B d w)) :
    d ≤ limit k Z := by
  let t := Real.sqrt (point A B d y * point A B d w)
  have h₀ (i : ℕ) : 0 ≤ point A B d i := by unfold point; positivity
  have h₁ := near hk hd ha hab he hy
  have h₂ := near hk hd ha hab he hw
  have h₃ : point A B d (n+1) ≤ t := by
    unfold t
    rw [Real.le_sqrt (h₀ _) (mul_nonneg (h₀ _) (h₀ _)),sq]
    exact mul_le_mul h₁.1 h₂.1 (h₀ _) (h₀ _)
  have h₄ : t ≤ point A B d (n+k) := Real.sqrt_le_iff.mpr
    ⟨h₀ _,by rw [sq]; exact mul_le_mul h₁.2 h₂.2 (h₀ _) (h₀ _)⟩
  have h₅ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₆ : (A : ℝ) ≤ B := by exact_mod_cast hab.le
  have h₇ : (B : ℝ) ≤ Nat.lcmUpto k := by
    exact_mod_cast Nat.le_of_dvd (Nat.lcmUpto_pos k) ((dvd_mul_left B k).trans ht)
  have h₈ : ∃ X : ℕ, t ^ 2 * Z = X := by
    obtain ⟨X,hX⟩ := hf
    refine ⟨X,?_⟩
    unfold t
    rw [Real.sq_sqrt (mul_nonneg (h₀ _) (h₀ _))]
    unfold point
    have hi : (Z : ℝ) * ((gap A B d y : ℝ) * gap A B d w) = (d : ℝ)^2 * X :=
      by exact_mod_cast hX
    field_simp
    linarith
  have h₉ := discrete hk ha hab hh ht hz h₈
  obtain ⟨hd₀,hd₁⟩ := span hk hd ha hab he ht
  obtain ⟨hu,hv⟩ := signs hk hd ha hab he
  have hc := QuotientSpread.first h₅ (by positivity) (by positivity) h₆ h₇
    (h₀ _) hd₁ h₃ h₄ hd₀ hu hv
  have hb := QuotientSpread.second (by positivity) (by positivity) h₆ h₇
    (Real.sqrt_nonneg _) (h₄.trans hd₁) k
  have hm := mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (Z : ℝ)^k))
    hb (abs_nonneg _) (by positivity)
  have hr := mul_le_mul_of_nonneg_left h₉ h₅.le
  rw [mul_one,← mul_assoc,← mul_assoc,mul_comm (d : ℝ) ((Z : ℝ)^k),
    mul_assoc ((Z : ℝ)^k) (d : ℝ)] at hr
  unfold limit
  exact_mod_cast hr.trans hm

end Erdos677.QuotientTwo
