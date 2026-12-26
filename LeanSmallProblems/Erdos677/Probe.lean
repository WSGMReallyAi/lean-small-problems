module

public import LeanSmallProblems.Erdos677.Auxiliary

/-!
# 共享一个约分比的任意线性观测

约去模数和两个系数的公共部分后，所有观测都要求同一个行列式整除。
-/

@[expose] public section
namespace Erdos677.Auxiliary
open Finset Packets Signal Readout Deficit

structure Probe where
  q : ℕ
  u : ℤ
  v : ℤ

def Probe.ok (p : Probe) (x y : ℕ) := (p.q : ℤ) ∣ p.u*x + p.v*y
def Probe.eff (p : Probe) := p.q / p.q.gcd (p.u.gcd p.v)

variable {A B C D m n k x y : ℕ} {S : Finset (ℕ × ℕ)} {p : Probe}

theorem Probe.positive (hq : 0 < p.q) : 0 < p.eff :=
  Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)

theorem Probe.reduce (hq : 0 < p.q) (hc : C.Coprime D) (hp : p.ok C D) :
    p.ok x y ↔ p.eff ∣ (det x y C D).natAbs := by
  have cancel : p.eff ∣ (det x y C D).natAbs ↔
      (p.q:ℤ) ∣ p.u * det x y C D ∧ (p.q:ℤ) ∣ p.v * det x y C D := by
    rw [Int.natCast_dvd,Int.natCast_dvd,← Nat.dvd_gcd_iff,← Int.gcd_eq_natAbs,Int.gcd_mul_right]
    unfold eff
    rcases Nat.eq_zero_or_pos (p.u.gcd p.v) with he|he
    · simp [he,Nat.div_self hq]
    exact outside_iff he
  rw [cancel]
  unfold ok at *
  constructor
  · intro h
    constructor
    · rw [show p.u * det x y C D =
        (p.u*x+p.v*y)*D - (p.u*C+p.v*D)*y by unfold det; ring]
      exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left hp _)
    · rw [show p.v * det x y C D =
        (p.u*C+p.v*D)*x - (p.u*x+p.v*y)*C by unfold det; ring]
      exact dvd_sub (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left h _)
  rintro ⟨hu,hv⟩
  obtain ⟨a,b,hab⟩ := hc.isCoprime
  have h : p.u*x+p.v*y =
      (a*x+b*y)*(p.u*C+p.v*D) + b*(p.u*det x y C D) - a*(p.v*det x y C D) := by
    unfold det
    linear_combination -(p.u*x+p.v*y)*hab
  rw [h]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_right hu _))
    (dvd_mul_of_dvd_right hv _)

variable {ι : Type*} {I : Finset ι} {P : ι → Probe}

def modulus (W : ℕ) (I : Finset ι) (P : ι → Probe) :=
  W.lcm (I.lcm fun i ↦ (P i).eff)

def accepts (m n k : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset ι) (P : ι → Probe) (x y : ℕ) :=
  fits m n k S x y ∧ ∀ i ∈ I, (P i).ok x y

theorem modulus_pos {W : ℕ} (hw : 0 < W) (hq : ∀ i ∈ I, 0 < (P i).q) :
    0 < modulus W I P := by
  apply Nat.lcm_pos hw
  apply Nat.pos_of_dvd_of_pos _ (prod_pos (f := fun i ↦ (P i).eff)
    fun i hi ↦ Probe.positive (hq i hi))
  exact Finset.lcm_dvd fun i hi ↦ dvd_prod_of_mem _ hi

theorem compress (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * D)
    (hc : C.Coprime D) (hq : ∀ i ∈ I, 0 < (P i).q) (hv : ∀ i ∈ I, (P i).ok C D) :
    accepts m n k S I P x y ↔
      (modulus (Overlap.mass m n k S) I P : ℤ) ∣ det x y C D := by
  rw [accepts,reading hs hp hc,Int.natCast_dvd,Int.natCast_dvd,modulus,
    Nat.lcm_dvd_iff,Finset.lcm_dvd_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr'
    fun hi ↦ Probe.reduce (hq i hi) hc (hv i hi)

/-- 保持所有附加检验，只有原格子可以支付缺失乘积。 -/
theorem joint (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * D)
    (hc : C.Coprime D) (hq : ∀ i ∈ I, 0 < (P i).q) (hv : ∀ i ∈ I, (P i).ok C D)
    (ha : A.Coprime B) (ha' : 0 < A) (hb' : 0 < B) (r : ℕ) :
    (∃ x y, 0 < x ∧ 0 < y ∧ (∀ i ∈ I, (P i).ok x y) ∧ price m n k A B S x y = r) ↔
      step (modulus (Overlap.mass m n k S) I P) C D A B ∣ r := by
  constructor
  · rintro ⟨x,y,_,_,h,rfl⟩
    let t := cost m n k x y S
    have h₁ : accepts m n k S I P (t*x) (t*y) := by
      refine ⟨(multiply_iff hs).mp dvd_rfl,?_⟩
      intro i hi
      unfold Probe.ok
      rw [Nat.cast_mul,Nat.cast_mul,mul_left_comm,mul_left_comm (P i).v,← mul_add]
      exact dvd_mul_of_dvd_right (h i hi) _
    have hd := divides (A := A) (B := B) hc ((compress hs hp hc hq hv).mp h₁)
    rw [Int.natCast_dvd,det,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,← mul_sub,
      Int.natAbs_mul,Int.natAbs_natCast] at hd
    exact hd
  intro hr
  have hw : 0 < Overlap.mass m n k S := prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz)
  obtain ⟨x,y,hx,hy,hd,he⟩ := construct ha ha' hb' (modulus_pos hw hq)
    (Int.natCast_dvd_natCast.mpr hr)
  obtain ⟨hf,ht⟩ := (compress hs hp hc hq hv).mpr hd
  exact ⟨x,y,hx,hy,ht,by rw [price,(one_iff hs).mpr hf,he,Int.natAbs_natCast,one_mul]⟩

end Erdos677.Auxiliary
