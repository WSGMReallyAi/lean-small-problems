module

public import LeanSmallProblems.Erdos677.Separation

/-!
# 通过任意联合模数的辅助系数与行列式的精确值域

固定互素对 (A,B) 和真实约分比 (C,D)。令通过条件为 M ∣ xD-yC。
所有正系数对可实现的有向行列式 xB-yA 正好组成一个整数理想。
-/

@[expose] public section
namespace Erdos677.Auxiliary
open Finset Packets Signal Readout Deficit

variable {A B C D M m n k x y t : ℕ} {S : Finset (ℕ × ℕ)}

def det (x y A B : ℕ) : ℤ := (x : ℤ)*B - y*A

def step (M C D A B : ℕ) := M.gcd (det C D A B).natAbs

theorem divides (hc : C.Coprime D) (h : (M : ℤ) ∣ det x y C D) :
    (step M C D A B : ℤ) ∣ det x y A B := by
  obtain ⟨u,v,hu⟩ := hc.isCoprime
  have hs : (step M C D A B : ℤ) ∣ det C D A B :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hm : (step M C D A B : ℤ) ∣ det x y C D :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans h
  have he : det x y A B = (u*x + v*y) * det C D A B + (u*A + v*B) * det x y C D := by
    unfold det
    linear_combination -((x:ℤ)*B-y*A) * hu
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hs _) (dvd_mul_of_dvd_right hm _)

/-- 输入两个系数对、联合模数和任意整数倍数。取 l = 1 得到最小正行列式。 -/
def build (M C D A B : ℕ) (l : ℤ) : ℕ × ℕ :=
  let s := Int.gcdA A B
  let t := Int.gcdB A B
  let u := Int.gcdA M (det C D A B) * l
  let v := Int.gcdB M (det C D A B) * l
  let a : ℤ := v*C + M*u*t
  let b : ℤ := v*D - M*u*s
  let j : ℤ := (a.natAbs : ℤ) + b.natAbs + 1
  ((a + (M:ℤ)*j*A).toNat,(b + (M:ℤ)*j*B).toNat)

/-- 先解两个 Bézout 等式，再沿 (A,B) 平移。 -/
theorem build_spec (ha : A.Coprime B) (ha' : 0 < A) (hb' : 0 < B) (hm : 0 < M)
    (C D : ℕ) (l : ℤ) :
    let z := build M C D A B l
    0 < z.1 ∧ 0 < z.2 ∧ (M : ℤ) ∣ det z.1 z.2 C D ∧
      det z.1 z.2 A B = (step M C D A B : ℤ) * l := by
  let s := Int.gcdA A B
  let t := Int.gcdB A B
  have hs : (A:ℤ)*s + B*t = 1 := by
    unfold s t
    rw [← Int.gcd_eq_gcd_ab,Int.gcd_eq_natAbs,Int.natAbs_natCast,Int.natAbs_natCast,
      ha.gcd_eq_one,Nat.cast_one]
  have hg : (step M C D A B : ℤ) = (M : ℤ) * Int.gcdA M (det C D A B) +
      det C D A B * Int.gcdB M (det C D A B) := by
    rw [← Int.gcd_eq_gcd_ab,Int.gcd_eq_natAbs,Int.natAbs_natCast]; rfl
  let u := Int.gcdA M (det C D A B) * l
  let v := Int.gcdB M (det C D A B) * l
  let a : ℤ := v*C + M*u*t
  let b : ℤ := v*D - M*u*s
  let j : ℤ := (a.natAbs : ℤ) + b.natAbs + 1
  have hj : 0 < j := by unfold j; omega
  have shift (i : ℕ) (hi : 0 < i) : j ≤ (M:ℤ)*j*i := by
    rw [mul_right_comm]
    exact le_mul_of_one_le_left hj.le (by exact_mod_cast Nat.mul_pos hm hi)
  have hx : 0 < a + (M:ℤ)*j*A := by have := shift A ha'; unfold j at *; omega
  have hy : 0 < b + (M:ℤ)*j*B := by have := shift B hb'; unfold j at *; omega
  change 0 < (a + (M:ℤ)*j*A).toNat ∧ 0 < (b + (M:ℤ)*j*B).toNat ∧
    (M:ℤ) ∣ det (a + (M:ℤ)*j*A).toNat (b + (M:ℤ)*j*B).toNat C D ∧
    det (a + (M:ℤ)*j*A).toNat (b + (M:ℤ)*j*B).toNat A B = (step M C D A B : ℤ)*l
  refine ⟨by omega,by omega,?_⟩
  unfold det
  rw [Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le]
  constructor
  · refine ⟨u*(t*D+s*C)+j*((A:ℤ)*D-B*C),?_⟩
    unfold a b; ring
  · rw [hg]
    unfold a b u v det
    linear_combination (M:ℤ) * Int.gcdA M ((C:ℤ)*B-D*A) * l * hs

theorem construct (ha : A.Coprime B) (ha' : 0 < A) (hb' : 0 < B) (hm : 0 < M)
    {r : ℤ} (hr : (step M C D A B : ℤ) ∣ r) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (M : ℤ) ∣ det x y C D ∧ det x y A B = r := by
  obtain ⟨l,rfl⟩ := hr
  exact ⟨_,_,build_spec ha ha' hb' hm C D l⟩

theorem spectrum (ha : A.Coprime B) (ha' : 0 < A) (hb' : 0 < B) (hc : C.Coprime D)
    (hm : 0 < M) (r : ℤ) :
    (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ (M : ℤ) ∣ det x y C D ∧ det x y A B = r) ↔
      (step M C D A B : ℤ) ∣ r := by
  refine ⟨?_,construct ha ha' hb' hm⟩
  rintro ⟨x,y,_,_,h,rfl⟩
  exact divides hc h

theorem reading (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * D)
    (hc : C.Coprime D) :
    fits m n k S x y ↔ (Overlap.mass m n k S : ℤ) ∣ det x y C D := by
  rw [Signal.fits_iff hs hp hc,Nat.ModEq.comm,Nat.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
  rfl

theorem repair (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * D)
    (hc : C.Coprime D) :
    cost m n k x y S ∣ t ↔ (Overlap.mass m n k S : ℤ) ∣ (t:ℤ) * det x y C D := by
  rw [multiply_iff hs,reading hs hp hc]
  unfold det
  rw [Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,← mul_sub]

theorem reduced (m n k : ℕ) :
    ∃ C D : ℕ, prodI m k * C = prodI n k * D ∧ C.Coprime D := by
  let G := (prodI m k).gcd (prodI n k)
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ (by
    rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  let C := prodI n k / G
  let D := prodI m k / G
  have hu : G * C = prodI n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : G * D = prodI m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  refine ⟨C,D,?_,(Nat.coprime_div_gcd_div_gcd hg).symm⟩
  rw [← hu,← hv]; ring

theorem score_step (hs : S ⊆ grid k) (hp : prodI m k * C = prodI n k * D)
    (hc : C.Coprime D) :
    score m n k S A B = step (Overlap.mass m n k S) C D A B := by
  rw [score_eq hs hp hc,step,det,show (C:ℤ)*B - D*A = -((A:ℤ)*D - B*C) by ring,
    Int.natAbs_neg]

def price (m n k A B : ℕ) (S : Finset (ℕ × ℕ)) (x y : ℕ) :=
  cost m n k x y S * (det x y A B).natAbs

/-- 即使辅助系数可以部分失败，每个价格仍是周期系数得分的整数倍。 -/
theorem lower (hs : S ⊆ grid k) :
    score m n k S A B ∣ price m n k A B S x y := by
  let t := cost m n k x y S
  have ht := distance (t := t * cost m n k A B S) hs
    (dvd_mul_right t _) (dvd_mul_left (cost m n k A B S) t)
  rw [← Deficit.split m n k A B S,mul_right_comm,Nat.cast_mul,Nat.cast_mul] at ht
  exact Nat.dvd_of_mul_dvd_mul_right (pos hs) ht

/-- 最优值可由正且全通过的辅助系数实现。 -/
theorem optimal (hs : S ⊆ grid k) (ha : A.Coprime B) (ha' : 0 < A) (hb' : 0 < B)
    (r : ℕ) :
    (∃ x y, 0 < x ∧ 0 < y ∧ fits m n k S x y ∧ price m n k A B S x y = r) ↔
      score m n k S A B ∣ r := by
  constructor
  · rintro ⟨x,y,_,_,_,rfl⟩
    exact lower hs
  intro hr
  obtain ⟨C,D,hp,hc⟩ := reduced m n k
  rw [score_step hs hp hc] at hr
  obtain ⟨x,y,hx,hy,hd,he⟩ := construct ha ha' hb'
    (show 0 < Overlap.mass m n k S from prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz))
    (Int.natCast_dvd_natCast.mpr hr)
  have hf := (reading hs hp hc).mpr hd
  exact ⟨x,y,hx,hy,hf,by rw [price,(one_iff hs).mpr hf,he,Int.natAbs_natCast,one_mul]⟩

theorem strict_iff (hs : S ⊆ grid k) (ha : A.Coprime B) (ha' : 0 < A) (hb' : 0 < B) :
    (∃ x y, 0 < price m n k A B S x y ∧ price m n k A B S x y < Overlap.mass m n k S) ↔
      ¬ fits m n k S A B := by
  constructor
  · rintro ⟨x,y,hp,hl⟩ hf
    exact hl.not_ge ((score_full hf).symm.le.trans (Nat.le_of_dvd hp (lower hs)))
  intro hn
  have h := Deficit.split m n k A B S
  have hw : 0 < Overlap.mass m n k S := prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz)
  have hp := Nat.pos_of_dvd_of_pos (show score m n k S A B ∣ Overlap.mass m n k S from
    ⟨_,h.symm⟩) hw
  have hc : 1 < cost m n k A B S := lt_of_le_of_ne (pos hs) (Ne.symm (mt (one_iff hs).mp hn))
  obtain ⟨x,y,_,_,_,he⟩ := (optimal hs ha ha' hb' _).mpr dvd_rfl
  refine ⟨x,y,he.symm ▸ hp,?_⟩
  rw [he,← h]
  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hc hp

end Erdos677.Auxiliary
