module

public import LeanSmallProblems.Erdos677.WindowProbe

/-!
# 辅助系数同时通过有限及无限观测的精确分界
-/

@[expose] public section
namespace Erdos677.Auxiliary
open Finset Packets Signal Readout Deficit Period Erdos677.Height
open scoped Nat

variable {m n k x y C D A B : ℕ} {S : Finset (ℕ × ℕ)}

def jointStep (m n k C D A B : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset Query) :=
  step (modulus (Overlap.mass m n k S) I (Query.read m n k)) C D A B

theorem finite_iff (hs : S ⊆ grid k) (hm : n + k < m)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (ha : A.Coprime B) (ha' : 0 < A) (hb' : 0 < B)
    (I : Finset Query) (hv : ∀ i ∈ I, i.valid k) :
    (∃ x y, 0 < x ∧ 0 < y ∧ (∀ i ∈ I, (i.read m n k).ok x y) ∧
      0 < price m n k A B S x y ∧ price m n k A B S x y < Overlap.mass m n k S) ↔
    jointStep m n k C D A B S I < Overlap.mass m n k S := by
  have hq := fun i hi ↦ (Query.sound hm (hv i hi) hp).1
  have h := joint (P := Query.read m n k) hs hp hc hq
    (fun i hi ↦ (Query.sound hm (hv i hi) hp).2) ha ha' hb'
  have hw : 0 < Overlap.mass m n k S := prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz)
  have hpos : 0 < jointStep m n k C D A B S I :=
    Nat.gcd_pos_of_pos_left _ (modulus_pos hw hq)
  constructor
  · rintro ⟨x,y,hx,hy,hf,hr,ht⟩
    exact (Nat.le_of_dvd hr ((h _).mp ⟨x,y,hx,hy,hf,rfl⟩)).trans_lt ht
  intro ht
  obtain ⟨x,y,hx,hy,hf,he⟩ := (h _).mpr dvd_rfl
  exact ⟨x,y,hx,hy,hf,he.symm ▸ hpos,he.trans_lt ht⟩

def universal (m n k x y : ℕ) := ∀ i : Query, i.valid k → (i.read m n k).ok x y

/-- 无限多个共同尺度已经完全决定斜率。 -/
theorem universal_iff (hm : n + k < m) :
    universal m n k x y ↔ prodI m k * x = prodI n k * y := by
  constructor
  · intro h
    let Z := prodI m k * x + prodI n k * y + 1
    have ht := scale_iff.mp (show (scale m n k Z).ok x y from
      h (.commonScale Z) (show 0 < Z by unfold Z; omega))
    exact ht.eq_of_lt_of_lt (by unfold Z; omega) (by unfold Z; omega)
  exact fun hp i hi ↦ (Query.sound hm hi hp).2

theorem ray (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (he : prodI m k * x = prodI n k * y) : ∃ t, x = t*C ∧ y = t*D := by
  have hu : 0 < prodI m k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have hv : 0 < prodI n k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  have h : x * D = y * C := by
    apply Nat.eq_of_mul_eq_mul_left hu
    rw [← mul_assoc,he,mul_right_comm,← hp,mul_right_comm,mul_assoc]
  obtain ⟨t,ht⟩ := hc.dvd_of_dvd_mul_right
    (show C ∣ x * D by rw [h]; exact dvd_mul_left _ _)
  rw [mul_comm C] at ht
  refine ⟨t,ht,Nat.eq_of_mul_eq_mul_left hv ?_⟩
  rw [← he,ht,mul_left_comm,hp,mul_left_comm]

/-- 全部尺度同时通过的正系数对，只有约分比的正整数倍。 -/
theorem infinite_iff (hs : S ⊆ grid k) (hm : n + k < m)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D) :
    (∃ x y, universal m n k x y ∧ 0 < price m n k A B S x y ∧
      price m n k A B S x y < Overlap.mass m n k S) ↔
    0 < (det C D A B).natAbs ∧ (det C D A B).natAbs < Overlap.mass m n k S := by
  have eq {a b : ℕ} (h : prodI m k * a = prodI n k * b) :
      price m n k A B S a b = (det a b A B).natAbs := by
    rw [price,(one_iff hs).mpr (whole hs h),one_mul]
  constructor
  · rintro ⟨x,y,hu,hx,hy⟩
    have he := (universal_iff hm).mp hu
    rw [eq he] at hx hy
    obtain ⟨t,rfl,rfl⟩ := ray hp hc he
    have hh : det (t*C) (t*D) A B = t * det C D A B := by unfold det; push_cast; ring
    rw [hh,Int.natAbs_mul,Int.natAbs_natCast] at hx hy
    exact ⟨Nat.pos_of_mul_pos_left hx,(Nat.le_of_dvd hx (dvd_mul_left _ _)).trans_lt hy⟩
  intro h
  exact ⟨C,D,(universal_iff hm).mpr hp,by rwa [eq hp]⟩

/-- 若每一个单独的尺度都有严格证书，就有一个证书同时通过所有尺度及正反窗口。
不需要对所有候选系数施加统一的高度限制。 -/
theorem one_scale (hs : S ⊆ grid k) (hm : n + k < m) :
    (∀ Z : ℕ, 0 < Z → ∃ x y, (scale m n k Z).ok x y ∧ 0 < price m n k A B S x y ∧
      price m n k A B S x y < Overlap.mass m n k S) ↔
    (∃ x y, universal m n k x y ∧ 0 < price m n k A B S x y ∧
      price m n k A B S x y < Overlap.mass m n k S) := by
  refine ⟨?_,fun ⟨x,y,hu,h⟩ Z hz ↦ ⟨x,y,hu (.commonScale Z) hz,h⟩⟩
  intro h
  obtain ⟨C,D,hp,hc⟩ := reduced m n k
  let R := (det C D A B).natAbs
  let W := Overlap.mass m n k S
  let T := if R = 0 then W else R
  have hw : 0 < W := prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz)
  have ht : 0 < T := by unfold T; split <;> omega
  have hd : T ∣ R := by unfold T; split <;> simp_all only [dvd_zero,dvd_refl]
  let G := (prodI m k).gcd (prodI n k)
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ (by
    rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  have hz := Nat.mul_pos hg ht
  obtain ⟨x,y,he,hx,hy⟩ := h (G*T) hz
  have hv : (scale m n k (G*T)).ok C D := scale_iff.mpr (by rw [hp])
  have hh := (Probe.reduce hz hc hv).mp he
  rw [show G = (prodI m k).gcd (prodI n k) from rfl,scaled] at hh
  have hh' := divides (A := A) (B := B) hc (Int.natCast_dvd.mpr hh)
  rw [Int.natCast_dvd,step,Nat.gcd_eq_left hd] at hh'
  have hu : T < W := (Nat.le_of_dvd hx (dvd_mul_of_dvd_right hh' _)).trans_lt hy
  apply (infinite_iff hs hm hp hc).mpr
  change 0 < R ∧ R < W
  unfold T at hu
  split at hu <;> omega

/-- 输入起点、长度、保留区域和任意有限查询集，返回最优辅助系数。 -/
def solve (m n k : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset Query) : ℕ × ℕ :=
  let G := (prodI m k).gcd (prodI n k)
  build (modulus (Overlap.mass m n k S) I (Query.read m n k))
    (prodI n k / G) (prodI m k / G) (coef n m k) (coef m n k) 1

/-- 最优价格严格为正，且整除任何通过附加条件的辅助系数的价格。
最优对本身在保留区域上不需要修正乘数。 -/
theorem solve_spec (hs : S ⊆ grid k) (hm : n + k < m)
    (I : Finset Query) (hv : ∀ i ∈ I, i.valid k) :
    let z := solve m n k S I
    let value := price m n k (coef n m k) (coef m n k) S
    0 < z.1 ∧ 0 < z.2 ∧ accepts m n k S I (Query.read m n k) z.1 z.2 ∧
      0 < value z.1 z.2 ∧ ∀ x y, 0 < x → 0 < y →
        (∀ i ∈ I, (i.read m n k).ok x y) → value z.1 z.2 ∣ value x y := by
  let G := (prodI m k).gcd (prodI n k)
  let C := prodI n k / G
  let D := prodI m k / G
  let M := modulus (Overlap.mass m n k S) I (Query.read m n k)
  let z := solve m n k S I
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ (by
    rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  have hu : G*C = prodI n k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hd : G*D = prodI m k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hp : prodI m k * C = prodI n k * D := by rw [← hu,← hd]; ring
  have hc : C.Coprime D := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hq := fun i hi ↦ (Query.sound hm (hv i hi) hp).1
  have ht := fun i hi ↦ (Query.sound hm (hv i hi) hp).2
  have hw : 0 < Overlap.mass m n k S := prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz)
  have hM : 0 < M := modulus_pos hw hq
  have ha := Period.coprime n m k
  obtain ⟨hx,hy,hf,he⟩ := build_spec ha (coef_pos _ _ _) (coef_pos _ _ _) hM C D 1
  have hh : accepts m n k S I (Query.read m n k) z.1 z.2 := (compress hs hp hc hq ht).mpr hf
  have eq : price m n k (coef n m k) (coef m n k) S z.1 z.2 =
      step M C D (coef n m k) (coef m n k) := by
    rw [price,(one_iff hs).mpr hh.1,one_mul]
    exact (congrArg Int.natAbs (he.trans (mul_one _))).trans (Int.natAbs_natCast _)
  refine ⟨hx,hy,hh,eq.symm ▸ Nat.gcd_pos_of_pos_left _ hM,?_⟩
  intro x y ha' hb' ho
  change price _ _ _ _ _ _ z.1 z.2 ∣ _
  rw [eq]
  exact (joint hs hp hc hq ht ha (coef_pos _ _ _) (coef_pos _ _ _) _).mp ⟨x,y,ha',hb',ho,rfl⟩

end Erdos677.Auxiliary
