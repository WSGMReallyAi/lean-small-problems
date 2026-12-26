module

public import LeanSmallProblems.Erdos677.DirectionDiscount
public import LeanSmallProblems.Erdos677.GapDet
public import LeanSmallProblems.Erdos677.ProbeMod

/-!
# 任意高度的联合判据

共同尺度、正反窗口、任意保留格集和任意有限素数精度表都检验同一非负整数。
先精确消去周期系数造成的倍数，再取最小公倍数。只需让总模数超过这个整数的
上界，检验就能推出等式。大小条件可以通过全部方向的二项式和精确扣除量读取。
-/

@[expose] public section
namespace Erdos677.JointHeight
open Finset Packets Period Alignment.Sieve Auxiliary HeightProbe
open scoped Nat

variable {m n k H Q : ℕ} {S T : Finset (ℕ × ℕ)} {I : Finset Query}

def effective (m n k : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset Query) :=
  let M := modulus (Overlap.mass m n k S) I (Query.read m n k)
  M / M.gcd (gapScale m n k)

def precision (m n k : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset Query)
    (T : Finset (ℕ × ℕ)) :=
  (effective m n k S I).lcm (T.lcm fun z ↦ z.1 ^ z.2)

def passes (m n k : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset Query)
    (T : Finset (ℕ × ℕ)) : Prop :=
  accepts m n k S I (Query.read m n k) (coef n m k) (coef m n k) ∧
    ∀ z ∈ T, probe m n k z.1 z.2

theorem linear_iff (hm : n + k < m) (hs : S ⊆ grid k) (hi : ∀ i ∈ I, i.valid k) :
    accepts m n k S I (Query.read m n k) (coef n m k) (coef m n k) ↔
      effective m n k S I ∣ Nat.dist (gap m n k) (gap n m k) := by
  obtain ⟨C,D,hp,hc⟩ := reduced m n k
  have hh := fun i h ↦ Query.sound hm (hi i h) hp
  unfold effective
  rw [compress (P := Query.read m n k) hs hp hc (fun i h ↦ (hh i h).1)
    (fun i h ↦ (hh i h).2),← dvd_delta_iff hp hc,delta,
    show det (coef n m k) (coef m n k) C D =
      -det C D (coef n m k) (coef m n k) by unfold det; ring,
    ← Int.natCast_dvd, dvd_neg]

theorem passes_iff (hm : n + k < m) (hs : S ⊆ grid k) (hi : ∀ i ∈ I, i.valid k)
    (ht : ∀ z ∈ T, z.1.Prime ∧ 0 < z.2) :
    passes m n k S I T ↔ precision m n k S I T ∣ Nat.dist (gap m n k) (gap n m k) := by
  rw [passes,precision,Nat.lcm_dvd_iff,finite_iff_dvd ht,linear_iff hm hs hi]

/-- H 可按实际高度放宽。任何给定的模数下界 Q 都可复用。 -/
theorem test (hk : 0 < k) (hm : n + k < m) (hs : S ⊆ grid k)
    (hi : ∀ i ∈ I, i.valid k) (ht : ∀ z ∈ T, z.1.Prime ∧ 0 < z.2)
    (ha : prodI m k ≤ H * ((k - 1)! * common m n k))
    (hq : H * Nat.lcmUpto k ≤ k * Q) (hb : Q ≤ precision m n k S I T) :
    lcmInterval m k = lcmInterval n k ↔ passes m n k S I T := by
  rw [passes_iff hm hs hi ht,← dist_zero_iff]
  have hl := (dist_lt hk hm.le ha hq).trans_le hb
  refine ⟨fun h ↦ h.symm ▸ dvd_zero _,fun h ↦ ?_⟩
  by_contra! he
  exact hl.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero he) h)

/-- 大小条件的乘法形式。这里完全不需要计算两段最小公倍数。 -/
def size (m n k H : ℕ) :=
  discount m n k k (pairs m n k k 0 1) * prodI m k ≤
    H * ((k - 1)! * (Nat.lcmUpto k * ∏ z ∈ pairs m n k k 0 1, factor m n k k z))

theorem size_iff :
    size m n k H ↔ prodI m k ≤ H * ((k - 1)! * common m n k) := by
  rw [size,← common_discount m n k,mul_left_comm (k-1)!,mul_left_comm H]
  exact ⟨fun h ↦ Nat.le_of_mul_le_mul_left h (discount_pos _ _ _ _ _), Nat.mul_le_mul_left _⟩

/-- 任意高度的等价判据。允许全部格子删空，或素数表为空。 -/
theorem joint (hk : 0 < k) (hm : n + k < m) (hs : S ⊆ grid k)
    (hi : ∀ i ∈ I, i.valid k) (ht : ∀ z ∈ T, z.1.Prime ∧ 0 < z.2)
    (hh : 0 < H) (he : H * Nat.lcmUpto k ≤ k * precision m n k S I T) :
    lcmInterval m k = lcmInterval n k ↔ size m n k H ∧ passes m n k S I T := by
  rw [size_iff]
  constructor
  · intro h
    have hl := prod_le_of_lcmInterval_eq hk h
    rw [prod_Ioc_eq_prodI] at hl
    have ha : prodI m k ≤ H * ((k-1)! * common m n k) := by
      rw [common,h,Nat.gcd_self]
      exact hl.trans (Nat.le_mul_of_pos_left _ hh)
    exact ⟨ha,(test hk hm hs hi ht ha he le_rfl).mp h⟩
  rintro ⟨ha,hp⟩
  exact (test hk hm hs hi ht ha he le_rfl).mpr hp

/-- 无须事先计算真实缺额。用 AB 代替 gapScale 只会少计可用精度。 -/
def conservative (m n k : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset Query)
    (T : Finset (ℕ × ℕ)) :=
  let M := modulus (Overlap.mass m n k S) I (Query.read m n k)
  (M / M.gcd (coef n m k * coef m n k)).lcm (T.lcm fun z ↦ z.1 ^ z.2)

theorem conservative_dvd (m n k : ℕ) (S : Finset (ℕ × ℕ)) (I : Finset Query)
    (T : Finset (ℕ × ℕ)) : conservative m n k S I T ∣ precision m n k S I T := by
  let M := modulus (Overlap.mass m n k S) I (Query.read m n k)
  apply Nat.lcm_dvd _ (Nat.dvd_lcm_right _ _)
  apply dvd_trans _ (Nat.dvd_lcm_left _ _)
  rw [Packets.outside_iff (Nat.mul_pos (coef_pos n m k) (coef_pos m n k))]
  exact ((Packets.outside_iff (a := M) (gapScale_pos m n k)).mp (dvd_refl _)).trans
    (Nat.mul_dvd_mul_right (gapScale_dvd _ _ _) _)

/-- 只用周期系数、格子和检验本身即可给出充分的精度门槛。 -/
theorem without_gaps (hk : 0 < k) (hm : n + k < m) (hs : S ⊆ grid k)
    (hi : ∀ i ∈ I, i.valid k) (ht : ∀ z ∈ T, z.1.Prime ∧ 0 < z.2)
    (hh : 0 < H) (he : H * Nat.lcmUpto k ≤ k * conservative m n k S I T) :
    lcmInterval m k = lcmInterval n k ↔ size m n k H ∧ passes m n k S I T := by
  apply joint hk hm hs hi ht hh
  have hw : 0 < Overlap.mass m n k S := prod_pos fun _ hz ↦ packet_pos _ _ _ (hs hz)
  obtain ⟨C,D,hp,_⟩ := reduced m n k
  have hM := modulus_pos (P := Query.read m n k) (I := I) hw
    (fun i h ↦ (Query.sound hm (hi i h) hp).1)
  have hu : 0 < effective m n k S I :=
    Nat.div_pos (Nat.gcd_le_left _ hM) (Nat.gcd_pos_of_pos_left _ hM)
  have hv : 0 < T.lcm (fun z ↦ z.1 ^ z.2) := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr fun z h ↦ (pow_pos (ht z h).1.pos _).ne')
  exact he.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.lcm_pos hu hv)
    (conservative_dvd m n k S I T)))

end Erdos677.JointHeight
