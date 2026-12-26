module

public import LeanSmallProblems.Erdos677.RootRead
public import LeanSmallProblems.Erdos677.PrimitiveRoot
public import LeanSmallProblems.Erdos677.Gcd
public import LeanSmallProblems.Erdos677.WindowValuation
public import LeanSmallProblems.Erdos677.ProbeMod

/-!
# 用一个带符号根恢复整张公因数表

适用于每个接受的点，不预设碰撞。先用整数基同时读取所有偏移，
再以行列最小公倍数检验是否能恢复两个区间。切换合法观测后表中每格不变。
-/

@[expose] public section
namespace Erdos677.RatioGap.Observation
open Finset

variable {k m n : ℕ} (p : Observation k) {z : ℤ}

def centerGcd (z : ℤ) : ℕ :=
  if p.N ≤ 1 then Nat.gcd (center (p.a % p.q) k) (center (p.b % p.q) k)
  else shiftedRootGcd p.r p.s p.u p.v p.E p.C z 0 0

def cell (z : ℤ) (i j : ℕ) : ℕ :=
  if p.N ≤ 1 then Nat.gcd (p.a % p.q + i) (p.b % p.q + j)
  else shiftedRootGcd p.r p.s p.u p.v p.E p.C z
    (2 * (i : ℤ) - k - 1) (2 * (j : ℤ) - k - 1) / 2

private lemma positive_params (h : p.accepts m n) (hN : 1 < p.N) :
    (p.v : ℤ) ≠ 0 ∧ (p.r : ℤ) ≠ 0 ∧
    readRoot p.r p.s p.u p.v (center m k) (center n k) = p.value m n := by
  have ht := h.1.2.2
  rw [ite_eq_right (not_le.mpr hN)] at ht
  have hr := ht.1.2.2.2.2.1
  have hv := p.valid.2.2.1.1
  exact ⟨by omega,by omega,by rw [value,ite_eq_right (not_le.mpr hN)]⟩

theorem centerGcd_eq (h : p.accepts m n) :
    p.centerGcd (p.value m n) = Nat.gcd (center m k) (center n k) := by
  unfold centerGcd
  split
  · rename_i hN
    have ht := h.1.2.2
    rw [ite_eq_left hN] at ht
    rw [ht.1,ht.2]
  · rename_i hN
    obtain ⟨hp,hl,hq⟩ := p.equations h (by omega)
    obtain ⟨hv,hr,hz⟩ := p.positive_params h (by omega)
    rw [shifted_root_gcd hv hp.ne' (Or.inl hr) hl hq hz,add_zero,add_zero,
      Int.gcd_natCast_natCast]

theorem cell_eq (h : p.accepts m n) (i j : ℕ) :
    p.cell (p.value m n) i j = Nat.gcd (m+i) (n+j) := by
  unfold cell
  split
  · rename_i hN
    have ht := h.1.2.2
    rw [ite_eq_left hN] at ht
    rw [ht.1,ht.2]
  · rename_i hN
    obtain ⟨hp,hl,hq⟩ := p.equations h (by omega)
    obtain ⟨hv,hr,hz⟩ := p.positive_params h (by omega)
    rw [root_cell hv hp.ne' (Or.inl hr) hl hq hz]
    omega

theorem cell_at (h : p.admissible z) (i j : ℕ) :
    p.cell z i j = Nat.gcd (p.leftStart z + i) (p.rightStart z + j) := by
  have ht := p.cell_eq h.1 i j
  rwa [h.2] at ht

theorem centerGcd_at (h : p.admissible z) :
    p.centerGcd z = Nat.gcd (center (p.leftStart z) k) (center (p.rightStart z) k) := by
  have ht := p.centerGcd_eq h.1
  rwa [h.2] at ht

/-- 改换观测可改变根和分母，两个实际起点共同被覆盖时整张表保持不变。 -/
theorem transfer_cell (p' : Observation k) (hk : 2 ≤ k) (h : p.admissible z)
    (hf : p'.covers (p.leftStart z) (p.rightStart z)) :
    p'.cell (p.transfer p' z) = p.cell z ∧ p'.centerGcd (p.transfer p' z) = p.centerGcd z := by
  have h' := (p'.accepts_iff hk).mpr ⟨hf,((p.accepts_iff hk).mp h.1).2⟩
  exact ⟨funext fun i ↦ funext fun j ↦ (p'.cell_eq h' i j).trans (p.cell_at h i j).symm,
    (p'.centerGcd_eq h').trans (p.centerGcd_at h).symm⟩

def rowLcm (z : ℤ) (i : ℕ) := (Ioc 0 k).lcm (p.cell z i)
def colLcm (z : ℤ) (j : ℕ) := (Ioc 0 k).lcm fun i ↦ p.cell z i j

def matrix (z : ℤ) : Prop :=
  (∀ i ∈ Ioc 0 k, p.rowLcm z i = p.leftStart z + i) ∧
  (∀ j ∈ Ioc 0 k, p.colLcm z j = p.rightStart z + j)

lemma shifted_lcm (n k : ℕ) (f : ℕ → ℕ) :
    (Ioc 0 k).lcm (fun i ↦ f (n+i)) = (Ioc n (n+k)).lcm f := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    exact Finset.dvd_lcm (f := f) (mem_Ioc.mpr (by have := mem_Ioc.mp hi; omega))
  · apply Finset.lcm_dvd
    intro i hi
    have hi' := mem_Ioc.mp hi
    have ht : i-n ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
    have hh := Finset.dvd_lcm (f := fun j ↦ f (n+j)) ht
    rwa [Nat.add_sub_of_le hi'.1.le] at hh

theorem row_eq (h : p.admissible z) (i : ℕ) :
    p.rowLcm z i = (Ioc (p.rightStart z) (p.rightStart z + k)).lcm
      (Nat.gcd (p.leftStart z + i)) := by
  unfold rowLcm
  rw [← shifted_lcm]
  exact Finset.lcm_congr rfl (fun j _ ↦ p.cell_at h i j)

theorem col_eq (h : p.admissible z) (j : ℕ) :
    p.colLcm z j = (Ioc (p.leftStart z) (p.leftStart z + k)).lcm
      (Nat.gcd (p.rightStart z + j)) := by
  unfold colLcm
  rw [← shifted_lcm]
  exact Finset.lcm_congr rfl (fun i _ ↦ (p.cell_at h i j).trans (Nat.gcd_comm _ _))

private lemma shifted_forall (m k : ℕ) (F : ℕ → Prop) :
    (∀ x ∈ Ioc m (m+k), F x) ↔ ∀ i ∈ Ioc 0 k, F (m+i) := by
  constructor
  · exact fun h i hi ↦ h _ (mem_Ioc.mpr (by have := mem_Ioc.mp hi; omega))
  · intro h x hx
    have ht := mem_Ioc.mp hx
    have hh := h (x-m) (mem_Ioc.mpr (by omega))
    rwa [Nat.add_sub_of_le ht.1.le] at hh

theorem matrix_iff (h : p.admissible z) :
    lcmInterval (p.leftStart z) k = lcmInterval (p.rightStart z) k ↔ p.matrix z := by
  rw [Cross.eq_iff_matrix,shifted_forall,shifted_forall (p.rightStart z),matrix]
  simp_rw [p.row_eq h,p.col_eq h]

/-- 任意正偏移行集和列集，无须同长、连续或非空。 -/
theorem submatrix {I J : Finset ℕ} (h : p.admissible z)
    (hi : ∀ i ∈ I, 0 < p.leftStart z + i) (hj : ∀ j ∈ J, 0 < p.rightStart z + j) :
    (I.lcm fun i ↦ J.lcm (p.cell z i)) =
      Nat.gcd (I.lcm fun i ↦ p.leftStart z + i) (J.lcm fun j ↦ p.rightStart z + j) := by
  rw [Nat.gcd_comm,← WindowValuation.carrier_eq _ hi]
  unfold WindowValuation.carrier
  apply Finset.lcm_congr rfl
  intro i _
  rw [Nat.gcd_comm,← WindowValuation.carrier_eq _ hj]
  exact Finset.lcm_congr rfl (fun j _ ↦ p.cell_at h i j)

theorem full_gcd (h : p.admissible z) :
    (Ioc 0 k).lcm (p.rowLcm z) =
      Nat.gcd (lcmInterval (p.leftStart z) k) (lcmInterval (p.rightStart z) k) := by
  have ht := p.submatrix (I := Ioc 0 k) (J := Ioc 0 k) h
    (fun _ hi ↦ by have := mem_Ioc.mp hi; omega) (fun _ hj ↦ by have := mem_Ioc.mp hj; omega)
  unfold lcmInterval
  rw [← shifted_lcm,← shifted_lcm (p.rightStart z)]
  exact ht

/-- 同一观测下，一行或一列恢复失败即可排除整个覆盖范围。 -/
theorem matrix_reject (hk : 2 ≤ k) (h : p.admissible z) (hf : p.covers m n)
    (hbad : ¬ p.matrix z) :
    0 < Nat.dist (Alignment.Sieve.gap m n k) (Alignment.Sieve.gap n m k) := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,HeightProbe.dist_zero_iff]
  intro he
  have h' := (p.accepts_iff hk).mpr ⟨hf,envelope_of_eq (by omega) hf.1 he⟩
  obtain ⟨rfl,rfl⟩ := p.unique hk h.1 h'
  exact hbad ((p.matrix_iff h).mp he)

/-- 将整带同类的无解目标写成至多一个根的整表恢复问题。 -/
theorem collision_matrix_iff (hk : 2 ≤ k) :
    (∃ x y, p.covers x y ∧ lcmInterval x k = lcmInterval y k) ↔
    ∃ z, p.admissible z ∧ p.matrix z := by
  constructor
  · rintro ⟨x,y,hf,he⟩
    have h := (p.accepts_iff hk).mpr ⟨hf,envelope_of_eq (by omega) hf.1 he⟩
    refine ⟨_,p.encode h,(p.matrix_iff (p.encode h)).mp ?_⟩
    rwa [(p.starts h).1,(p.starts h).2]
  · rintro ⟨z,h,hmat⟩
    exact ⟨_,_,((p.accepts_iff hk).mp h.1).1,(p.matrix_iff h).mpr hmat⟩

/-- 给定可接受的根，目标等价于至少有一行或一列严格亏损。 -/
theorem missing_iff (h : p.admissible z) :
    lcmInterval (p.leftStart z) k ≠ lcmInterval (p.rightStart z) k ↔
      (∃ i ∈ Ioc 0 k, p.rowLcm z i < p.leftStart z + i) ∨
      (∃ j ∈ Ioc 0 k, p.colLcm z j < p.rightStart z + j) := by
  rw [ne_eq,p.matrix_iff h,matrix]
  constructor
  · intro hh
    by_contra! h₀
    apply hh
    constructor
    · intro i hi
      refine Nat.le_antisymm (Nat.le_of_dvd (by have := mem_Ioc.mp hi; omega) ?_) (h₀.1 i hi)
      exact Finset.lcm_dvd fun j _ ↦ by rw [p.cell_at h]; exact Nat.gcd_dvd_left _ _
    · intro j hj
      refine Nat.le_antisymm (Nat.le_of_dvd (by have := mem_Ioc.mp hj; omega) ?_) (h₀.2 j hj)
      exact Finset.lcm_dvd fun i _ ↦ by rw [p.cell_at h]; exact Nat.gcd_dvd_right _ _
  · rintro (⟨i,hi,hl⟩|⟨j,hj,hl⟩) hh
    · exact hl.ne (hh.1 i hi)
    · exact hl.ne (hh.2 j hj)

end Erdos677.RatioGap.Observation
