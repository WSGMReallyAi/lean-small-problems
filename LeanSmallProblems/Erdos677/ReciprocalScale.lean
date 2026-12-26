module

public import LeanSmallProblems.Erdos677.GapDet

/-!
# 相邻余系数的全部尺度

有限族的每项与对应余系数相乘都等于 H 时，原族的最小公倍数乘以
余系数族的最大公因数恰为 H。两段采用同一个 H 时，两侧尺度分别等于
对侧缺额乘以同一个正整数。两侧合并互素只说明这个整数为一。
-/

@[expose] public section
namespace Erdos677.ReciprocalScale
open Finset Period Auxiliary Alignment.Sieve

variable {ι : Type*} {S : Finset ι} {f w : ι → ℕ} {H m n k : ℕ} {a b : ℕ → ℕ}

theorem family (hs : S.Nonempty) (hh : 0 < H) (h : ∀ i ∈ S, f i * w i = H) :
    H = S.lcm f * S.gcd w := by
  have hf : ∀ i ∈ S, f i ∣ H := fun i hi ↦ ⟨w i,(h i hi).symm⟩
  have hM := Finset.lcm_dvd hf
  obtain ⟨i,hi⟩ := hs
  have hg : S.gcd w ∣ H := (Finset.gcd_dvd hi).trans ⟨f i,by rw [mul_comm,h i hi]⟩
  have he := Nat.mul_div_cancel' hM
  have he' := Nat.mul_div_cancel' hg
  apply Nat.dvd_antisymm
  · have hu : H / S.lcm f ∣ S.gcd w := by
      apply Finset.dvd_gcd
      intro j hj
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos (hf j hj) hh)
      rw [h j hj]
      exact (Nat.mul_dvd_mul_right (Finset.dvd_lcm hj) _).trans he.dvd
    exact he.symm.dvd.trans (Nat.mul_dvd_mul_left _ hu)
  · have hv : S.lcm f ∣ H / S.gcd w := by
      apply Finset.lcm_dvd
      intro j hj
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_dvd_of_pos hg hh)
      rw [he',mul_comm]
      exact (Nat.mul_dvd_mul_left _ (Finset.gcd_dvd hj)).trans (h j hj).dvd
    rw [mul_comm]
    exact (Nat.mul_dvd_mul_left _ hv).trans he'.dvd

def scale (k : ℕ) (a : ℕ → ℕ) := (Ioc 0 k).gcd a

theorem shift (m k : ℕ) : (Ioc 0 k).lcm (fun i ↦ m + i) = lcmInterval m k := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    have := mem_Ioc.mp hi
    exact dvd_lcmInterval (by omega) (by omega)
  · apply Finset.lcm_dvd
    intro i hi
    have ht := mem_Ioc.mp hi
    have hd := Finset.dvd_lcm (f := fun j ↦ m+j) (show i-m ∈ Ioc 0 k by rw [mem_Ioc]; omega)
    rw [Nat.add_sub_of_le ht.1.le] at hd
    exact hd

theorem interval (hk : 0 < k) (hh : 0 < H)
    (h : ∀ i ∈ Ioc 0 k, (m + i) * a i = H) :
    H = lcmInterval m k * scale k a := by
  rw [← shift]
  exact family ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩ hh h

theorem scale_pos (hk : 0 < k) (hh : 0 < H)
    (h : ∀ i ∈ Ioc 0 k, (m + i) * a i = H) : 0 < scale k a := by
  rw [interval hk hh h] at hh
  exact Nat.pos_of_mul_pos_left hh

/-- 仅相邻等式已经固定整段乘积，容许 k=1。 -/
theorem adjacent (h : ∀ i ∈ Ioc 0 (k - 1), (m + i) * a i = (m + (i + 1)) * a (i + 1)) :
    ∀ i ∈ Ioc 0 k, (m + i) * a i = (m + 1) * a 1 := by
  intro i hi
  rw [mem_Ioc] at hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.1.ne'
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (h (j+1) (mem_Ioc.mpr (by omega))).symm.trans (ih (by omega))

theorem normal_form (hk : 0 < k) (hh : 0 < H)
    (h : ∀ i ∈ Ioc 0 k, (m + i) * a i = H) (i : ℕ) (hi : i ∈ Ioc 0 k) :
    a i = scale k a * (lcmInterval m k / (m + i)) := by
  have ht := mem_Ioc.mp hi
  have hd : m + i ∣ lcmInterval m k := dvd_lcmInterval (by omega) (by omega)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m + i by omega)
  rw [h i hi,interval hk hh h,mul_left_comm (m + i),Nat.mul_div_cancel' hd,mul_comm]

theorem gap_lcm (m n k : ℕ) :
    lcmInterval m k * gap n m k = (lcmInterval m k).lcm (lcmInterval n k) := by
  have hc : 0 < common n m k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  apply Nat.eq_of_mul_eq_mul_left hc
  rw [mul_left_comm, gap_recover, common,Nat.gcd_comm,Nat.gcd_mul_lcm]

/-- 两侧任意共同乘积均有此精确分解。 -/
theorem joint (hk : 0 < k) (hh : 0 < H)
    (ha : ∀ i ∈ Ioc 0 k, (m + i) * a i = H)
    (hb : ∀ j ∈ Ioc 0 k, (n + j) * b j = H) :
    let g := (scale k a).gcd (scale k b)
    H = g * (lcmInterval m k).lcm (lcmInterval n k) ∧
      scale k a = g * gap n m k ∧ scale k b = g * gap m n k := by
  have h₁ := interval hk hh ha
  have h₂ := interval hk hh hb
  have hd := Nat.lcm_dvd (show lcmInterval m k ∣ H from ⟨_,h₁⟩)
    (show lcmInterval n k ∣ H from ⟨_,h₂⟩)
  obtain ⟨t,ht⟩ := hd
  have hx : scale k a = t * gap n m k := by
    apply Nat.eq_of_mul_eq_mul_left (lcmInterval_pos m k)
    rw [← h₁,mul_left_comm,gap_lcm,mul_comm t,ht]
  have hy : scale k b = t * gap m n k := by
    apply Nat.eq_of_mul_eq_mul_left (lcmInterval_pos n k)
    rw [← h₂,mul_left_comm,gap_lcm,Nat.lcm_comm,mul_comm t,ht]
  dsimp only
  rw [hx,hy,Nat.gcd_mul_left,(gap_coprime n m k).gcd_eq_one,mul_one]
  exact ⟨ht.trans (mul_comm _ _),rfl,rfl⟩

theorem joint_coprime (hk : 0 < k) (hh : 0 < H)
    (ha : ∀ i ∈ Ioc 0 k, (m + i) * a i = H)
    (hb : ∀ j ∈ Ioc 0 k, (n + j) * b j = H)
    (hc : (scale k a).Coprime (scale k b)) :
    H = (lcmInterval m k).lcm (lcmInterval n k) ∧
      scale k a = gap n m k ∧ scale k b = gap m n k := by
  simpa only [hc.gcd_eq_one,one_mul] using joint hk hh ha hb

theorem equal_iff (hk : 0 < k) (hh : 0 < H)
    (ha : ∀ i ∈ Ioc 0 k, (m + i) * a i = H)
    (hb : ∀ j ∈ Ioc 0 k, (n + j) * b j = H) :
    scale k a = scale k b ↔ lcmInterval m k = lcmInterval n k := by
  have h := (interval hk hh ha).symm.trans (interval hk hh hb)
  constructor
  · intro hs
    rw [← hs] at h
    exact Nat.eq_of_mul_eq_mul_right (scale_pos hk hh ha) h
  · intro he
    rw [← he] at h
    exact Nat.eq_of_mul_eq_mul_left (lcmInterval_pos m k) h

/-- 对任意起点，用两段最小公倍数的最小公倍数作共同乘积。
两侧尺度必互素。 -/
theorem construct (m n : ℕ) (hk : 0 < k) :
    let L := (lcmInterval m k).lcm (lcmInterval n k)
    let a := fun i ↦ L / (m + i)
    let b := fun j ↦ L / (n + j)
    (∀ i ∈ Ioc 0 k, (m + i) * a i = L) ∧
      (∀ j ∈ Ioc 0 k, (n + j) * b j = L) ∧ (scale k a).Coprime (scale k b) := by
  dsimp only
  let L := (lcmInterval m k).lcm (lcmInterval n k)
  have hl : 0 < L := Nat.lcm_pos (lcmInterval_pos _ _) (lcmInterval_pos _ _)
  have ha : ∀ i ∈ Ioc 0 k, (m + i) * (L / (m + i)) = L := by
    intro i hi
    have := mem_Ioc.mp hi
    exact Nat.mul_div_cancel' ((dvd_lcmInterval (by omega : m < m + i)
      (by omega : m + i ≤ m+k)).trans
      (Nat.dvd_lcm_left _ _))
  have hb : ∀ j ∈ Ioc 0 k, (n + j) * (L / (n + j)) = L := by
    intro j hj
    have := mem_Ioc.mp hj
    exact Nat.mul_div_cancel' ((dvd_lcmInterval (by omega : n < n + j)
      (by omega : n + j ≤ n+k)).trans
      (Nat.dvd_lcm_right _ _))
  refine ⟨ha,hb,?_⟩
  have ht := (joint (a := fun i ↦ L / (m + i)) (b := fun j ↦ L / (n + j)) hk hl ha hb).1
  apply Nat.eq_of_mul_eq_mul_right hl
  exact ht.symm.trans (one_mul L).symm

/-- 真实删一项系数族的尺度等于损耗乘以周期系数。 -/
theorem product_scale {A : ℕ} (hk : 0 < k) (hA : 0 < A)
    (h : ∀ i ∈ Ioc 0 k, (m + i) * a i = prodI m k * A) :
    scale k a = loss m k * A := by
  have hp : 0 < prodI m k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  apply Nat.eq_of_mul_eq_mul_left (lcmInterval_pos m k)
  rw [← interval hk (Nat.mul_pos hp hA) h,← mul_assoc,mul_comm (lcmInterval m k),recover]

/-- 两段按周期损耗约分后，各自的真实余系数尺度相同，无须碰撞。 -/
theorem period_scale (hk : 0 < k)
    (ha : ∀ i ∈ Ioc 0 k, (m + i) * a i = prodI m k * coef n m k)
    (hb : ∀ j ∈ Ioc 0 k, (n + j) * b j = prodI n k * coef m n k) :
    scale k a = scale k b := by
  rw [product_scale hk (coef_pos _ _ _) ha,product_scale hk (coef_pos _ _ _) hb,
    coef,coef,Nat.gcd_comm (loss n k)]
  have hm := Nat.mul_div_cancel' (Nat.gcd_dvd_left (loss m k) (loss n k))
  have hn := Nat.mul_div_cancel' (Nat.gcd_dvd_right (loss m k) (loss n k))
  have h₀ : 0 < (loss m k).gcd (loss n k) := Nat.gcd_pos_of_pos_left _ (loss_pos _ _)
  apply Nat.eq_of_mul_eq_mul_left h₀
  rw [mul_left_comm,hn,mul_left_comm _ (loss n k),hm,mul_comm]

end Erdos677.ReciprocalScale
