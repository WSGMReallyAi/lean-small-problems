module

public import LeanSmallProblems.Erdos677.RootMatrix
public import LeanSmallProblems.Erdos677.DeletionCover
public import LeanSmallProblems.Erdos677.OverlapRigidity

/-!
# 从带符号根直接读取任意正反窗口

正向、反向窗口的公共层分别是根矩阵主对角线、反对角线在保留集上的
最小公倍数。任意删项、任意精度、中心与配对条件可以用同一个根检验。
-/

@[expose] public section
namespace Erdos677.RatioGap.Observation
open Finset Period

variable {k m n : ℕ} (p : Observation k) {z : ℤ} {S : Finset ℕ}

def row (z : ℤ) (i : ℕ) := (p.X z + 2 * i - k - 1).toNat / 2
def col (z : ℤ) (i : ℕ) := (p.Y z + 2 * i - k - 1).toNat / 2
def sep (z : ℤ) := (p.X z - p.Y z).toNat / 2
def sumCtr (z : ℤ) := (p.X z + p.Y z).toNat / 2

theorem at_root (h : p.admissible z) :
    p.X z = center (p.leftStart z) k ∧ p.Y z = center (p.rightStart z) k := by
  have hh := p.decode h.1
  rwa [h.2] at hh

theorem terms (h : p.admissible z) :
    p.row z = (fun i ↦ p.leftStart z + i) ∧ p.col z = (fun i ↦ p.rightStart z + i) ∧
    p.sep z = p.leftStart z - p.rightStart z ∧
    p.sumCtr z = p.leftStart z + p.rightStart z + k + 1 := by
  obtain ⟨hx,hy⟩ := p.at_root h
  simp only [sep,sumCtr,hx,hy,center]
  exact ⟨by funext; rw [row,hx,center]; omega,by funext; rw [col,hy,center]; omega,
    by omega,by omega⟩

def forward (z : ℤ) (S : Finset ℕ) :=
  p.sep z / (S.lcm fun i ↦ p.cell z i i)

def reverse (z : ℤ) (S : Finset ℕ) :=
  p.sumCtr z / (S.lcm fun i ↦ p.cell z (k+1-i) i)

theorem quotients (h : p.admissible z) (hs : S ⊆ Ioc 0 k) :
    p.forward z S = p.sep z / (p.sep z).gcd (S.lcm (p.col z)) ∧
    p.reverse z S = p.sumCtr z / (p.sumCtr z).gcd (S.lcm (p.col z)) := by
  obtain ⟨_,hy,hd,hx⟩ := p.terms h
  have hn := h.1.1.1.1
  have hv : ∀ i ∈ S, 0 < p.col z i := by
    intro i hi
    rw [hy]
    have := mem_Ioc.mp (hs hi)
    exact Nat.add_pos_right _ this.1
  rw [forward,reverse,← WindowValuation.carrier_eq _ hv,← WindowValuation.carrier_eq _ hv]
  constructor
  · congr 1
    apply Finset.lcm_congr rfl
    intro i _
    rw [p.cell_at h,hy,hd]
    have ht : p.leftStart z + i = (p.leftStart z - p.rightStart z) + (p.rightStart z + i) :=
      by omega
    rw [ht,Nat.gcd_add_self_left]
  · congr 1
    apply Finset.lcm_congr rfl
    intro i hi
    rw [p.cell_at h,hy,hx]
    have := mem_Ioc.mp (hs hi)
    have ht : p.leftStart z + p.rightStart z + k + 1 =
        (p.leftStart z + (k+1-i)) + (p.rightStart z + i) := by omega
    rw [ht,Nat.gcd_add_self_left]

def plusTest (z : ℤ) (S : Finset ℕ) (j : ℕ) :=
  SignedDeletion.test (Ioc 0 k) S (p.row z) (p.col z)
    (coef p.b p.a k) (coef p.a p.b k) (p.sep z) 1 j

def minusTest (z : ℤ) (S : Finset ℕ) (j : ℕ) :=
  SignedDeletion.test (Ioc 0 k) S (fun i ↦ p.row z (k+1-i)) (p.col z)
    (coef p.b p.a k) (coef p.a p.b k) (p.sumCtr z) (-1) j

theorem tests (h : p.admissible z) (T : Finset ℕ) (j : ℕ) :
    (p.plusTest z T j ∧ p.minusTest z T j) ↔
    SignedDeletion.both (p.leftStart z) (p.rightStart z) k
      (coef (p.rightStart z) (p.leftStart z) k) (coef (p.leftStart z) (p.rightStart z) k) T j := by
  obtain ⟨hx,hy,hd,hx'⟩ := p.terms h
  have hf := h.1.1.1
  obtain ⟨ha,hb⟩ := common_coef p.valid.1 hf.2.1 hf.2.2.1
  rw [plusTest,minusTest,hx,hy,hd,hx',ha,hb]
  rfl

theorem reverse_iff (h : p.admissible z) (T : Finset ℕ) (j : ℕ) :
    p.minusTest z T j ↔ DeletionCover.probe (p.leftStart z) (p.rightStart z) k T j := by
  obtain ⟨hx,hy,_,hx'⟩ := p.terms h
  have hf := h.1.1.1
  obtain ⟨ha,hb⟩ := common_coef p.valid.1 hf.2.1 hf.2.2.1
  rw [minusTest,hx,hy,hx',← ha,← hb]

theorem whole (h : p.admissible z) :
    p.forward z (Ioc 0 k) = Diagonal.residual (p.sep z) (p.rightStart z) k ∧
    p.reverse z (Ioc 0 k) = Diagonal.residual (p.sumCtr z) (p.rightStart z) k := by
  have hl : (Ioc 0 k).lcm (p.col z) = lcmInterval (p.rightStart z) k := by
    rw [(p.terms h).2.1]
    exact shifted_lcm (p.rightStart z) k id
  have ht := p.quotients h (Subset.refl _)
  rw [hl] at ht
  exact ht

def oddCut (z : ℤ) : Prop :=
  ∀ h : ℕ, k = 2*h+1 → 0 < h →
    p.cell z (h+1) (h+1) ^ 3 * (p.forward z (Ioc 0 k) * p.reverse z (Ioc 0 k)) <
      (Nat.lcmUpto h)^2 * ((coef p.a p.b k - coef p.b p.a k) * p.col z (h+1))

theorem odd_of_eq (h : p.admissible z)
    (he : lcmInterval (p.leftStart z) k = lcmInterval (p.rightStart z) k) : p.oddCut z := by
  intro t ht ht'
  subst k
  have hf := h.1.1.1
  have hn := hf.1
  obtain ⟨ha,hb⟩ := common_coef p.valid.1 hf.2.1 hf.2.2.1
  obtain ⟨_,hy,hd,hx⟩ := p.terms h
  obtain ⟨h₁,h₂⟩ := p.whole h
  rw [p.cell_at h,h₁,h₂,hy,hd,hx,← ha,← hb,← add_assoc,← add_assoc]
  exact PairedWindow.cubic (Nat.add_sub_of_le (by omega)).symm rfl (by omega) ht'
    (coef_pos _ _ _) ((exact_ratio _ _ _).mp he)

def joint (z : ℤ) : Prop :=
  p.periodAt z p.a p.b p.q ∧ p.oddCut z ∧
  (∀ S ⊆ Ioc 0 k, ∀ j, p.plusTest z S j ∧ p.minusTest z S j) ∧
  (∀ S ⊆ Ioc 0 (k / 2), S.Nonempty → ∀ j, WindowTerminal.checks (p.leftStart z)
    (p.rightStart z) k S j)

theorem joint_windows_iff (hk : 2 ≤ k) (h : p.admissible z) :
    p.joint z ↔ lcmInterval (p.leftStart z) k = lcmInterval (p.rightStart z) k := by
  have hf := h.1.1.1
  have hn := hf.1
  constructor
  · rintro ⟨_,_,hw,_⟩
    have aux (i : ℕ) (hi : i ∈ Ioc 0 k) :=
      (p.reverse_iff h {i} k).mp (hw {i} (singleton_subset_iff.mpr hi) k).2
    exact (DeletionCover.adjacent_iff (by decide : 0 < 1) (by omega) (by omega)).mp
      ⟨aux 1 (mem_Ioc.mpr (by omega)),aux 2 (mem_Ioc.mpr (by omega))⟩
  · intro he
    have hh := p.period_iff h.1 p.a p.b p.q
    rw [h.2] at hh
    refine ⟨hh.mpr ⟨hf.2.1,hf.2.2.1⟩,p.odd_of_eq h he,?_,?_⟩
    · intro T ht j
      exact (p.tests h T j).mpr
        (SignedDeletion.interval ht ((exact_ratio _ _ _).mp he) (by omega) j)
    · exact fun _ ht hne ↦ WindowTerminal.checks_of_eq (by omega) he ht hne

end Erdos677.RatioGap.Observation
