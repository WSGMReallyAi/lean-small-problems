module

public import LeanSmallProblems.Erdos677.CellCancellation
public import LeanSmallProblems.Erdos677.ThinCover
public import LeanSmallProblems.Erdos677.ThinSize
public import LeanSmallProblems.Erdos677.RootObstruction

/-!
# 平移反向窗口后的零阶判据

把每个格看成一个单项反向窗口。保留模数为两项之和除以其公因数，
检验量为两侧剩余系数约分后的和。无需截断级数。
-/

@[expose] public section
namespace Erdos677.ThinTest
open Finset RatioGap Period Alignment.Sieve Auxiliary WindowCover

variable {m n k i j b : ℕ} {p : Observation k} {z : ℤ}

def localTest (x y : ℕ → ℕ) (A B k i j g : ℕ) : Prop :=
  let a := SignedDeletion.tail (Ioc 0 k) {i} x A
  let b := SignedDeletion.tail (Ioc 0 k) {j} y B
  let c := a.gcd b
  (x i + y j) / g ∣ a / c + b / c

def atCell (m n k i j : ℕ) :=
  localTest (fun t ↦ m + t) (fun t ↦ n + t) (coef n m k) (coef m n k) k i j
    ((m + i).gcd (n + j))

def atRoot (p : Observation k) (z : ℤ) (i j : ℕ) :=
  localTest (p.row z) (p.col z) (coef p.b p.a k) (coef p.a p.b k) k i j (p.cell z i j)

theorem read (h : p.admissible z) (i j : ℕ) :
    atRoot p z i j ↔ atCell (p.leftStart z) (p.rightStart z) k i j := by
  obtain ⟨hx,hy,_⟩ := p.terms h
  have hf := h.1.1.1
  obtain ⟨hA,hB⟩ := common_coef p.valid.1 hf.2.1 hf.2.2.1
  rw [atRoot,hx,hy,← hA,← hB,p.cell_at h]
  rfl

theorem remove_one (m A : ℕ) (hi : i ∈ Ioc 0 k) :
    (m + i) * SignedDeletion.tail (Ioc 0 k) {i} (fun t ↦ m + t) A = prodI m k * A := by
  simpa only [prod_singleton,Literature.consecutive] using
    SignedDeletion.split (F := Ioc 0 k) (singleton_subset_iff.mpr hi) (fun t ↦ m + t) A

theorem exact_cell (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    atCell m n k i j ↔ ThinCover.modulus m n i j ∣ Nat.dist (gap m n k) (gap n m k) := by
  have h₁ := (remove_one m (coef n m k) hi).trans (weight_left m n k)
  have h₂ := (remove_one n (coef m n k) hj).trans (weight_right m n k)
  have ht := weight_pos m n k
  have hu := gap_pos m n k
  have hv := gap_pos n m k
  have h₃ := h₁.symm ▸ Nat.mul_pos ht hu
  have h₄ := h₂.symm ▸ Nat.mul_pos ht hv
  exact CellCancellation.cell_iff (Nat.pos_of_mul_pos_right h₃) (Nat.pos_of_mul_pos_right h₄)
    (Nat.pos_of_mul_pos_left h₃) (Nat.pos_of_mul_pos_left h₄) ht hu hv (gap_coprime m n k) h₁ h₂

/-- 对任意格集，全部零阶检验可以精确合并成一个模数。 -/
theorem arbitrary (m n : ℕ) {S : Finset (ℕ × ℕ)} (hs : S ⊆ Ioc 0 k ×ˢ Ioc 0 k) :
    (∀ t ∈ S, atCell m n k t.1 t.2) ↔
    (S.lcm fun t ↦ ThinCover.modulus m n t.1 t.2) ∣ Nat.dist (gap m n k) (gap n m k) := by
  rw [Finset.lcm_dvd_iff]
  exact forall_congr' fun t ↦ forall_congr' fun ht ↦
    exact_cell _ _ (mem_product.mp (hs ht)).1 (mem_product.mp (hs ht)).2

theorem shifted (m n : ℕ) (hi : i ∈ Ioc 0 k) (hj : b + j ∈ Ioc 0 k) :
    atCell m n k i (b + j) ↔
      ThinCover.modulus m (n + b) i j ∣ Nat.dist (gap m n k) (gap n m k) := by
  rw [exact_cell _ _ hi hj,ThinCover.modulus,ThinCover.modulus,add_assoc n b j]

/-- 三列中取两条相邻反对角位置的序列，覆盖任意高度且不加幂界。 -/
theorem thin (hk : 3 ≤ k) (hm : n + k ≤ m) (hb : b + 3 ≤ k) :
    (∀ t ∈ ThinCover.thin k, atCell m n k t.1 (b + t.2)) ↔ lcmInterval m k = lcmInterval n k := by
  have ht (t : ℕ × ℕ) (h : t ∈ ThinCover.thin k) :
      atCell m n k t.1 (b + t.2) ↔
      ThinCover.modulus m (n + b) t.1 t.2 ∣ Nat.dist (gap m n k) (gap n m k) := by
    obtain ⟨hi,hj⟩ := ThinCover.mem_strip.mp (ThinCover.thin_subset hk h)
    rw [mem_Ioc] at hj
    exact shifted _ _ hi (mem_Ioc.mpr (by omega))
  rw [← HeightProbe.dist_zero_iff]
  constructor
  · intro h
    have hd := ThinCover.thin_recover hk (fun t h' ↦ (ht t h').mp (h t h'))
    by_contra hn
    exact (ThinSize.strict_shift (by omega) hm b).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  · exact fun h t hh ↦ (ht t hh).mpr (by rw [h]; exact dvd_zero _)

/-- 二次修正幂界下，任意两列相邻位置的 2(k-1) 个零阶整除足够。 -/
theorem twin (hk : 2 ≤ k) (hm : n + k ≤ m) (he : envelope m n k) (hb : b + 2 ≤ k) :
    (∀ t ∈ ThinCover.twin k, atCell m n k t.1 (b + t.2)) ↔ lcmInterval m k = lcmInterval n k := by
  have ht (t : ℕ × ℕ) (h : t ∈ ThinCover.twin k) :
      atCell m n k t.1 (b + t.2) ↔
      ThinCover.modulus m (n + b) t.1 t.2 ∣ Nat.dist (gap m n k) (gap n m k) := by
    obtain ⟨hi,hj⟩ := mem_product.mp (ThinCover.twin_subset h)
    rw [mem_Ioc] at hj
    exact shifted _ _ hi (mem_Ioc.mpr (by omega))
  rw [← HeightProbe.dist_zero_iff]
  constructor
  · intro h
    have hd := ThinCover.twin_recover hk (fun t h' ↦ (ht t h').mp (h t h'))
    by_contra hn
    exact (ThinSize.strict_pred hk hm he b).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  · exact fun h t hh ↦ (ht t hh).mpr (by rw [h]; exact dvd_zero _)

def twinPass (p : Observation k) (z : ℤ) (b : ℕ) : Prop :=
  ∀ t ∈ ThinCover.twin k, atRoot p z t.1 (b + t.2)

theorem root_iff_joint (hk : 2 ≤ k) (hz : p.admissible z) (hb : b + 2 ≤ k) :
    twinPass p z b ↔ p.joint z := by
  rw [p.joint_windows_iff hk hz, ← twin hk hz.1.1.1.1 (((p.accepts_iff hk).mp hz.1).2) hb]
  exact forall_congr' fun t ↦ forall_congr' fun _ ↦ read hz _ _

theorem transfer {p' : Observation k} {b' : ℕ} (hk : 2 ≤ k) (hz : p.admissible z)
    (hf : p'.covers (p.leftStart z) (p.rightStart z))
    (hb : b + 2 ≤ k) (hb' : b' + 2 ≤ k) :
    twinPass p' (p.transfer p' z) b' ↔ twinPass p z b := by
  rw [root_iff_joint hk (Observation.transfer_starts hk hz hf).1 hb',
      root_iff_joint hk hz hb,Observation.transfer_joint hk hz hf]

theorem twin_failure (hk : 2 ≤ k) (hz : p.admissible z) (hb : b + 2 ≤ k) :
    (∃ t ∈ ThinCover.twin k, ¬ atRoot p z t.1 (b + t.2)) ↔
      ∃ l : ℕ, l.Prime ∧ l ∣ p.sumCtr z ∧ p.confines z l := by
  rw [← Observation.obstruction_iff hk hz, ← root_iff_joint hk hz hb]
  simp [twinPass]

/-- 对整个高度范围，只需固定一次合法模数与一对相邻列。右侧仍待证明。 -/
theorem all_twin (hk : 2 ≤ k) {q : ℕ} (hq : 29 * k ^ 2 ≤ q)
    (hp : Nat.lcmUpto (k - 1) ∣ q) (hb : b + 2 ≤ k) :
    (∀ m n, n + k ≤ m → lcmInterval m k ≠ lcmInterval n k) ↔
      ∀ p : Observation k, p.q = q →
        ∀ z, p.admissible z → ∃ t ∈ ThinCover.twin k, ¬ atRoot p z t.1 (b + t.2) := by
  rw [Observation.all_roots hk hq hp]
  exact forall_congr' fun p ↦ forall_congr' fun _ ↦
    forall_congr' fun z ↦ forall_congr' fun hz ↦ (twin_failure hk hz hb).symm

end Erdos677.ThinTest
