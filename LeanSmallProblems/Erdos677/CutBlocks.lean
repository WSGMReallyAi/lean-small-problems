module

public import LeanSmallProblems.Erdos677.CutPacking

/-!
# 任意数量的行列分块

每块的行列数相同。指定基准块的标号为零，其余块在 0 到 L 之间任取。
跨块因子总量和低层代价足够小时，行数加权和的一个剩余类决定全部标号。
-/

@[expose] public section
namespace Erdos677.CutBlocks
open Finset Real CutGrid CutPacking Packets
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k m n L : ℕ} {p q : ℕ → Option ι}

def count (k : ℕ) (p : ℕ → Option ι) (j : Option ι) :=
  #{i ∈ Ioc 0 k | p i = j}

noncomputable def crossing (m n k : ℕ) (p q : ℕ → Option ι) :=
  ∑ z ∈ grid k with p z.1 ≠ q z.2, log (packet m n k z)

def label (x : ι → Fin (L + 1)) : Option ι → ℤ
  | none => 0
  | some i => (x i).val

omit [Fintype ι] [DecidableEq ι] in
theorem range_label (x : ι → Fin (L + 1)) (j : Option ι) :
    0 ≤ label x j ∧ label x j ≤ L := by
  cases j with
  | none => simp [label]
  | some i => simp [label]; omega

theorem sum_label (k : ℕ) (p : ℕ → Option ι) (x : ι → Fin (L + 1)) :
    CutPacking.total k (label x ∘ p) = ∑ j, (count k p j : ℤ) * label x j := by
  rw [CutPacking.total, ← sum_fiberwise (Ioc 0 k) p (label x ∘ p)]
  apply sum_congr rfl
  intro j _
  rw [count, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi ↦ congrArg (label x) (mem_filter.mp hi).2

omit [Fintype ι] in
theorem capacity (m n k : ℕ) (p q : ℕ → Option ι) (x : ι → Fin (L + 1)) :
    variation m n k (label x ∘ p) (label x ∘ q) ≤ (L : ℝ) * crossing m n k p q := by
  rw [variation, crossing, sum_filter, Finset.mul_sum]
  apply sum_le_sum
  intro z _
  simp only [Function.comp_apply]
  by_cases h : p z.1 = q z.2
  · simp [h]
  rw [ite_eq_left h]
  have he : |label x (p z.1) - label x (q z.2)| ≤ (L : ℤ) := by
    have := range_label x (p z.1)
    have := range_label x (q z.2)
    rw [abs_le]
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (log_natCast_nonneg _)

omit [Fintype ι] in
/-- 相同剩余类推出所有分块的标号相同。 -/
theorem inject [Finite ι] (hk : 0 < k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n)
    (hp : ∀ j, ∃ i ∈ Ioc 0 k, p i = j)
    (hbal : ∀ j, count k p j = count k q j)
    (hl : limit m n k L (L * crossing m n k p q)) (hr : rigid m n k L) :
    Function.Injective (fun x : ι → Fin (L + 1) ↦
      (CutPacking.total k (label x ∘ p) : ZMod k)) := by
  let := Fintype.ofFinite ι
  have hb (x : ι → Fin (L + 1)) :
      CutPacking.total k (label x ∘ p) = CutPacking.total k (label x ∘ q) := by
    simp only [sum_label, hbal]
  have hbox (x : ι → Fin (L + 1)) (f : ℕ → Option ι) :
      box k L (label x ∘ f) := fun _ _ ↦ range_label _ _
  intro x y he
  obtain ⟨c,hc,hu,hv,hq⟩ := equal_sum hk hm hn (hbox x p) (hbox x q) (hbox y p) (hbox y q)
    (hb x) (hb y) (capacity _ _ _ _ _ x) (capacity _ _ _ _ _ y) hl he
  have h := hr _ _ (center_bound (hbox x p) (hbox y p) hc)
    (center_bound (hbox x q) (hbox y q) hc) hu hv hq
  have hx (j : Option ι) : label x j - label y j = c := by
    obtain ⟨i,hi,rfl⟩ := hp j
    exact sub_eq_zero.mp (h i hi).1
  have h₀ : c = 0 := by simpa [label] using (hx none).symm
  funext j
  apply Fin.ext
  simpa [label, h₀, sub_eq_zero] using hx (some j)

/-- 若有 b 个非空块（含基准块），则 (L + 1)^(b-1) ≤ k。 -/
theorem components (hk : 0 < k) (hm : 2 * k ≤ m) (hn : 2 * k ≤ n)
    (hp : ∀ j, ∃ i ∈ Ioc 0 k, p i = j)
    (hbal : ∀ j, count k p j = count k q j)
    (hl : limit m n k L (L * crossing m n k p q)) (hr : rigid m n k L) :
    (L + 1) ^ Fintype.card ι ≤ k := by
  have : NeZero k := ⟨hk.ne'⟩
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    Fintype.card_le_of_injective _ (inject hk hm hn hp hbal hl hr)

end Erdos677.CutBlocks
