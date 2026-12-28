module

public import LeanSmallProblems.Erdos677.JointDegree

/-!
# 任意分段标号的乘积关系

位置的标号可以重复出现，行列可以共享标号。列数按不同标号数计算，
矩检测阶数按相邻标号发生改变的位置数计算。
-/

@[expose] public section
namespace Erdos677.JointPartition
open Finset JointRead JointJump CutPacking CutRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k m n N W L : ℕ} {p q : ℕ → ι} {S T : Finset ℕ}

def flags (p : ℕ → ι) (j : ι) (i : ℕ) : ℤ := if j = p i then 1 else 0

def changes (k : ℕ) (p : ℕ → ι) (S : Finset ℕ) : Prop :=
  ∀ i, 1 < i → i ≤ k → i ∉ S → p i = p (i - 1)

theorem read_flags (p : ℕ → ι) (z : ι → ℤ) : combine (flags p) z = z ∘ p := by
  funext i
  simp [combine, flags, mul_ite]

theorem mass_flags (p : ℕ → ι) (k : ℕ) :
    ∑ j, JointInitial.mass k (flags p j) = k := by
  simp only [JointInitial.mass]
  rw [sum_comm]
  have ht (i : ℕ) : ∑ j, (flags p j i).natAbs = 1 := by simp [flags, apply_ite Int.natAbs]
  simp [ht]

theorem cost_flags (k : ℕ) (p q : ℕ → ι) : cost k (flags p) (flags q) = 2 * k := by
  rw [cost, sum_add_distrib, mass_flags, mass_flags, two_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem flat_labels (hp : changes k p S) (z : ι → ℤ) : flat k (z ∘ p) S :=
  fun i a b c ↦ congrArg z (hp i a b c)

theorem see (hp : changes k p S) (hq : changes k q T)
    (hs : S.card ≤ N) (ht : T.card ≤ N)
    (hc : ∀ j, (∃ i ∈ Ioc 0 k, p i = j) ∨ (∃ i ∈ Ioc 0 k, q i = j)) :
    JointRank.visible k N (flags p) (flags q) := by
  intro z hz
  simp only [read_flags] at hz
  have h₁ := restore (fun r hr ↦ (hz r hr).1) hs (flat_labels hp z)
  have h₂ := restore (fun r hr ↦ (hz r hr).2) ht (flat_labels hq z)
  funext j
  rcases hc j with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · exact h₁ i hi
  · exact h₂ i hi

omit [DecidableEq ι] in
/-- 任意分段长度，任意大的整数指数。 -/
theorem unique (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (hl : JointInitial.small m n k W)
    (he : CutApply.height m n k N W) (hw : L * (2 * k) ≤ W)
    (hr : JointRank.enough (Fintype.card ι) L (2 * k * (Nat.log 2 (m + k) + 1)))
    (hp : changes k p S) (hq : changes k q T) (hs : S.card ≤ N) (ht : T.card ≤ N)
    (hc : ∀ j, (∃ i ∈ Ioc 0 k, p i = j) ∨ (∃ i ∈ Ioc 0 k, q i = j))
    {z : ι → ℤ} (hb : total k (z ∘ p) = total k (z ∘ q))
    (hratio : ratio m n k (z ∘ p) (z ∘ q) = 1) : z = 0 := by
  classical
  have h : JointDegree.Data m n k N W L (flags p) (flags q) :=
    ⟨hk,hm,hn,hd,hl,he,by rwa [cost_flags]⟩
  apply JointDegree.unique h (see hp hq hs ht hc) (by rwa [cost_flags])
  · simpa only [read_flags] using hb
  · simpa only [read_flags] using hratio

end Erdos677.JointPartition
