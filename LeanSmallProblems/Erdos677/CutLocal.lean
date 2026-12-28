module

public import LeanSmallProblems.Erdos677.CutApply

/-!
# 部分幂和与小块的联合约束

低阶幂和只要覆盖两份标号的差集，就能直接做插值。这里不需要单位根的数量假设。
-/

@[expose] public section
namespace Erdos677.CutLocal
open Finset CutApply CutSeries CutPacking CutGrid
variable {k N L m n : ℕ} {B : ℝ} {u f g f' g' : ℕ → ℤ} {T : Finset ℕ}

theorem sparse (hz : ∀ r ≤ N, moment k u r = 0)
    (ht : T.card ≤ N + 1) (hs : ∀ i ∈ Ioc 0 k, i ∉ T → u i = 0) :
    ∀ i ∈ Ioc 0 k, u i = 0 := by
  open Polynomial in
    intro i hi
    by_cases hi' : i ∈ T
    · let P : Polynomial ℤ := ∏ j ∈ T.erase i, (X + C (j : ℤ))
      have hd : P.natDegree ≤ N := by
        refine (natDegree_prod_le _ _).trans ?_
        simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hi']
        omega
      have hv := CutResidue.vanish hz hd
      have hroot (j : ℕ) (hj : j ∈ T.erase i) : P.eval (-(j : ℤ)) = 0 := by
        unfold P
        rw [eval_prod]
        exact Finset.prod_eq_zero hj (by simp)
      have hne : P.eval (-(i : ℤ)) ≠ 0 := by
        unfold P
        rw [eval_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro j hj
        simp only [eval_add, eval_X, eval_C]
        have := (mem_erase.mp hj).1
        omega
      rw [Finset.sum_eq_single_of_mem i hi (by
        intro j hj hji
        by_cases hj' : j ∈ T
        · rw [hroot j (mem_erase.mpr ⟨hji,hj'⟩), mul_zero]
        · rw [hs j hj hj', zero_mul])] at hv
      exact (mul_eq_zero.mp hv).resolve_right hne
    · exact hs i hi hi'

/-- 整数总和模 k 相同，去掉一个共同常数后，行列同时保留前 N 阶矩。 -/
theorem congruent (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N (k * (2 * L)))
    (hf : box k L f) (hg : box k L g) (hf' : box k L f') (hg' : box k L g')
    (h : CutPacking.total k f = CutPacking.total k g)
    (h' : CutPacking.total k f' = CutPacking.total k g')
    (hv : variation m n k f g ≤ B) (hv' : variation m n k f' g' ≤ B)
    (hl : limit m n k L B)
    (he : (CutPacking.total k f : ZMod k) = (CutPacking.total k f' : ZMod k)) :
    ∃ c : ℤ, |c| ≤ L ∧ ∀ r ≤ N, moment k (centered f f' c) r = 0 ∧
      moment k (centered g g' c) r = 0 := by
  obtain ⟨c,hc,hu,hu',hh⟩ := equal_sum hk (by omega) hn hf hg hf' hg' h h' hv hv' hl he
  exact ⟨c,hc,initial hk hm hn hd ht (weight_bound (center_bound hf hf' hc))
    (weight_bound (center_bound hg hg' hc)) hu hu' hh⟩

/-- 两个总和相同的标号，如在行侧至多改动 N+1 个位置，就必须在行侧完全相同。 -/
theorem agree (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N (k * (2 * L)))
    (hf : box k L f) (hg : box k L g) (hf' : box k L f') (hg' : box k L g')
    (h : CutPacking.total k f = CutPacking.total k g)
    (h' : CutPacking.total k f' = CutPacking.total k g')
    (hv : variation m n k f g ≤ B) (hv' : variation m n k f' g' ≤ B)
    (hl : limit m n k L B) (he : CutPacking.total k f = CutPacking.total k f')
    (hc : T.card ≤ N + 1) (hs : ∀ i ∈ Ioc 0 k, i ∉ T → f i = f' i) :
    ∀ i ∈ Ioc 0 k, f i = f' i := by
  obtain ⟨c,_,hu⟩ := congruent hk hm hn hd ht hf hg hf' hg' h h' hv hv' hl (by rw [he])
  have hz := (hu 0 (Nat.zero_le _)).1
  unfold CutPacking.total at he
  simp only [moment, centered, pow_zero, mul_one, sum_sub_distrib, sum_const, Nat.card_Ioc,
    Nat.sub_zero, nsmul_eq_mul, he, sub_self, zero_sub, neg_eq_zero] at hz
  have he' : c = 0 := (mul_eq_zero.mp hz).resolve_left (by positivity)
  subst c
  have ha := sparse (fun r hr ↦ (hu r hr).1) hc (fun i hi hni ↦ by simp [centered, hs i hi hni])
  intro i hi
  simpa [centered, sub_eq_zero] using ha i hi

/-- 行侧标号仅支撑在给定的 T 中，列侧无支撑限制。 -/
theorem packing {ι : Type*} [Fintype ι] (F G : ι → ℕ → ℤ)
    (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N (k * (2 * L)))
    (hF : ∀ x, box k L (F x)) (hG : ∀ x, box k L (G x))
    (h : ∀ x, CutPacking.total k (F x) = CutPacking.total k (G x))
    (hv : ∀ x, variation m n k (F x) (G x) ≤ B) (hl : limit m n k L B)
    (hc : T.card ≤ N + 1) (hT : T ⊆ Ioc 0 k)
    (hs : ∀ x, ∀ i ∈ Ioc 0 k, i ∉ T → F x i = 0)
    (hi : ∀ x y, (∀ i ∈ Ioc 0 k, F x i = F y i) → x = y) :
    Fintype.card ι ≤ T.card * L + 1 := by
  have hb (x : ι) : CutPacking.total k (F x) ≤ (T.card : ℤ) * L := by
    rw [CutPacking.total, ← sum_subset hT (hs x)]
    simpa using sum_le_card_nsmul T (F x) (L : ℤ) (fun i h ↦ (hF x i (hT h)).2)
  let a (x : ι) : Fin (T.card * L + 1) :=
    ⟨(CutPacking.total k (F x)).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr (by
      exact_mod_cast hb x))⟩
  have hin : Function.Injective a := by
    intro x y he
    apply hi x y
    apply agree hk hm hn hd ht (hF x) (hG x) (hF y) (hG y) (h x) (h y) (hv x) (hv y) hl _ hc
    · intro i hit hi'
      rw [hs x i hit hi', hs y i hit hi']
    · have he' : (CutPacking.total k (F x)).toNat = (CutPacking.total k (F y)).toNat :=
        congrArg Fin.val he
      have := (total_bound (hF x)).1
      have := (total_bound (hF y)).1
      omega
  simpa using Fintype.card_le_of_injective _ hin

open CutBlocks

/-- 任取若干小块，合并其余块为基准块。若所取块总共有 t 行，则 (L+1)^d ≤ Lt+1。 -/
theorem component_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {p q : ℕ → Option ι}
    (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N (k * (2 * L)))
    (hp : ∀ j, ∃ i ∈ Ioc 0 k, p i = some j)
    (hbal : ∀ j, count k p j = count k q j)
    (hl : limit m n k L (L * crossing m n k p q))
    (hc : #{i ∈ Ioc 0 k | p i ≠ none} ≤ N + 1) :
    (L + 1) ^ Fintype.card ι ≤ #{i ∈ Ioc 0 k | p i ≠ none} * L + 1 := by
  have hb (x : ι → Fin (L + 1)) :
      CutPacking.total k (label x ∘ p) = CutPacking.total k (label x ∘ q) := by
    simp only [sum_label, hbal]
  have hbox (x : ι → Fin (L + 1)) (f : ℕ → Option ι) :
      box k L (label x ∘ f) := fun _ _ ↦ range_label _ _
  have hs (x : ι → Fin (L + 1)) (i : ℕ) (hi : i ∈ Ioc 0 k)
      (he : i ∉ {i ∈ Ioc 0 k | p i ≠ none}) : (label x ∘ p) i = 0 := by
    have : p i = none := by simpa [hi] using he
    simp [this,label]
  have hin (x y : ι → Fin (L + 1))
      (he : ∀ i ∈ Ioc 0 k, (label x ∘ p) i = (label y ∘ p) i) : x = y := by
    funext j
    obtain ⟨i,hi,hj⟩ := hp j
    apply Fin.ext
    simpa [hj,label] using he i hi
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    packing _ _ hk hm hn hd ht (fun x ↦ hbox x p) (fun x ↦ hbox x q)
      hb (capacity m n k p q) hl hc (filter_subset _ _) hs hin

end Erdos677.CutLocal
