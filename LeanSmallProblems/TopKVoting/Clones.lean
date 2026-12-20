module

public import LeanSmallProblems.TopKVoting.Optimum

/-! # Simultaneously scaling the number of candidates and shortening the lists -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Clones
open Paper Ballots Mixed Variable

variable {n k r l : ℕ} {D : ℝ} {V X : Type}

def parent (a : Fin (n * r)) : Fin n := (finProdFinEquiv.symm a).1

def expand (h : l ≤ k * r) (b : Report k n) : Report l (n * r) :=
  (Fin.castLEEmb h).trans (finProdFinEquiv.symm.toEmbedding.trans
    ((b.prodMap (Function.Embedding.refl _)).trans finProdFinEquiv.toEmbedding))

lemma consistent [PseudoMetricSpace X] {b : V → Report k n} {v : V → X}
    {u : Fin n → X} (hc : Consistent b v u) (h : l ≤ k * r) :
    Consistent (fun i => expand h (b i)) v (fun a => u (parent a)) := by
  intro i j a hj
  let J : Fin (k * r) := Fin.castLE h j
  let A : Fin n × Fin r := finProdFinEquiv.symm a
  have hp (i : V) (j : Fin l) : parent (expand h (b i) j) =
      b i (finProdFinEquiv.symm (Fin.castLE h j)).1 := by
    simp [parent,expand,Function.Embedding.prodMap]
  dsimp only
  rw [hp]
  apply hc
  intro t ht
  by_contra! hn
  let T : Fin (k * r) := finProdFinEquiv (t,A.2)
  have he : T.val < j.val := by
    have hd : t.val < J.divNat.val := hn
    change t.val < j.val / r at hd
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro he; have := A.2.isLt; omega)
    have hu := (Nat.le_div_iff_mul_le hr).mp (show t.val + 1 ≤ j.val / r from hd)
    change A.2.val + r * t.val < j.val
    have := A.2.isLt
    nlinarith
  let t' : Fin l := ⟨T.val,he.trans j.isLt⟩
  have eq : expand h (b i) t' = a := by
    have ht' : Fin.castLE h t' = T := rfl
    change finProdFinEquiv (Prod.map (b i) id (finProdFinEquiv.symm (Fin.castLE h t'))) = a
    rw [ht']
    unfold T
    rw [Equiv.symm_apply_apply]
    change finProdFinEquiv (b i t,A.2) = a
    rw [ht]
    exact finProdFinEquiv.apply_symm_apply a
  exact (not_le.mpr (show t' < j from he)) (hj t' eq)

variable [NeZero r]

theorem pure (h : l ≤ k * r) (bound : Guarantee l (n * r) D) : Guarantee k n D := by
  intro V inst ne b
  obtain ⟨w,hw⟩ := bound V (fun i => expand h (b i))
  refine ⟨parent w,fun Y _ v u hc o => ?_⟩
  have hh := hw Y v (fun a => u (parent a)) (consistent hc h) (finProdFinEquiv (o,0))
  simpa only [parent,Equiv.symm_apply_apply] using hh

def collapse (p : Fin (n * r) → ℝ) (a : Fin n) :=
  ∑ j : Fin r, p (finProdFinEquiv (a,j))

omit [NeZero r] in
lemma total (p : Fin (n * r) → ℝ) (f : Fin n → ℝ) :
    ∑ a, collapse p a * f a = ∑ b, p b * f (parent b) := by
  rw [← Equiv.sum_comp finProdFinEquiv (fun b : Fin (n * r) => p b * f (parent b)),
    Fintype.sum_prod_type]
  simp only [parent,Equiv.symm_apply_apply,collapse,sum_mul]

variable [NeZero n]

theorem random (h : l ≤ k * r) (bound : feasible l (n * r) D) : feasible k n D := by
  intro σ
  let τ : Profile l (n * r) := {voters := σ.voters, report := fun i => expand h (σ.report i)}
  obtain ⟨p,hp,hs⟩ := bound τ
  refine ⟨collapse p,⟨fun _ => sum_nonneg fun _ _ => hp.1 _,?_⟩,?_⟩
  · simpa only [mul_one,hp.2] using total p (fun _ => 1)
  intro Y _ v u hc o
  have hd := (consistent_iff.mp (consistent (consistent_iff.mpr hc) h))
  have hh := hs Y v (fun a => u (parent a)) hd (finProdFinEquiv (o,0))
  simp only [placement,total,parent,Equiv.symm_apply_apply] at hh ⊢
  exact hh

theorem optimal_le (hk : 1 ≤ k) (hkn : k ≤ n) (hl : 1 ≤ l) (h : l ≤ k * r) :
    optimal k n ≤ optimal l (n * r) := by
  have ht := (attained hl (h.trans (Nat.mul_le_mul_right _ hkn))).1
  exact (attained hk hkn).2 ⟨ht.1,random h ht.2⟩

omit [NeZero r] in
/-- Every positive nontrivial omission fraction has a triple-size instance
above the same lower bound, even arbitrarily close to full reporting. -/
theorem jump (hk : 1 ≤ k) (hkn : k < n) :
    ENNReal.ofReal (963 / 277) ≤ Paper.W (k * 3) (n * 3) :=
  Nonpolar.quantitative (by omega) (by omega)

omit [NeZero r] in
theorem scale_gap (hn : 2 ≤ n) :
    Paper.W (n - 1) n < Paper.W ((n - 1) * 3) (n * 3) := by
  rw [Arbitrary.complete_exact hn (m := 1) (by omega) le_rfl]
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 963 / 277) |>.mpr
    (by norm_num)) (jump (by omega) (by omega))

end TopKVoting.Clones
