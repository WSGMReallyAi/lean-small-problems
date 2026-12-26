module

public import LeanSmallProblems.TopKVoting.SharedBudget

/-! # From actual attack radii and ballots to the shared price bound -/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.SharedWorld
open Paper Ballots Mixed TwoOmissions Biased LogBudget SharedBudget

variable {V S : Type*} [Fintype V] [Fintype S] {k n : ℕ} [NeZero n]

/-- Any common threshold works. One may take the largest nonnegative
minimum of the first radius and the excess at a reported position. -/
theorem bound (b : V → Report k n) (w : V → ℝ) (x : S → Attack n) (z r : S → ℝ)
    (d : Fin n) (f : Fin k) (hf : f.val = 0) (hd : ∀ i j, b i j ≠ d)
    {g h U c y D : ℝ} (hh : 0 < h) (hu : 0 < U) (hc : 0 < c)
    (hy : 0 < y) (hy' : y * n ≤ k)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = h)
    (hz : ∀ s, 0 ≤ z s) (hn : ∑ s, z s * (x s).val d = 1)
    (hr : ∀ s, 0 ≤ r s) (hr' : ∀ s, r s ≤ (x s).val d)
    (hD : ∑ s, z s * r s = D)
    (hcut : ∀ s i j, min ((x s).val (b i f))
      ((x s).val (b i j) - inversion (b i) (x s).val) ≤ r s)
    (hg : ∀ a, g < ∑ s, z s * (x s).val a)
    (hm : ∑ i, w i * ((∑ s, z s * inversion (b i) (x s).val) - g) ≤ U)
    (loss : V → Fin n → ℝ) (hl : ∀ i a, 0 ≤ loss i a)
    (hbudget : ∀ a, ∑ i, w i * loss i a ≤ (∑ s, z s * (x s).val a) - g)
    (hfloor : ∀ i j, c ≤ loss i (b i j)) :
    2 * c * h ^ 2 / ((1 + (1 - D) / (c * h)) * exp (D / (c * h))) ≤ 2 * U / y := by
  classical
  let o (s) := (x s).property.2.choose
  have ho (s) : (x s).val (o s) = 0 := (x s).property.2.choose_spec
  let P (s : S) (a : Fin n) := if o s = a then z s * r s else 0
  let p a := ∑ s, P s a
  let t (s) := z s * ((x s).val d - r s)
  let T (s) := univ.filter fun i => ∃ j,
    r s < (x s).val (b i j) - inversion (b i) (x s).val
  let B (i) := ∑ s, z s * inversion (b i) (x s).val
  let X (a) := ∑ s, z s * (x s).val a
  have hP (s a) : 0 ≤ P s a := by
    unfold P
    split <;> [exact mul_nonneg (hz s) (hr s);exact le_rfl]
  have hfirst (i) : X (b i f) ≤ B i := by
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hz s)
    by_contra! he
    obtain ⟨j,hj,_⟩ := SharedRadius.common (b i) (x s) f (sub_pos.mpr he) (ho s).le
    exact Nat.not_lt_zero _ ((show j.val < f.val from hj).trans_eq hf)
  apply SharedBudget.bound b w (fun i => B i - g) loss (fun a => X a - g) p t T f
    hh hu hc hy hy' (Nat.zero_le f.val |>.trans_lt f.isLt) hw hs
    (fun i => sub_pos.mpr ((hg _).trans_le (hfirst i))) hm hl
    (fun a => sub_pos.mpr (hg a)) hbudget (fun i => sub_le_sub (hfirst i) le_rfl)
    hfloor (fun a => sum_nonneg fun s _ => hP s a) _
    (fun s => mul_nonneg (hz s) (sub_nonneg.mpr (hr' s))) _ _ _
  · unfold p
    rw [sum_comm]
    simpa [P] using hD
  · simp only [t,mul_sub,sum_sub_distrib,hn,hD]
  · intro s i hi j hj
    obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
    obtain ⟨m,hm'⟩ := (mem_filter.mp hj).2
    have ha := (min_le_iff.mp (hcut s i l)).resolve_right hl.not_ge
    obtain ⟨a,_,h⟩ := SharedRadius.common (b j) (x s) m hm' ha
    exact ⟨a,h⟩
  · intro i j
    have he (s) : z s * ((x s).val (b i j) - inversion (b i) (x s).val) ≤
        (if i ∈ T s then t s else 0) + before (b i) (P s) j.val := by
      have hn' : ¬Slots.early (b i) j d := by
        rintro ⟨l,_,hl⟩
        exact hd i l hl
      have hz' := SharedRadius.split_slot (b i) (x s) j d (o s) hn' (ho s) (hr' s)
        (i ∈ T s) (fun h => mem_filter.mpr ⟨mem_univ _, j,h⟩)
      apply (mul_le_mul_of_nonneg_left hz' (hz s)).trans
      rw [mul_add]
      apply add_le_add
      · simp [t,mul_ite]
      split
      next he' =>
        have hp := prior (b i) (hP s) he'
        simpa [P] using hp
      · rw [mul_zero]
        simpa [before] using grows (b i) (hP s) (Nat.zero_le j.val)
    have ha := sum_le_sum (s := univ) fun s _ => he s
    simp only [mul_sub,sum_sub_distrib,sum_add_distrib] at ha
    have hb : ∑ s, before (b i) (P s) j.val = before (b i) p j.val := by
      unfold before
      rw [sum_comm]
      refine sum_congr rfl fun l hl => ?_
      have hu' := (mem_range.mp hl).trans j.isLt
      simp only [dite_eq_left hu',p]
    rw [hb] at ha
    unfold X B credit
    linarith

/-- Coverage is the loss for the finite variational problem. -/
theorem cell (b : V → Report k n) (w : V → ℝ) (x : S → Attack n) (z r : S → ℝ)
    (d : Fin n) (f : Fin k) (hf : f.val = 0) (hd : ∀ i j, b i j ≠ d)
    {g U y D : ℝ} (hu : 0 < U) (hy : 0 < y) (hy' : y * n ≤ k)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hz : ∀ s, 0 ≤ z s) (hn : ∑ s, z s * (x s).val d = 1)
    (hr : ∀ s, 0 ≤ r s) (hr' : ∀ s, r s ≤ (x s).val d)
    (hD : ∑ s, z s * r s = D)
    (hcut : ∀ s i j, min ((x s).val (b i f))
      ((x s).val (b i j) - inversion (b i) (x s).val) ≤ r s)
    (hg : ∀ a, g < ∑ s, z s * (x s).val a)
    (hm : ∑ i, w i * ((∑ s, z s * inversion (b i) (x s).val) - g) ≤ U)
    (ht : ∀ a, ∑ i, w i * (if a ∈ univ.map (b i) then (1 : ℝ) else 0) ≤
      (∑ s, z s * (x s).val a) - g) :
    2 / ((2 - D) * exp D) ≤ 2 * U / y := by
  have hh := bound b w x z r d f hf hd zero_lt_one hu zero_lt_one hy hy' hw hs hz hn hr hr'
    hD hcut hg hm (fun i a => if a ∈ univ.map (b i) then 1 else 0)
    (by intros; split <;> norm_num) ht
    (fun i j => by rw [ite_eq_left (mem_map.mpr ⟨j,mem_univ _,rfl⟩)])
  simpa only [one_pow,mul_one,div_one,show 1+(1-D) = 2-D by ring] using hh

end TopKVoting.SharedWorld
