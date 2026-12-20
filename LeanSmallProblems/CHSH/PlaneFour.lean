module

public import LeanSmallProblems.CHSH.PlaneThree
public import Mathlib.Analysis.Convex.Radon

/-! # Helly number for two planar receivers -/

@[expose] public section
noncomputable section
open Set
namespace CHSH.Quantum.Plane

variable {E : Type*} {o : E → Bool} {N : E → Ray} {T : E → ℝ}

def cell (b : Bool) (n : Ray) (t : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {r | Effect r.1 r.2.1 r.2.2 ∧
    (b = false → t ^ 2 ≤ quad r.1 r.2.1 r.2.2 n.z n.x) ∧
    (b = true → t ^ 2 + quad r.1 r.2.1 r.2.2 n.x (-n.z) ≤ 1)}

lemma cell_compact (b : Bool) (n : Ray) (t : ℝ) : IsCompact (cell b n t) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc (a := ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) (b := (1, 1, 1)))
  · unfold cell Effect quad
    simp only [ofPred_and, ofPred_forall]
    repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro _ | apply isClosed_le
    all_goals fun_prop
  · rintro ⟨a, u, c⟩ ⟨h, _⟩
    change Effect a u c at h
    obtain ⟨ha, ha', hc, hc'⟩ := h.diag
    have e := h 1 1
    unfold quad at e
    exact ⟨⟨ha, show -1 ≤ u by linarith [e.1], hc⟩, ⟨ha', show u ≤ 1 by linarith [e.2], hc'⟩⟩

lemma cell_convex (b : Bool) (n : Ray) (t : ℝ) : Convex ℝ (cell b n t) := by
  rintro ⟨a, u, c⟩ ⟨h, l, r⟩ ⟨d, v, f⟩ ⟨k, l', r'⟩ x y hx hy he
  have eq (z w : ℝ) :
      quad (x * a + y * d) (x * u + y * v) (x * c + y * f) z w =
        x * quad a u c z w + y * quad d v f z w := by unfold quad; ring
  refine ⟨fun z w => ?_, fun hb => ?_, fun hb => ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, eq]
    refine ⟨add_nonneg (mul_nonneg hx (h z w).1) (mul_nonneg hy (k z w).1), ?_⟩
    exact (add_le_add (mul_le_mul_of_nonneg_left (h z w).2 hx)
      (mul_le_mul_of_nonneg_left (k z w).2 hy)).trans_eq (by rw [← add_mul, he, one_mul])
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, eq]
    exact le_trans (by rw [← add_mul, he, one_mul])
      (add_le_add (mul_le_mul_of_nonneg_left (l hb) hx) (mul_le_mul_of_nonneg_left (l' hb) hy))
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, eq]
    have e := add_le_add (mul_le_mul_of_nonneg_left (r hb) hx)
      (mul_le_mul_of_nonneg_left (r' hb) hy)
    simp only at e
    linarith only [e, he, congrArg (fun s : ℝ => s * t ^ 2) he]

lemma cells_iff : Works.{0} o N T univ ↔ (⋂ e, cell (o e) (N e) (T e)).Nonempty := by
  rw [matrix_iff, nonempty_iInter]
  constructor
  · rintro ⟨a, b, c, he, l, r⟩
    exact ⟨(a, b, c), fun e => ⟨he, l e, r e⟩⟩
  rintro ⟨⟨a, b, c⟩, h⟩
  rcases isEmpty_or_nonempty E with k | k
  · exact ⟨0, 0, 0, by intro z x; simp [quad, add_nonneg (sq_nonneg z) (sq_nonneg x)],
      isEmptyElim, isEmptyElim⟩
  exact ⟨a, b, c, (h (Classical.choice k)).1, fun e => (h e).2.1, fun e => (h e).2.2⟩

def Check (o : E → Bool) (N : E → Ray) (T : E → ℝ) (s : Finset E) :=
  Works.{0} (fun i : ↥s => o i) (fun i => N i) (fun i => T i) univ

theorem four_iff : Works.{0} o N T univ ↔ ∀ s : Finset E, s.card ≤ 4 → Check o N T s := by
  rw [cells_iff]
  constructor
  · rintro ⟨r, h⟩ s _
    exact cells_iff.mpr ⟨r, mem_iInter.mpr fun i => mem_iInter.mp h i.val⟩
  intro h
  apply Convex.helly_theorem_compact' (𝕜 := ℝ) (fun e => cell_convex _ _ _)
    (fun e => cell_compact _ _ _)
  intro s hs
  norm_num [Module.finrank_prod] at hs
  obtain ⟨r, hr⟩ := cells_iff.mp (h s hs)
  exact ⟨r, mem_iInter₂.mpr fun i hi => mem_iInter.mp hr ⟨i, hi⟩⟩


namespace Four

abbrev Label := Bool × Bool
def τ₄ := √(3 / 5)
lemma sq_four : τ₄ ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)

def a : Ray := ⟨1, 0, by norm_num⟩
def b : Ray := ⟨0, 1, by norm_num⟩
def c : Ray := ⟨√(1 / 2), √(1 / 2), by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩
def d : Ray := ⟨√(1 / 2), -√(1 / 2), by rw [neg_sq, Real.sq_sqrt (by norm_num)]; norm_num⟩
def axes (e : Label) : Ray :=
  if e.1 then (if e.2 then d else c) else (if e.2 then b else a)

lemma impossible : ¬ Works.{0} Prod.fst axes (fun _ => τ₄) univ := by
  intro h
  obtain ⟨u, v, w, _, f, g⟩ := matrix_iff.mp h
  have l := f (false, false) rfl
  have r := f (false, true) rfl
  have j := g (true, false) rfl
  have k := g (true, true) rfl
  simp only [axes, Bool.false_eq_true, ite_true, ite_false, a, b, c, d, sq_four] at l r j k
  apply four_obstruction u v w l r
  · unfold quad at k ⊢
    rw [neg_sq, Real.sq_sqrt (by norm_num)] at k
    linarith only [k, congrArg (fun s : ℝ => v * s) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))]
  · unfold quad at j ⊢
    rw [neg_sq, Real.sq_sqrt (by norm_num)] at j
    linarith only [j, congrArg (fun s : ℝ => v * s) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2))]

/-- Deleting one constraint leaves a matrix with eigenvalues (3 / 5,1/5)
or (4/5,2 / 5), depending on the owner of the missing label. -/
lemma without_one (e : Label) :
    ∃ r, ∀ f : Label, f ≠ e → r ∈ cell f.1 (axes f) τ₄ := by
  let s : ℝ := if e.2 then -1 else 1
  have hs : s ^ 2 = 1 := by unfold s; split <;> norm_num
  have h₁ : -1 ≤ s := by nlinarith
  have h₂ : s ≤ 1 := by nlinarith
  have diag (z x : ℝ) : 0 ≤ quad (2 / 5 - s / 5) 0 (2 / 5 + s / 5) z x ∧
      quad (2 / 5 - s / 5) 0 (2 / 5 + s / 5) z x ≤ z ^ 2 + x ^ 2 := by
    unfold quad
    constructor <;> linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg z),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg z), mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg x), sq_nonneg z, sq_nonneg x]
  have off (z x : ℝ) : 0 ≤ quad (3 / 5) (-s / 5) (3 / 5) z x ∧
      quad (3 / 5) (-s / 5) (3 / 5) z x ≤ z ^ 2 + x ^ 2 := by
    unfold quad
    constructor <;> linarith [sq_nonneg (s * z + x), sq_nonneg (s * z - x),
      sq_nonneg z, sq_nonneg x,
      congrArg (fun y : ℝ => y * z ^ 2) hs]
  have q := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have aux := congrArg (fun y : ℝ => y * s) q
  by_cases h : e.1 = true
  · refine ⟨(3 / 5, -s / 5, 3 / 5), fun f hf => ⟨off, ?_, ?_⟩⟩
    · intro k
      simp only [axes, k, Bool.false_eq_true, ite_false, sq_four]
      split <;> norm_num [a, b, quad]
    · intro k
      have ne : f.2 ≠ e.2 := fun l => hf (Prod.ext (k.trans h.symm) l)
      simp only [axes, k, ite_true, sq_four]
      split
      · next t =>
        have es : s = 1 := by unfold s; split <;> grind
        simp only [d, quad, es]
        linarith
      · next t =>
        have es : s = -1 := by unfold s; split <;> grind
        simp only [c, quad, es]
        linarith
  · have h' := Bool.eq_false_iff.mpr h
    refine ⟨(2 / 5 - s / 5, 0, 2 / 5 + s / 5), fun f hf => ⟨diag, ?_, ?_⟩⟩
    · intro k
      have ne : f.2 ≠ e.2 := fun l => hf (Prod.ext (k.trans h'.symm) l)
      simp only [axes, k, Bool.false_eq_true, ite_false, sq_four]
      split
      · next t =>
        have es : s = 1 := by unfold s; split <;> grind
        norm_num [b, quad, es]
      · next t =>
        have es : s = -1 := by unfold s; split <;> grind
        norm_num [a, quad, es]
    · intro k
      simp only [axes, k, ite_true, sq_four]
      split <;> simp only [c, d, quad] <;> linarith only [q, aux]

theorem sharp : (∀ L : Finset Label, L.card ≤ 3 → Check Prod.fst axes (fun _ => τ₄) L) ∧
    ¬ Works.{0} Prod.fst axes (fun _ => τ₄) univ := by
  refine ⟨fun L h => ?_, impossible⟩
  obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show L.card < (Finset.univ : Finset Label).card by simp [Label]; omega)
  obtain ⟨r, hr⟩ := without_one e
  exact cells_iff.mpr ⟨r, mem_iInter.mpr fun f => hr f.val (by
    intro k
    exact he (k ▸ f.property))⟩

end Four
end CHSH.Quantum.Plane
