module

public import LeanSmallProblems.CHSH.Joint

/-! # Finite shared randomness and a linear system of Lorentz cones

I labels a choice of active receiver and one deterministic response table
for all spectators. For a fixed owner use only its indices. Y and B are
the active settings and outcomes, padded to common finite alphabets.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared

universe u
variable {I : Type u} {E Y B C Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype B]

structure Block (E Y B : Type*) where
  p : Y → B → ℝ
  v : Y → B → E

def Good (b : Block E Y B) (t : ℝ) : Prop :=
  0 ≤ t ∧ (∀ y a, ‖b.v y a‖ ≤ b.p y a) ∧
    (∀ y, ∑ a, b.p y a = t) ∧ ∃ r : E, ∀ y, ∑ a, b.v y a = r

structure Readout (I E Y B C : Type*) where
  /-- Zero on spectator mismatches, one half on matches. -/
  gate : I → C → ℝ
  axis : C → E
  setting : I → C → Y
  outcome : I → C → B

def entry (R : Readout I E Y B C) (i : I) (b : Block E Y B) (c : C) :=
  R.gate i c * (b.p (R.setting i c) (R.outcome i c) +
    ⟪R.axis c, b.v (R.setting i c) (R.outcome i c)⟫)

def merge (s : Finset Ω) (w : Ω → ℝ) (b : Ω → Block E Y B) : Block E Y B :=
  ⟨fun y a => ∑ j ∈ s, w j * (b j).p y a,
   fun y a => ∑ j ∈ s, w j • (b j).v y a⟩

lemma merge_good (s : Finset Ω) {w : Ω → ℝ} {b : Ω → Block E Y B}
    (hw : ∀ j, 0 ≤ w j) (hb : ∀ j, Good (b j) 1) :
    Good (merge s w b) (∑ j ∈ s, w j) := by
  refine ⟨sum_nonneg (fun j _ => hw j), fun y a => ?_, fun y => ?_, ?_⟩
  · apply (norm_sum_le s _).trans
    apply sum_le_sum
    intro j _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw j)]
    exact mul_le_mul_of_nonneg_left ((hb j).2.1 y a) (hw j)
  · simp only [merge]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← mul_sum, (hb j).2.2.1 y, mul_one]
  · choose r hr using fun j => (hb j).2.2.2
    refine ⟨∑ j ∈ s, w j • r j, fun y => ?_⟩
    simp only [merge]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← smul_sum, hr j y]

omit [Fintype B] in
lemma merge_entry (R : Readout I E Y B C) (i : I) (s : Finset Ω) (w : Ω → ℝ)
    (b : Ω → Block E Y B) (c : C) :
    entry R i (merge s w b) c = ∑ j ∈ s, w j * entry R i (b j) c := by
  simp only [entry, merge, inner_sum, real_inner_smul_right, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma normalize [Nonempty B] (R : Readout I E Y B C) (i : I) {b : Block E Y B} {t : ℝ}
    (h : Good b t) : ∃ a, Good a 1 ∧ ∀ c, t * entry R i a c = entry R i b c := by
  classical
  obtain ⟨ht,hv,hp,r,hr⟩ := h
  rcases ht.eq_or_lt with z|pos
  · subst t
    let a : B := Classical.arbitrary B
    refine ⟨⟨fun _ j => if j = a then 1 else 0, fun _ _ => 0⟩,
      ⟨zero_le_one, fun _ j => by simp; split <;> norm_num, fun _ => by simp, 0, by simp⟩, ?_⟩
    have pp (y : Y) (j : B) : b.p y j = 0 := by
      apply le_antisymm _ ((norm_nonneg _).trans (hv y j))
      exact (single_le_sum (f := b.p y) (fun k _ =>
        (norm_nonneg _).trans (hv y k)) (mem_univ j)).trans_eq (hp y)
    have vv (y : Y) (j : B) : b.v y j = 0 :=
      norm_le_zero_iff.mp ((hv y j).trans_eq (pp y j))
    intro c
    simp [entry, pp, vv]
  · refine ⟨⟨fun y j => t⁻¹ * b.p y j, fun y j => t⁻¹ • b.v y j⟩,
      ⟨zero_le_one, fun y j => ?_, fun y => ?_, t⁻¹ • r, fun y => ?_⟩, fun c => ?_⟩
    · simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos)]
      exact mul_le_mul_of_nonneg_left (hv y j) (by positivity)
    · simp [← mul_sum, hp, pos.ne']
    · simp [← smul_sum, hr]
    · simp only [entry, real_inner_smul_right]
      field_simp

def Mixture (R : Readout I E Y B C) (P : C → ℝ) :=
  ∃ (Ω : Type u) (_ : Fintype Ω) (f : Ω → I) (w : Ω → ℝ) (b : Ω → Block E Y B),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, Good (b j) 1) ∧
    ∀ c, P c = ∑ j, w j * entry R (f j) (b j) c

variable [Fintype I]

def System (R : Readout I E Y B C) (P : C → ℝ) :=
  ∃ (t : I → ℝ) (a : I → Block E Y B), (∑ i, t i = 1) ∧
    (∀ i, Good (a i) (t i)) ∧ ∀ c, P c = ∑ i, entry R i (a i) c

theorem collect [Fintype Ω] (R : Readout I E Y B C) (P : C → ℝ) (f : Ω → I)
    (w : Ω → ℝ) (b : Ω → Block E Y B) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hb : ∀ j, Good (b j) 1) (he : ∀ c, P c = ∑ j, w j * entry R (f j) (b j) c) :
    System R P := by
  classical
  refine ⟨fun i => ∑ j with f j = i, w j, fun i => merge (univ.filter (fun j => f j = i)) w b,
    (sum_fiberwise univ f w).trans hs, fun _ => merge_good _ hw hb, fun c => ?_⟩
  rw [he, ← sum_fiberwise univ f]
  apply sum_congr rfl
  intro i _
  rw [merge_entry]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

theorem mixture_iff [Nonempty B] (R : Readout I E Y B C) (P : C → ℝ) :
    Mixture R P ↔ System R P := by
  constructor
  · rintro ⟨Ω,F,f,w,b,hw,hs,hb,he⟩
    exact collect R P f w b hw hs hb he
  · rintro ⟨t,a,hs,hb,he⟩
    choose b good eq using fun i => normalize R i (hb i)
    refine ⟨I, inferInstance, id, t, b, fun i => (hb i).1, hs, good, fun c => ?_⟩
    rw [he]
    exact sum_congr rfl fun i _ => (eq i c).symm

end CHSH.Quantum.Shared
