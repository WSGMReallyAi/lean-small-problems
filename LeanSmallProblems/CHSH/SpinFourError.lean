module

public import LeanSmallProblems.CHSH.SpinVolumeGap
public import LeanSmallProblems.CHSH.SpinCorners

/-! # Quantitative tests on two copies of at most four original axes -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Error
open Spin Tilt Global

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : Type*} {n : J → E} {δ h r : ℝ}

def FourNear (n : J → E) (δ : ℝ) : Prop :=
  ∀ F : Finset J, F.card ≤ 4 → ∀ t,
    Spin.Feasible.{u} Prod.fst (fun j : Bool × F => n j.2) t →
    Near δ Prod.fst (fun j : Bool × F => n j.2) t

def DoubleNear (n : J → E) (δ : ℝ) : Prop :=
  ∀ t, Spin.Feasible.{0} Prod.fst (fun j : Bool × J => n j.2) t →
    Near δ Prod.fst (fun j : Bool × J => n j.2) t

def part (n : J → E) (F : Finset J) (j : F) : piece n F :=
  ⟨n j, Submodule.subset_span (Set.mem_image_of_mem n j.property)⟩

lemma to_part (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ)
    (F : Finset J) (size : F.card ≤ 4) : DoubleNear (part n F) δ := by
  intro t ht
  let a := fun j : Bool × F => n j.2
  let b := fun j : Bool × F => part n F j.2
  have feasible : Spin.Feasible.{u} Prod.fst a t :=
    extend_table (piece n F) (fun j => (b j).property) ht
  obtain ⟨_, ⟨H, g, sp, s, one, rfl⟩, err⟩ := tests F size t feasible
  exact ⟨_, resize_single (n := b) (fun j => unit j.2)
    (s.pull (piece n F).subtypeₗᵢ) one, err⟩

lemma DoubleNear.restrict (h : DoubleNear n δ) {i j k l : J} (ij : j ≠ i) (kl : l ≠ k) :
    Bias.PassAt (n i) (n j) (n k) (n l) δ := by
  classical
  rintro _ ⟨H, g, sp, s, rfl⟩
  let f := fun a : Bool × J => (a.1, if a.1 then decide (a.2 = i) else decide (a.2 = k))
  let r : Spin.Strategy E H (Prod.fst : Bool × J → Bool) :=
    ⟨s.A, fun a => s.B (f a), s.w, s.unit, s.ha, fun a => s.hb (f a),
      fun a => s.ab (f a), fun a b => s.bc (f a) (f b)⟩
  let d := fun a : Spin.Label => (a.1, Tilt.four i j k l a)
  have test := (h _ ⟨H, g, sp, r, rfl⟩).restrict d
  have nd : (fun a : Bool × J => n a.2) ∘ d = Tilt.four (n i) (n j) (n k) (n l) := by
    funext a
    simp only [Function.comp_apply, d, Tilt.four, apply_ite n]
  have inv (a) : f (d a) = a := by
    refine Prod.ext rfl ?_
    simp only [f, d, Tilt.four]
    split_ifs <;> simp [*]
  have eq : (r.table (fun a => n a.2)) ∘ d = s.table (Tilt.four (n i) (n j) (n k) (n l)) := by
    funext a
    change ⟪s.A (n (d a).2) s.w, s.B (f (d a)) s.w⟫ = _
    rw [inv, show n (d a).2 = _ from congrFun nd a]
    rfl
  rw [eq, nd] at test
  exact test

lemma local_floor (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ)
    (hd : 0 ≤ δ) (large : √(6 * δ) ≤ 2 * Round.q * h) : Round.Local n h := by
  intro F size
  obtain ⟨z, hz, fit⟩ := cap_stability (n := part n F) (fun i => unit i)
    hd (to_part unit tests F size)
  refine ⟨(z : E), hz, fun i hi => ?_⟩
  have e : 1 ≤ 2 * ⟪n i, (z : E)⟫ ^ 2 + √(6 * δ) := fit ⟨i, hi⟩
  let x := |⟪n i, (z : E)⟫|
  have hp := Round.qpos
  have ha : 0 ≤ x := abs_nonneg _
  have hh : 0 ≤ h := nonneg_of_mul_nonneg_right ((Real.sqrt_nonneg _).trans large)
    (by positivity)
  by_contra! bad
  have bad' : x < Round.q - h := bad
  have sqx : x ^ 2 = ⟪n i, (z : E)⟫ ^ 2 := sq_abs _
  nlinarith [Round.qsq, mul_pos hp (sub_pos.mpr bad'), mul_nonneg ha
    (show 0 ≤ Round.q - x by linarith)]

lemma cross_gap (unit : ∀ i, ⟪n i, n i⟫ = 1) (tests : FourNear n δ)
    {i j k l : J} (hr : 0 < r) (hr' : r ≤ 1) (sep : r ^ 2 ≤ 1 - ⟪n i, n j⟫ ^ 2)
    (sep' : r ^ 2 ≤ 1 - ⟪n k, n l⟫ ^ 2) (cross : 1 / 16 ≤ ⟪n i, n k⟫ ^ 2)
    (vol : r ^ 6 ≤ gram4 (n i) (n j) (n k) (n l)) (hd : 0 ≤ δ) :
    r ^ 18 ≤ 2 ^ 39 * δ := by
  classical
  let F : Finset J := {i, j, k, l}
  have size : F.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))
  let a : F := ⟨i, by simp [F]⟩
  let b : F := ⟨j, by simp [F]⟩
  let c : F := ⟨k, by simp [F]⟩
  let d : F := ⟨l, by simp [F]⟩
  have ij : b ≠ a := by
    intro e
    have eq : j = i := congrArg Subtype.val e
    rw [eq, unit] at sep
    nlinarith
  have kl : d ≠ c := by
    intro e
    have eq : l = k := congrArg Subtype.val e
    rw [eq, unit] at sep'
    nlinarith
  have small : ⟪n k, n l⟫ ^ 2 < 1 := by nlinarith
  exact Bias.four_gap (u := part n F a) (v := part n F b) (p := part n F c)
    (q := part n F d) (unit i) (unit j) (unit k) (unit l) hr hr' sep small cross vol hd
    ((to_part unit tests F size).restrict ij kl)

end CHSH.Quantum.Error
