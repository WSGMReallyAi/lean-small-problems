module

public import LeanSmallProblems.FairShieldEdge
public import LeanSmallProblems.FairSurplus
import Mathlib.Tactic.Linarith

/-! The only possible gap in population, and comparison with the
earlier product bound for the original uniform fairness problem. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G T : Type*} [Finite I] [Finite G] {k d : ℕ}

lemma enough (n : 3 ≤ Nat.card I) (size : Nat.card G = Nat.card I + k + d)
    (h : (Nat.card I - 2) * (d + 1) + (d + 1) / 2 ≤ k) :
    attainable I G k := by
  intro u m
  apply any_groups m n size
  rw [show 2 * Nat.card I - 3 = 2 * (Nat.card I - 2) + 1 by omega,add_mul,one_mul,mul_assoc]
  rw [Nat.mul_add,Nat.mul_one] at h
  omega

/-- For fixed k and d every population is settled except possibly
the last one allowed by the singleton obstruction. -/
theorem gap (n : 3 ≤ Nat.card I) (size : Nat.card G = Nat.card I + k + d)
    (possible : Nat.card I ≤ 2 + k / (d + 1)) (fail : ¬ attainable I G k) :
    Nat.card I = 2 + k / (d + 1) ∧ k % (d + 1) < (d + 1) / 2 := by
  have bad : k < (Nat.card I - 2) * (d + 1) + (d + 1) / 2 :=
    lt_of_not_ge fun h ↦ fail (enough n size h)
  have eq := Nat.mod_add_div k (d + 1)
  rw [Nat.mul_comm (d + 1)] at eq
  have lim : Nat.card I = 2 + k / (d + 1) := by
    by_contra ne
    have h := Nat.mul_le_mul_right (d + 1)
      (show Nat.card I - 2 + 1 ≤ k / (d + 1) by omega)
    rw [Nat.add_mul,one_mul] at h
    omega
  rw [show Nat.card I - 2 = k / (d + 1) by omega] at bad
  exact ⟨lim,by omega⟩

theorem phase (n : 3 ≤ Nat.card I) (size : Nat.card G = Nat.card I + k + d)
    (away : Nat.card I ≠ 2 + k / (d + 1) ∨ (d + 1) / 2 ≤ k % (d + 1)) :
    attainable I G k ↔ Nat.card I ≤ 2 + k / (d + 1) := by
  constructor
  · intro h
    have := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mpr (necessary n size h)
    omega
  intro p
  by_contra b
  obtain ⟨e,t⟩ := gap n size p b
  omega

/-- Away from the single possible boundary population, the arity
can be truncated to the number of people. -/
theorem finite_phase [Fintype T] (n : 3 ≤ Nat.card I) (r : 3 ≤ Fintype.card T)
    (size : Nat.card G = Nat.card I + k + d)
    (away : ¬ Fintype.card T ≤ Nat.card I →
      Nat.card I ≠ 2 + k / (d + 1) ∨ (d + 1) / 2 ≤ k % (d + 1)) :
    guarantee I G T k ↔ min (Nat.card I) (Fintype.card T) ≤ 2 + k / (d + 1) := by
  classical
  have sz : Nat.card G = Nat.card I + (k + d) := by omega
  have eqd : k + d + 1 - k = d + 1 := by omega
  by_cases le : Fintype.card T ≤ Nat.card I
  · rw [sharp r le sz,eqd,← Nat.le_div_iff_mul_le (by omega : 0 < d + 1)]
    omega
  constructor
  · intro g
    by_contra! high
    let := Fintype.ofFinite I
    have : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card I ≤ Fintype.card T by rw [← Nat.card_eq_fintype_card]; omega)
    have orig : guarantee I G I k := by
      intro u m X x l j O bad
      let a := Function.invFun f
      obtain ⟨Y,y,p,v,z⟩ := g u m (X ∘ a) (fun t ↦ x (a t)) (fun t ↦ l (a t))
        (j ∘ a) (O ∘ a) (fun t ↦ bad (a t))
      refine ⟨Y,y,p,v,fun i ↦ ?_⟩
      simpa only [Function.comp_apply,a,Function.leftInverse_invFun f.injective i] using z (f i)
    have eq := Nat.card_eq_fintype_card (α := I)
    have h := (sharp (by omega : 3 ≤ Fintype.card I) eq.ge sz).mp orig
    rw [eqd,← Nat.le_div_iff_mul_le (by omega : 0 < d + 1)] at h
    omega
  intro p u m X x l j O bad
  obtain ⟨Y,y,e,v,_,w⟩ := (phase n size (away le)).mpr (by omega) u m
  exact ⟨Y,y,e,v,fun t ↦ w _ (x t) (l t) _ _ (bad t)⟩

/-- With repeated tests, the smaller of population and arity is the
exact parameter on the first nonvacuous diagonal. -/
theorem arity [Fintype T] (n : 3 ≤ Nat.card I) (r : 3 ≤ Fintype.card T)
    (size : Nat.card G = Nat.card I + k) :
    guarantee I G T k ↔ min (Nat.card I) (Fintype.card T) ≤ k + 2 := by
  rw [finite_phase n r (d := 0) (by omega : Nat.card G = Nat.card I + k + 0)
    (by intro; right; omega), Nat.div_one]
  omega

/-- For every fixed n ≥ 3 and every desired gain b ≥ 1, all sufficiently
large s give at least b additional goods over the product test. -/
theorem gain {n s b : ℕ} (pop : 3 ≤ n) (pos : 1 ≤ b)
    (large : (n - 1) * (n - 2 + (b - 1)) + 4 ≤ s) :
    let k := (2 * n - 3) * s + 1
    (2 * n - 3) * (2 * s) + 2 ≤ 2 * k ∧
    ∀ a, 2 * s + 1 ≤ a + b → k + 2 < FairMany.peak n a * (a + 1 - FairMany.peak n a) := by
  dsimp only
  refine ⟨by nlinarith,?_⟩
  intro a h
  have lo := Nat.le_mul_of_pos_left (n - 2 + (b - 1)) (by omega : 0 < n - 1)
  rw [FairMany.peak,min_eq_left (by omega : n - 1 ≤ (a + 1) / 2)]
  have mul := Nat.mul_le_mul_left (n - 1)
    (show 2 * s ≤ a + 1 - (n - 1) + (n - 2 + (b - 1)) by omega)
  rw [Nat.mul_add] at mul
  rw [show 2 * n - 3 = 2 * (n - 1) - 1 by omega,Nat.sub_mul,one_mul]
  have le := Nat.le_mul_of_pos_left s (by omega : 0 < 2 * (n - 1))
  rw [← Nat.mul_assoc,Nat.mul_comm (n - 1) 2] at mul
  omega

end FairMany.Atlas.Joint
