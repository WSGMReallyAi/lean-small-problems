module

public import LeanSmallProblems.CHSH.SharedFreedom
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # Binary incidence criterion for independent visibility intervals -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Freedom
open Parity

abbrev Bit := ZMod 2
abbrev Inc (J Y : Type*) := (J × Y) →₀ Bit
variable {J Y E : Type*} [Fintype J]

def row (s : Row J Y) : Inc J Y := ∑ i : J, Finsupp.single (i,s i) 1
def spanRows (S : Set (Row J Y)) := Submodule.span Bit (row '' S)

def phase (b : Bit) : ℝ := if b = 0 then 1 else -1

lemma phase_add (b c : Bit) : phase (b+c) = phase b * phase c := by
  have unit (x : Bit) (h : x ≠ 0) : x = 1 := by
    have ht := x.val_lt
    have hz : x.val ≠ 0 := by
      intro he
      apply h
      rw [← ZMod.natCast_zmod_val x,he,Nat.cast_zero]
    rw [← ZMod.natCast_zmod_val x,show x.val = 1 by omega,Nat.cast_one]
  by_cases hb : b = 0
  · simp [hb,phase]
  by_cases hc : c = 0
  · simp [hc,phase]
  rw [unit b hb,unit c hc,one_add_one_eq_two,show (2 : Bit) = 0 by rfl]
  norm_num [phase]

lemma phase_sum {ι : Type*} (s : Finset ι) (v : ι → Bit) :
    phase (∑ i ∈ s, v i) = ∏ i ∈ s, phase (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,phase_add,ih]

theorem isolate_iff {S : Set (Row J Y)} {r : Row J Y} :
    Isolate S r ↔ row r ∉ spanRows S := by
  constructor
  · rintro ⟨d,hd,hg⟩ hr
    let f := Finsupp.linearCombination Bit (fun p : J × Y => if d p.1 p.2 then (1:Bit) else 0)
    have eq (s : Row J Y) : phase (f (row s)) = mask d s := by
      rw [row,map_sum,phase_sum]
      apply prod_congr rfl
      intro i _
      unfold f
      rw [Finsupp.linearCombination_single,one_smul]
      cases h : d i (s i) <;> simp [phase,sign,h]
    have sub : spanRows S ≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,hs,rfl⟩
      have h := (eq s).trans (hg s hs)
      change f (row s) = 0
      by_contra e
      norm_num [phase,e] at h
    have hz : f (row r) = 0 := sub hr
    have h := (eq r).trans hd
    norm_num [phase,hz] at h
  · intro hr
    have sep : ∃ f : Inc J Y →ₗ[Bit] Bit, f (row r) ≠ 0 ∧ spanRows S ≤ f.ker := by
      exact Submodule.exists_le_ker_of_notMem (K := Bit) (V := Inc J Y)
        (p := spanRows S) (v := row r) hr
    obtain ⟨f,hf,hg⟩ := sep
    let d := fun (i : J) (y : Y) => decide (f (Finsupp.single (i,y) 1) ≠ 0)
    have eq (s : Row J Y) : mask d s = phase (f (row s)) := by
      rw [row,map_sum,phase_sum]
      apply prod_congr rfl
      intro i _
      by_cases h : f (Finsupp.single (i,s i) 1) = 0 <;> simp [d,sign,phase,h]
    refine ⟨d, by rw [eq,phase,ite_eq_right hf],fun s hs => ?_⟩
    have he : f (row s) = 0 := hg (Submodule.subset_span ⟨s,hs,rfl⟩)
    simp [eq,he,phase]

variable [DecidableEq J] [Nonempty Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- No assumption of independence among the unit rows held fixed.
Entries outside S and Z may adapt to the chosen visibilities. -/
theorem incidence_iff {D : Set J} {T : Table J Y E} {S F Z : Set (Row J Y)}
    (hF : F.Finite) (hZ : Z.Finite) (hsub : F ⊆ S) (hd : Disjoint S Z)
    (ht : ∀ s ∈ S, ‖T s‖ = 1) (lo : Row J Y → ℝ)
    (hl : ∀ r ∈ F, -1 ≤ lo r ∧ lo r < 1) :
    Box D T S F Z lo ↔
      (∃ U, At D U ∧ Agrees S T U) ∧
      (∀ r ∈ F, row r ∉ spanRows (S \ {r})) ∧
      (∀ r ∈ Z, row r ∉ spanRows S) := by
  simp only [box_iff hF hZ hsub hd ht lo hl, Separate, isolate_iff]

end CHSH.Quantum.Shared.Freedom
