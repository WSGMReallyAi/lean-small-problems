module
public import LeanSmallProblems.HomPolynomials.PulseRead

/-! # Propagating a nonzero test through a sequence of repaired layers
The finite experiment can contain all other vertices and all previous
decisions. Only the one-coordinate translations in the statement are used. -/
@[expose] public section
namespace HomPulse
open Finset
variable {Ω K : Type*} [Fintype Ω] [Field K] [Fintype K] [DecidableEq K]

def zeros (f : Ω → K) := (univ.filter fun x => f x = 0).card

/-- A field translation of a fresh coefficient moves the raw test with
slope given by the preceding test. Zero slope is charged to that test. -/
theorem step_bound (f g : Ω → K) (move : K → Equiv.Perm Ω)
    (aff : ∀ t x, g (move t x) = g x + t * f x) :
    zeros g * Fintype.card K ≤ zeros f * Fintype.card K + Fintype.card Ω := by
  let hit (x : Ω) : ℕ := if g x = 0 then 1 else 0
  have one (x : Ω) : ∑ t, hit (move t x) ≤
      (if f x = 0 then 1 else 0) * Fintype.card K + 1 := by
    unfold hit
    rw [sum_boole,Nat.cast_id]
    by_cases z : f x = 0
    · rw [ite_eq_left z,one_mul]
      exact (card_le_univ _).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right z,zero_mul,zero_add]
      refine card_le_one.mpr fun i hi j hj => ?_
      have e : g (move i x) = g (move j x) :=
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      rw [aff,aff] at e
      exact mul_right_cancel₀ z (add_left_cancel e)
  have same (t : K) : ∑ x, hit (move t x) = zeros g := by
    rw [Equiv.sum_comp (move t) hit]
    simp only [hit,sum_boole,Nat.cast_id,zeros]
  have tot := sum_le_sum (s := univ) (fun x _ => one x)
  rw [sum_comm] at tot
  simp_rw [same] at tot
  rw [sum_add_distrib,← sum_mul] at tot
  simpa only [sum_boole,Nat.cast_id,sum_const,card_univ,smul_eq_mul,mul_one,zeros,
    Nat.mul_comm] using tot

/-- A repair can be chosen adaptively. The fresh value need only have
a small zero set; independence from the event of repair is unnecessary. -/
theorem repaired (f g y u : Ω → K) (move : K → Equiv.Perm Ω)
    (aff : ∀ t x, g (move t x) = g x + t * f x)
    (choice : ∀ x, y x = g x ∨ y x = u x)
    (fresh : zeros u * Fintype.card K ≤ 2 * Fintype.card Ω) :
    zeros y * Fintype.card K ≤ zeros f * Fintype.card K + 3 * Fintype.card Ω := by
  classical
  have bound : zeros y ≤ zeros g + zeros u := by
    unfold zeros
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    have z := (mem_filter.mp hx).2
    rcases choice x with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h.symm.trans z⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm.trans z⟩)
  have h := Nat.mul_le_mul_right (Fintype.card K) bound
  rw [Nat.add_mul] at h
  have := step_bound f g move aff
  omega

/-- The exceptional probability grows additively, without any assumption
of independence between different paths. -/
theorem along (x g u : ℕ → Ω → K) (move : ℕ → K → Equiv.Perm Ω)
    (start : zeros (x 0) * Fintype.card K ≤ 2 * Fintype.card Ω)
    (n : ℕ)
    (aff : ∀ j < n, ∀ t a, g j (move j t a) = g j a + t * x j a)
    (choice : ∀ j < n, ∀ a, x (j + 1) a = g j a ∨ x (j + 1) a = u j a)
    (fresh : ∀ j < n, zeros (u j) * Fintype.card K ≤ 2 * Fintype.card Ω) :
    zeros (x n) * Fintype.card K ≤ (2 + 3 * n) * Fintype.card Ω := by
  induction n with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using start
  | succ n ih =>
    have prev := ih (fun j hj => aff j (Nat.lt_succ_of_lt hj))
      (fun j hj => choice j (Nat.lt_succ_of_lt hj))
      (fun j hj => fresh j (Nat.lt_succ_of_lt hj))
    have hn := Nat.lt_succ_self n
    have next := repaired _ _ _ _ (move n) (aff n hn) (choice n hn) (fresh n hn)
    exact next.trans ((Nat.add_le_add_right prev _).trans (by
      rw [← Nat.add_mul, Nat.mul_succ, ← Nat.add_assoc]))

/-- Extract a single assignment for an arbitrary weighted family of bad
events. An event may use the same random coordinates as all the others. -/
theorem average {I : Type*} [Fintype I] [Nonempty Ω]
    (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)] (cost : I → ℕ)
    (rate : I → ℕ) (p : ℕ)
    (h : ∀ i, (univ.filter (bad i)).card * p ≤ rate i * Fintype.card Ω) :
    ∃ x, (∑ i, if bad i x then cost i else 0) * p ≤ ∑ i, cost i * rate i := by
  let w := fun x => (∑ i, if bad i x then cost i else 0) * p
  have total : ∑ x, w x ≤ ∑ _x : Ω, ∑ i, cost i * rate i := by
    unfold w
    rw [← sum_mul, sum_comm, sum_mul, sum_const, card_univ, smul_eq_mul, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    refine le_trans ?_ (le_trans (Nat.mul_le_mul_left (cost i) (h i)) ?_)
    · exact le_of_eq (by ac_rfl)
    · exact le_of_eq (by ac_rfl)
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty total
  exact ⟨x,hx⟩

end HomPulse
