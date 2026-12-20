module

public import LeanSmallProblems.TopKVoting.Decision

/-! # Support reduction for arbitrary ballot and scenario arrays -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Kernel
open Decision Ballots

variable {B S : Type} {n : ℕ}

def uniform [Fintype B] (g : S → B → Fin n → ℝ) :=
  ∀ u : B → ℝ, (∀ b, 0 ≤ u b) →
    ∃ p, Blocker (fun s i => ∑ b, u b * g s b i) p

/-- For instance, take n to be the number of legal committees,
and g the per-ballot cost less the scaled cost of the comparator in s. -/
theorem reduce [Fintype B] (g : S → B → Fin n → ℝ) :
    ¬ uniform g ↔
    ∃ t : Finset S, t.card ≤ n ∧ ∃ z : S → ℝ, (∀ s ∈ t, 0 ≤ z s) ∧
    ∃ v : Finset B, v.card ≤ n ∧ ∃ u : B → ℝ, (∀ b ∈ v, 0 ≤ u b) ∧
      ∀ i, 0 < ∑ b ∈ v, u b * ∑ s ∈ t, z s * g s b i := by
  classical
  have eq (t : Finset S) (z : S → ℝ) (u : B → ℝ) (i : Fin n) :
      ∑ s ∈ t, z s * ∑ b, u b * g s b i =
      ∑ b, u b * ∑ s ∈ t, z s * g s b i := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun s _ => mul_left_comm _ _ _
  unfold uniform
  simp only [not_forall]
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨t,ht,z,hz,hg⟩ := (obstruction _).mp h
    obtain ⟨v,_,hv,w,hw,he⟩ := compress (fun b i => ∑ s ∈ t, z s * g s b i)
      univ u (fun b _ => hu b)
    refine ⟨t,ht,z,hz,v,hv,w,hw,fun i => ?_⟩
    rw [he i,← eq]
    exact hg i
  · rintro ⟨t,ht,z,hz,v,hv,u,hu,h⟩
    refine ⟨fun b => if b ∈ v then u b else 0,fun b => ?_,
      (obstruction _).mpr ⟨t,ht,z,hz,fun i => ?_⟩⟩
    · dsimp
      split
      · exact hu b (by assumption)
      · exact le_rfl
    rw [eq]
    simpa [ite_mul,← sum_filter] using h i

/-- The numerical part of the projection degree calculation. -/
lemma step (a b d : ℕ) (ha : a ≤ d) (hb : b ≤ d) :
    (a+b)*d ≤ d^2+a*b := by
  nlinarith [Nat.mul_le_mul_right (d-b) ha,Nat.sub_add_cancel hb]

def deg (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 => 2 * (n^(2^i)) * deg n i

theorem growth (n i : ℕ) : deg n i = 2^i * n^(2^i) := by
  induction i with
  | zero => simp [deg]
  | succ i ih => rw [deg,ih,pow_succ 2 i,pow_mul]; ring

def polynomial (x : ℝ) :=
  1421*x^6 - 1736*x^5 - 931*x^4 - 2824*x^3 + 103*x^2 - 144*x + 15

theorem isolate : polynomial 2.026128 < 0 ∧ 0 < polynomial 2.026129 ∧
    StrictMonoOn polynomial (Set.Ici 2) := by
  refine ⟨by norm_num [polynomial],by norm_num [polynomial],?_⟩
  have he (x : ℝ) : polynomial x =
      1421*(x-2)^6 + 15316*(x-2)^5 + 66969*(x-2)^4 + 147648*(x-2)^3 +
      162975*(x-2)^2 + 70540*(x-2) - 1957 := by unfold polynomial; ring
  intro x hx y _ h
  change 2 ≤ x at hx
  rw [he,he]
  gcongr

end TopKVoting.Kernel
