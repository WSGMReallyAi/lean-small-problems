import LeanSmallProblems.GillGrowth

/- Audit the interfaces without relying on the short names of the gap
and minimum predicates. Run with lake env lean scripts/gill/Check.lean. -/

open Gill List Real Asymptotics Filter
variable {A : Type} {δ : ℝ} (w : List A) (hd : δ < 1)

#print Gill.PFA
#print Gill.PFA.run
#print Gill.PFA.step
#print Gill.PFA.score

example {k : ℕ} (M : PFA A k) :
    M.Wins w δ ↔ ∀ v : List A, v.length = w.length → v ≠ w → M.score w - M.score v > δ := by
  unfold PFA.Wins
  refine forall_congr' fun v => ?_
  constructor <;> intro h hl hv <;> linarith [h hl hv]

example :
    IsLeast {k | ∃ M : PFA A k, ∀ v : List A, v.length = w.length → v ≠ w →
      M.score v < M.score w - δ} (states w δ hd) :=
  ⟨(states_exact w hd).1, fun _ h => states_le hd h⟩

example {a b : A} (ab : a ≠ b) (hδ : 0 < δ) :
    (fun n : ℕ => (states (replicate n a ++ replicate n b) δ hd : ℝ))
      =Θ[atTop] (fun n : ℕ => (log n) ^ 2 / log (log n)) :=
  two_runs_theta ab hδ hd

#check Gill.two_runs_theta
#print axioms Gill.Period.cycles
#print axioms Gill.Period.approx
#print axioms Gill.landau
#print axioms Gill.Modular.upper
#print axioms Gill.Growth.lcm_cutoff
#print axioms Gill.Growth.lower
#print axioms Gill.Growth.upper
#print axioms Gill.states_exact
#print axioms Gill.states_le
#print axioms Gill.two_runs_theta

#check Gill.two_runs_uniform
#print axioms Gill.Growth.lower_uniform
#print axioms Gill.Growth.upper_uniform
#print axioms Gill.two_runs_uniform
