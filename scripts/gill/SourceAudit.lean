import LeanSmallProblems.GillOptimal
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Finset.Max

/- Matrix and double-minimum audit. Run on the same checkout as GillGrowth. -/
namespace GillReview
open Gill List Filter Asymptotics Real Matrix
variable {A : Type} {k : ℕ} (M : PFA A k)

def transitions (w : List A) : Matrix (Fin k) (Fin k) ℝ :=
  (w.map (fun c => Matrix.of (M.P c))).prod

theorem row_formula (w : List A) (p : Fin k → ℝ) :
    M.run w p = (p ᵥ* transitions M w) ⬝ᵥ M.accept := by
  induction w generalizing p with
  | nil => simp [PFA.run, transitions, dotProduct]
  | cons a w ih =>
    have step : M.step a p = p ᵥ* Matrix.of (M.P a) := by
      funext j
      rfl
    rw [PFA.run, ih, step]
    simp only [transitions, map_cons, prod_cons, Matrix.vecMul_vecMul]

def rho (w : List A) : ℝ := (M.start ᵥ* transitions M w) ⬝ᵥ M.accept

theorem matrix_score (w : List A) : M.score w = rho M w := row_formula M w M.start

def feasible (w : List A) (δ : ℝ) : Set ℕ :=
  {j | ∃ Q : PFA A j, ∀ v : List A, v.length = w.length → v ≠ w →
       rho Q w - rho Q v > δ}

theorem iff_can (w : List A) (δ : ℝ) (j : ℕ) :
    j ∈ feasible w δ ↔ Can j w δ := by
  unfold feasible Can PFA.Wins
  simp only [Set.mem_ofPred_eq, matrix_score]
  apply exists_congr
  intro Q
  apply forall_congr'
  intro v
  constructor <;> intro h hl hn <;> linarith [h hl hn]

theorem least (w : List A) {δ : ℝ} (hd : δ < 1) :
    IsLeast (feasible w δ) (states w δ hd) := by
  exact ⟨(iff_can _ _ _).mpr (states_exact w hd).1,
    fun j hj => states_le hd ((iff_can _ _ _).mp hj)⟩

/-- An independently written minimum over the explicit matrix model.
The infimum of naturals agrees here with the attained least element. -/
theorem statement {a b : A} {δ : ℝ} (ab : a ≠ b) (hδ : 0 < δ) (hd : δ < 1) :
    (fun n : ℕ => ((sInf (feasible (replicate n a ++ replicate n b) δ) : ℕ) : ℝ))
      =Θ[atTop] (fun n : ℕ => (log n) ^ 2 / log (log n)) := by
  have eq (w : List A) : sInf (feasible w δ) = states w δ hd :=
    (least w hd).csInf_eq
  simp_rw [eq]
  exact two_runs_theta ab hδ hd

#print axioms row_formula
#print axioms matrix_score
#print axioms iff_can
#print axioms least
#print axioms statement
/-- The set in Gill v4, Definition 1.1. -/
def gaps (w : List A) : Set ℝ :=
  (fun v => rho M w - rho M v) '' {v | v.length = w.length ∧ v ≠ w}

theorem gap_attained [Finite A] (w : List A)
    (hr : ∃ v, List.length v = w.length ∧ v ≠ w) :
    IsLeast (gaps M w) (sInf (gaps M w)) := by
  classical
  have fin : (gaps M w).Finite :=
    ((List.finite_length_eq A w.length).subset
      (show {v | List.length v = w.length ∧ v ≠ w} ⊆ _ from fun _ hv => hv.1)).image _
  obtain ⟨v,hl,hv⟩ := hr
  have ne : (gaps M w).Nonempty := ⟨_,v,⟨hl,hv⟩,rfl⟩
  have h := fin.toFinset.isLeast_min' (by simpa using ne)
  have l : IsLeast (gaps M w) (fin.toFinset.min' (by simpa using ne)) := by
    simpa only [Set.Finite.coe_toFinset] using h
  rwa [l.csInf_eq]

def gillSet (w : List A) (δ : ℝ) : Set ℕ :=
  {j | ∃ Q : PFA A j, sInf (gaps Q w) > δ}

theorem gill_eq [Finite A] (w : List A) (δ : ℝ)
    (hr : ∃ v, List.length v = w.length ∧ v ≠ w) :
    gillSet w δ = feasible w δ := by
  ext j
  change (∃ Q : PFA A j, sInf (gaps Q w) > δ) ↔ _
  unfold feasible
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro Q
  have l := gap_attained Q w hr
  constructor
  · intro h v hl hv
    exact lt_of_lt_of_le h (l.2 (show rho Q w - rho Q v ∈ gaps Q w from ⟨v,⟨hl,hv⟩,rfl⟩))
  · intro h
    obtain ⟨v,⟨hl,hv⟩,eq⟩ := l.1
    rw [← eq]
    exact h v hl hv

theorem gill_min [Finite A] {a b : A} (ab : a ≠ b) {n : ℕ} (hn : 0 < n)
    {δ : ℝ} (hd : δ < 1) :
    IsLeast (gillSet (replicate n a ++ replicate n b) δ)
      (states (replicate n a ++ replicate n b) δ hd) := by
  have rival : replicate (n+n) b ≠ replicate n a ++ replicate n b := by
    intro eq
    cases n with
    | zero => omega
    | succ n =>
      simp only [replicate_succ, cons_append] at eq
      exact ab (List.cons.inj eq).1.symm
  rw [gill_eq _ _ ⟨replicate (n+n) b,by simp,rival⟩]
  exact least _ hd

theorem gill_theta [Finite A] {a b : A} {δ : ℝ} (ab : a ≠ b) (hδ : 0 < δ) (hd : δ < 1) :
    (fun n : ℕ => ((sInf (gillSet (replicate n a ++ replicate n b) δ) : ℕ) : ℝ))
      =Θ[atTop] (fun n : ℕ => (log n) ^ 2 / log (log n)) := by
  have h : (fun n : ℕ => ((sInf (gillSet (replicate n a ++ replicate n b) δ) : ℕ) : ℝ))
      =ᶠ[atTop] (fun n : ℕ => (states (replicate n a ++ replicate n b) δ hd : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(gill_min ab hn hd).csInf_eq]
  exact h.trans_isTheta (two_runs_theta ab hδ hd)

#check gill_theta
#print axioms gap_attained
#print axioms gill_eq
#print axioms gill_min
#print axioms gill_theta
/-- Alphabet-uniform version stated directly with the two minima of Gill v4. -/
theorem gill_uniform {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
      ∀ {Ω : Type} [Finite Ω] {x y : Ω}, x ≠ y → ∀ n : ℕ, N ≤ n →
        let k := sInf (gillSet (replicate n x ++ replicate n y) δ)
        (log n) ^ 2 / (2688 * log (log n)) ≤ (k : ℝ) ∧
          (k : ℝ) ≤ C * (log n) ^ 2 / log (log n) := by
  obtain ⟨C, hc, N, h⟩ := two_runs_uniform hδ hd
  refine ⟨C, hc, N + 1, by omega, ?_⟩
  intro Ω _ x y hxy n hn
  dsimp only
  rw [(gill_min hxy (show 0 < n by omega) hd).csInf_eq]
  exact h hxy n (by omega)

#check gill_uniform
#print axioms gill_uniform

/-- Variable gaps with both minima taken in the sense of Gill v4. -/
theorem gill_variable {δ₀ : ℝ} (hd₀ : 0 < δ₀) (hu₀ : δ₀ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Ω : Type} [Finite Ω] {x y : Ω}, x ≠ y → ∀ (n : ℕ), 0 < n →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
        let m := ((sInf (gillSet (replicate n x ++ replicate n y) δ) : ℕ) : ℝ)
        let u := (n : ℝ) * sqrt δ
        c * Gill.Variable.shape u ≤ m ∧ m ≤ C * Gill.Variable.shape u := by
  obtain ⟨c,C,hc,hC,h⟩ := Gill.Variable.two_runs_uniform hd₀ hu₀
  refine ⟨c,C,hc,hC,?_⟩
  intro Ω _ x y hxy n hn δ hδ le
  dsimp only
  rw [(gill_min hxy hn (le.trans_lt hu₀)).csInf_eq]
  exact h hxy n hn δ hδ le

#check gill_variable
#print axioms gill_variable
/-- Gill §6.2 with the matrix product and inner minimum written out. -/
noncomputable def structureFunction (j : ℕ) (w : List A) :=
  sSup (Set.range fun Q : PFA A j => sInf (gaps Q w))

theorem structure_eq (j : ℕ) (w : List A) :
    structureFunction j w = Optimal.gamma j w := by
  simp only [structureFunction, Optimal.gamma, Optimal.gap, Optimal.rivals, gaps, matrix_score]

theorem structure_max [Finite A] {a b : A} (ab : a ≠ b) (hk : 0 < k)
    {n : ℕ} (hn : 0 < n) :
    let w := replicate n a ++ replicate n b
    IsGreatest (Set.range fun Q : PFA A k => sInf (gaps Q w)) (structureFunction k w) := by
  dsimp only
  rw [structure_eq]
  have h := Optimal.gamma_greatest hk (Optimal.two_rival ab hn)
  simpa only [Optimal.gap, Optimal.rivals, gaps, matrix_score] using h

theorem structure_theta [Finite A] {a b : A} (ab : a ≠ b) (hk : 2 ≤ k) :
    (fun n : ℕ => structureFunction k (replicate n a ++ replicate n b))
      =Θ[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
  simp only [structure_eq]
  exact Optimal.two_runs_theta ab hk

#check structure_max
#check structure_theta
#print axioms structure_eq
#print axioms structure_max
#print axioms structure_theta
end GillReview

-- Display the actual types together with the dependency report.
#check Gill.Period.cycles
#check Gill.Period.approx
#check Gill.landau
#check Gill.Modular.upper
#check Gill.Growth.lcm_cutoff
#check Gill.Growth.lower
#check Gill.Growth.upper
#check Gill.states_exact
#check Gill.states_le
#check Gill.two_runs_theta
#check Chebyshev.pi_ge_of_four_le
#check Chebyshev.eventually_primeCounting_le
#check Chebyshev.psi_le_const_mul_self
#check Chebyshev.psi_eq_log_lcmUpto
