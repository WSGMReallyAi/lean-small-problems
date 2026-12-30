module

public import MovingPlaceLocal
public import MovingPlaceSum
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! Global lower bound for the selected log-Jacobian term.
The error is deliberately summed over all ordered root pairs (including
the zero diagonal) instead of unordered pairs; this is still O_d(log B)
and avoids any ordering requirement on a root family. -/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Arith

open Filter Finset Function
variable {K : Type} [Field K] [NumberField K]

private noncomputable def Hlog (v : Place K) (x : K) := Real.log (max 1 (v.abv x))

private lemma Hlog_nonneg (v : Place K) (x : K) : 0 ≤ Hlog v x :=
  Real.log_nonneg (le_max_left _ _)

private lemma eventually_Hlog_zero (x : K) :
    ∀ᶠ v : Place K in cofinite, Hlog v x = 0 :=
  (Place.eventually_le_one x).mono fun v hv => by simp [Hlog, max_eq_left hv]

private lemma height_sum_on (S : Finset (Place K)) (x : K)
    (hs : ∀ v ∉ S, Hlog v x = 0) :
    ∑ v ∈ S, v.weight * Hlog v x = height x := by
  classical
  rw [height_eq_weighted_log_max]
  symm
  apply finsum_eq_sum_of_support_subset
  intro v hv
  by_contra h
  exact hv (by change v.weight * Hlog v x = 0; rw [hs v h, mul_zero])

theorem Place.weighted_log_triangleFactor :
    (∑ᶠ v : Place K, v.weight * Real.log v.triangleFactor) = Real.log 2 := by
  classical
  let f : Option Nat.Primes → ℝ := fun b => if b = none then Real.log 2 else 0
  have hf : HasFiniteSupport f := (Set.finite_singleton none).subset fun b hb => by
    by_contra h
    have hn : b ≠ none := by simpa using h
    exact hb (by change f b = 0; simp [f, hn])
  have he : (fun v : Place K => v.weight * Real.log v.triangleFactor) =
      fun v => v.weight * f v.base := by
    funext v
    by_cases hv : v.IsInf
    · have hv' : v.base = none := hv
      rw [Place.triangleFactor, if_pos hv]
      simp [f, hv']
    · have hv' : v.base ≠ none := hv
      rw [Place.triangleFactor, if_neg hv]
      simp [f, hv']
  rw [he, Place.weighted_base K hf, finsum_eq_single _ none]
  · simp [f]
  · intro b hb
    simp [f, hb]

theorem moving_global_height_lower {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (beta : I → K) (x : K) (hdist : Function.Injective beta) (hx : ∀ j, x ≠ beta j)
    (sel : Place K → I)
    (hsel : ∀ (v : Place K) j, v.abv (x-beta (sel v)) ≤ v.abv (x-beta j)) :
    ((Fintype.card I - 1 : ℕ) : ℝ) * height x ≤
      (∑ᶠ v : Place K, v.weight * Real.log (v.abv ((x-beta (sel v))⁻¹))) +
        2 * ((Fintype.card I - 1 : ℕ) : ℝ) * Real.log 2 +
        (∑ j, height (beta j)) + ∑ j, ∑ l, height (beta l-beta j) := by
  classical
  let n : ℝ := ((Fintype.card I - 1 : ℕ) : ℝ)
  let c (v : Place K) := Real.log v.triangleFactor
  let T (v : Place K) (j : I) := Real.log (v.abv (x-beta j))
  let B (v : Place K) (j : I) := Hlog v (beta j)
  let D (v : Place K) (j l : I) := Hlog v ((beta l-beta j)⁻¹)
  have hlocal (v : Place K) :
      n * Hlog v x ≤ (∑ j ∈ univ.erase (sel v), T v j) + 2*n*c v +
        (∑ j, B v j) + ∑ j, ∑ l, D v j l := by
    let A := Finset.univ.erase (sel v)
    have hn : (A.card : ℝ) = n := by simp [A, n, Finset.card_erase_of_mem]
    have hsum : (∑ j ∈ A, Hlog v x) ≤
        ∑ j ∈ A, (2*c v + T v j + B v j + D v j (sel v)) := by
      refine Finset.sum_le_sum (fun j hj => ?_)
      have hne : j ≠ sel v := (Finset.mem_erase.mp hj).1
      have hd : beta (sel v) ≠ beta j := fun h => hne (hdist h).symm
      have h := v.moving_root_log x (beta j) (beta (sel v)) (hx j) hd (hsel v j)
      simpa only [Hlog, T, B, D, c, map_inv₀] using h
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hn] at hsum
    have hb : ∑ j ∈ A, B v j ≤ ∑ j, B v j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => Hlog_nonneg _ _)
    have hd : ∑ j ∈ A, D v j (sel v) ≤ ∑ j, ∑ l, D v j l := by
      calc
        _ ≤ ∑ j ∈ A, ∑ l, D v j l := Finset.sum_le_sum fun j _ =>
          Finset.single_le_sum (fun l _ => Hlog_nonneg _ _) (Finset.mem_univ (sel v))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => Finset.sum_nonneg fun l _ => Hlog_nonneg _ _)
    change n * Hlog v x ≤ (∑ j ∈ A, T v j) + 2*n*c v + _ + _
    linarith
  let Good (v : Place K) : Prop := Hlog v x = 0 ∧ c v = 0 ∧
    (∀ j, T v j = 0) ∧ (∀ j, B v j = 0) ∧ (∀ j l, D v j l = 0)
  have hc : ∀ᶠ v : Place K in cofinite, c v = 0 := by
    filter_upwards [Place.eventually_not_isInf (K := K)] with v hv
    simp [c, Place.triangleFactor, hv]
  have hT : ∀ᶠ v : Place K in cofinite, ∀ j, T v j = 0 :=
    eventually_all.mpr fun j => Place.eventually_log (x-beta j)
  have hB : ∀ᶠ v : Place K in cofinite, ∀ j, B v j = 0 :=
    eventually_all.mpr fun j => eventually_Hlog_zero (beta j)
  have hD : ∀ᶠ v : Place K in cofinite, ∀ j l, D v j l = 0 :=
    eventually_all.mpr fun j => eventually_all.mpr fun l =>
      eventually_Hlog_zero ((beta l-beta j)⁻¹)
  have hg : ∀ᶠ v : Place K in cofinite, Good v := by
    filter_upwards [eventually_Hlog_zero x, hc, hT, hB, hD] with v hx hc ht hb hd
    exact ⟨hx,hc,ht,hb,hd⟩
  let S : Finset (Place K) := (eventually_cofinite.mp hg).toFinset
  have hout (v : Place K) (hv : v ∉ S) : Good v := by
    by_contra h
    exact hv ((Set.Finite.mem_toFinset _).mpr h)
  have hxS := height_sum_on S x (fun v hv => (hout v hv).1)
  have hcS : ∑ v ∈ S, v.weight * c v = Real.log 2 := by
    rw [← Place.weighted_log_triangleFactor (K := K)]
    symm
    apply finsum_eq_sum_of_support_subset
    intro v hv
    by_contra h
    exact hv (by change v.weight * c v = 0; rw [(hout v h).2.1,mul_zero])
  have htS : ∑ v ∈ S, v.weight * (∑ j ∈ univ.erase (sel v), T v j) =
      ∑ᶠ v : Place K, v.weight * Real.log (v.abv ((x-beta (sel v))⁻¹)) := by
    rw [moving_selected_product_formula (fun j => x-beta j) sel]
    symm
    apply finsum_eq_sum_of_support_subset
    intro v hv
    by_contra h
    exact hv (by change v.weight * (∑ j ∈ univ.erase (sel v), T v j) = 0
                 simp [(hout v h).2.2.1])
  have hbS : ∑ v ∈ S, v.weight * (∑ j, B v j) = ∑ j, height (beta j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ =>
      height_sum_on S (beta j) (fun v hv => (hout v hv).2.2.2.1 j)
  have hdS : ∑ v ∈ S, v.weight * (∑ j, ∑ l, D v j l) =
      ∑ j, ∑ l, height (beta l-beta j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ =>
      (height_sum_on S ((beta l-beta j)⁻¹) (fun v hv => (hout v hv).2.2.2.2 j l)).trans
        (height_inv _)
  have hh := Finset.sum_le_sum (s := S) (fun v _ =>
    mul_le_mul_of_nonneg_left (hlocal v) (v.weight_pos.le))
  simp only [mul_add, Finset.sum_add_distrib] at hh
  have hxn : ∑ v ∈ S, v.weight * (n * Hlog v x) = n * height x := by
    rw [← hxS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hcn : ∑ v ∈ S, v.weight * (2*n*c v) = 2*n*Real.log 2 := by
    rw [← hcS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hxn,htS,hcn,hbS,hdS] at hh
  exact hh

#print axioms Place.weighted_log_triangleFactor
#print axioms moving_global_height_lower

end OAI.NumberTheory.Transcendence.Arith
