module

public import LeanSmallProblems.HomPolynomials.Sieve
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset

/-! # Exact row thresholds for squarefree moment relations

Fixing some of the samples translates the variables. Two successive
homogeneous pieces restore the degree constraints. No extra symbols
or repeated factors occur. See notes/hom-cover.md. -/

@[expose] public section
namespace HomSlice
open Finset Polynomial
variable {I K A : Type*} [Field K]

def form (s : Finset (Finset I)) (c : Finset I → K) (x : I → K) : K :=
  ∑ u ∈ s, c u * ∏ j ∈ u, x j

theorem translate (D : Finset I) (c : Finset I → K) (b : I → K) :
    ∃ d : Finset I → K, ∀ x, form D.powerset c (x + b) = form D.powerset d x := by
  classical
  let a (u v : Finset I) := if v ⊆ u then c u * ∏ j ∈ u \ v, b j else 0
  refine ⟨fun v => ∑ u ∈ D.powerset, a u v, fun x => ?_⟩
  have step (u) (hu : u ∈ D.powerset) :
      c u * ∏ j ∈ u, (x + b) j = ∑ v ∈ D.powerset, a u v * ∏ j ∈ v, x j := by
    simp only [Pi.add_apply,prod_add x b, mul_sum]
    rw [← sum_subset (powerset_mono.mpr (mem_powerset.mp hu)) (fun v _ h => ?_)]
    · refine sum_congr rfl fun v hv => ?_
      rw [show a u v = _ from ite_eq_left (mem_powerset.mp hv)]
      ring
    · simp [a,show ¬ v ⊆ u from mt mem_powerset.mpr h]
  unfold form
  rw [sum_congr rfl step,sum_comm]
  simp only [sum_mul]

def First (X : List A → I → K) (q : ℕ) (s : Finset (Finset I)) (c : Finset I → K) :=
  (∀ l, List.length l < q → form s c (X l) = 0) ∧
  ∃ l, List.length l = q ∧ form s c (X l) ≠ 0

theorem lower (D : Finset I) (X : List A → I → K)
    (add : ∀ l r, X (l ++ r) = X l + X r)
    {q n : ℕ} (le : q ≤ n) {c : Finset I → K} (h : First X n D.powerset c) :
    ∃ d, First X q D.powerset d := by
  obtain ⟨van,l,len,nz⟩ := h
  obtain ⟨d,tr⟩ := translate D c (X (l.drop q))
  refine ⟨d,fun r hr => ?_,l.take q, by simp [len,le],?_⟩
  · rw [← tr,← add]
    exact van _ (by rw [List.length_append,List.length_drop,len]; omega)
  · rwa [← tr,← add,List.take_append_drop]

variable [Infinite K]

theorem piece (X : List A → I → K) (w : I → ℕ)
    (scale : ∀ (l : List A) (t : K), ∃ r : List A, r.length = l.length ∧
      ∀ i, X r i = X l i * t ^ w i)
    {q : ℕ} {s : Finset (Finset I)} {c : Finset I → K} (h : First X q s c) :
    ∃ m : ℕ, First X q (s.filter fun u => ∑ i ∈ u, w i = m) c := by
  let W := fun u : Finset I => ∑ i ∈ u, w i
  obtain ⟨van,l,len,nz⟩ := h
  have hn : ∃ m ∈ s.image W, form (s.filter (fun u => W u = m)) c (X l) ≠ 0 := by
    by_contra! no
    apply nz
    unfold form
    rw [← sum_fiberwise_of_maps_to (g := W) (fun _ hu => mem_image_of_mem W hu)]
    exact sum_eq_zero no
  obtain ⟨m,_,hit⟩ := hn
  refine ⟨m, fun r hr => ?_, l,len,hit⟩
  let p : K[X] := ∑ u ∈ s, C (c u * ∏ i ∈ u, X r i) * Polynomial.X ^ W u
  have z : p = 0 := by
    refine Polynomial.funext fun t => ?_
    obtain ⟨v,hv,e⟩ := scale r t
    rw [eval_zero,← van v (hv.trans_lt hr)]
    simp only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,form,e,
      prod_mul_distrib,prod_pow_eq_pow_sum,W,mul_assoc]
  have eq := congrArg (fun g : K[X] => g.coeff m) z
  simpa only [p, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, form,
    sum_filter, @eq_comm _ m, W] using eq

theorem exactSlice (D : Finset I) (X : List A → I → K) (w : I → ℕ)
    (add : ∀ l r, X (l ++ r) = X l + X r)
    (scale : ∀ (l : List A) (t : K), ∃ r : List A, r.length = l.length ∧
      ∀ i, X r i = X l i * t)
    (weight : ∀ (l : List A) (t : K), ∃ r : List A, r.length = l.length ∧
      ∀ i, X r i = X l i * t ^ w i)
    {q n : ℕ} (le : q ≤ n) {c : Finset I → K} (h : First X n D.powerset c) :
    ∃ d k m, First X q ((D.powerset.filter fun u => u.card = k).filter
      fun u => ∑ i ∈ u, w i = m) d := by
  obtain ⟨d,hd⟩ := lower D X add le h
  obtain ⟨k,hk⟩ := piece X (fun _ => 1) (by simpa using scale) hd
  simp only [sum_const,smul_eq_mul,mul_one] at hk
  obtain ⟨m,hm⟩ := piece X w weight hk
  exact ⟨d,k,m,hm⟩

def moments (l : List (K × K)) (j : ℕ) : K :=
  (l.map fun xy => xy.1 * xy.2 ^ j).sum

theorem exactMoments (D : Finset ℕ) {q n : ℕ} (le : q ≤ n)
    {c : Finset ℕ → K} (h : First moments n D.powerset c) :
    ∃ d k m, First moments q ((D.powerset.filter fun u => u.card = k).filter
      fun u => ∑ i ∈ u, i = m) (d : Finset ℕ → K) := by
  refine exactSlice D moments id ?_ ?_ ?_ le h
  · intros
    funext i
    simp [moments]
  · intro l t
    refine ⟨l.map fun z => (z.1 * t,z.2),List.length_map _,?_⟩
    intro j
    induction l with
    | nil => simp [moments]
    | cons a l ih =>
      simp only [moments,List.map_cons,List.sum_cons,add_mul] at ih ⊢
      rw [ih]
      ring
  · intro l t
    refine ⟨l.map fun z => (z.1,z.2 * t),List.length_map _,?_⟩
    intro j
    induction l with
    | nil => simp [moments]
    | cons a l ih =>
      simp only [moments,List.map_cons,List.sum_cons,add_mul,id] at ih ⊢
      rw [ih]
      ring

end HomSlice
