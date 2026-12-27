module
public import LeanSmallProblems.HomPolynomials.AvoidDegree
public import LeanSmallProblems.HomPolynomials.PinGrid

/-! # Root-of-unity filters on designated colours only

For each positive target load, the lowest possible power of the
perturbation forces all but at most one vertex into the divisible part.
Only these remaining vertices enter the positive-grid budget.
-/

@[expose] public section
noncomputable section
namespace HomRigidPin
open Finset Polynomial HomAvoid
variable {K : Type*} [Field K] {ζ : K} {p : ℕ}
variable {I : Type*} [Fintype I]

def cost (p : ℕ) (d : I → ℕ) : ℕ := ∑ i, order p (d i)

def extra (p : ℕ) (d : I → ℕ) : ℕ := #{i | p ∣ d i}

theorem order_load (p : ℕ) (d : I → ℕ) : order p (∑ i, d i) ≤ cost p d := by
  by_cases h : p ∣ ∑ i, d i
  · simp [order, h]
  have ex : ∃ i, ¬ p ∣ d i := by
    by_contra! e
    exact h (dvd_sum fun i _ => e i)
  obtain ⟨i, hi⟩ := ex
  have b := single_le_sum (f := fun j => order p (d j))
    (fun j _ => Nat.zero_le _) (mem_univ i)
  simpa [order, hi, h, cost] using b

theorem split_count (p : ℕ) (d : I → ℕ) :
    Fintype.card I = cost p d + extra p d := by
  unfold cost extra order
  have h : #{i | p ∣ d i} = ∑ i, if p ∣ d i then 1 else 0 := by
    simp
  rw [h, ← sum_add_distrib]
  conv => lhs; rw [← card_univ, ← Nat.mul_one (#(univ : Finset I)), ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i _ => by by_cases e : p ∣ d i <;> simp [e]

def block (ζ : K) (p : ℕ) (d : I → ℕ) : K[X] :=
  ∏ i, ∑ j : Fin p, (factor ζ 1 j.val) ^ d i

theorem low (root : IsPrimitiveRoot ζ p) (hp : 0 < p) (d : I → ℕ)
    {m : ℕ} (lt : m < cost p d) : (block ζ p d).coeff m = 0 := by
  choose g form _ using fun i => primary root hp (d i) 1
  unfold cost at lt
  unfold block
  simp_rw [form]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, coeff_X_pow_mul', ite_eq_right (not_le.mpr lt)]

theorem capacity (root : IsPrimitiveRoot ζ p) (hp : 0 < p) (d : I → ℕ)
    (survives : (block ζ p d).coeff (order p (∑ i, d i)) ≠ 0) :
    cost p d = order p (∑ i, d i) ∧ Fintype.card I - 1 ≤ extra p d := by
  have e := le_antisymm (le_of_not_gt (fun h => survives (low root hp d h))) (order_load p d)
  refine ⟨e, ?_⟩
  rw [split_count p d, e]
  unfold order
  split <;> omega

theorem one_point [CharZero K] (root : IsPrimitiveRoot ζ p) (hp : 0 < p)
    (m : ℕ) (pos : 0 < m) :
    (block ζ p (fun _ : Unit => m)).coeff (order p m) ≠ 0 := by
  obtain ⟨f,hf,c⟩ := primary root hp m 1
  simp only [block, Fintype.prod_unique, hf, coeff_X_pow_mul', le_refl, ↓reduceIte,
    Nat.sub_self]
  change constantCoeff f ≠ 0
  rw [c]
  by_cases h : p ∣ m
  · simp [leading, h, hp.ne']
  · simp [leading, h, pos.ne']

theorem joint {S : Type*} [Fintype S] (root : IsPrimitiveRoot ζ p) (hp : 0 < p)
    {V : S → Type*} [∀ i, Fintype (V i)] (d : ∀ i, V i → ℕ)
    (m : S → ℕ) (loads : ∀ i, ∑ j, d i j = m i)
    (keep : (∏ i, (block ζ p (d i)).coeff (order p (m i))) ≠ 0) :
    (∑ i, Fintype.card (V i)) = (∑ i, order p (m i)) + ∑ i, extra p (d i) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := prod_ne_zero_iff.mp keep i hi
  rw [← loads i] at h ⊢
  rw [split_count p (d i), (capacity root hp _ h).1]

/-- A weighted cost bound at every supported exponent suffices.
Each coordinate may use a different block size. -/
theorem weighted_grid [CharZero K] (w : I → ℕ) (B : ℕ)
    (P : MvPolynomial I K) (nz : P ≠ 0)
    (bound : ∀ a ∈ P.support, ∑ i, w i * (1 + a i) ≤ B) :
    ∃ x : I → ℕ, (∀ i, 1 ≤ x i) ∧ (∑ i, w i * x i) ≤ B ∧
      MvPolynomial.eval (fun i => (x i : K)) P ≠ 0 := by
  obtain ⟨a,ha,top⟩ := exists_mem_eq_sup P.support (MvPolynomial.support_nonempty.mpr nz)
    (fun m => m.degree)
  obtain ⟨x,hx,val⟩ := HomGrid.rectangle P a (MvPolynomial.mem_support_iff.mp ha)
    top (fun _ => 1)
  exact ⟨x,fun i => (hx i).1,
    (sum_le_sum fun i _ => Nat.mul_le_mul_left (w i) (hx i).2).trans (bound a ha), val⟩

end HomRigidPin
