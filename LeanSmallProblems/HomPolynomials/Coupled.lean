module
public import LeanSmallProblems.HomPolynomials.Peel
public import LeanSmallProblems.HomPolynomials.Spine
public import LeanSmallProblems.HomPolynomials.Residual
public import LeanSmallProblems.HomPolynomials.PowerChart

/-! # A common coloring for the core, its exterior and additive vertex marks
The selected edges are instances. The coefficient weight can still depend
on all unselected edges and their endpoint colors. See notes/hom-coupled.md. -/

@[expose] public section
namespace HomCoupled
open Finset HomPeel

section Layer
variable {A B E I R : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq E]
  [Fintype A] [Fintype B] [Fintype I] [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
  (l : E → A) (r : E → B)

/-- Count all incidences at the declared active vertices, on both sides. -/
def load (s : Finset E) (u : Finset A) (v : Finset B) :=
  (∑ a ∈ u, deg l s a) + ∑ b ∈ v, deg r s b

omit [Fintype A] [Fintype B] [DecidableEq E] in
theorem strictLoad (s : Finset E)
    (pos : ∀ a, 0 < deg l s a) (pos' : ∀ b, 0 < deg r s b)
    {u u' : Finset A} {v v' : Finset B}
    (left : u ⊆ u') (right : v ⊆ v')
    (lo : load l r s u' v' ≤ load l r s u v) : u' = u ∧ v' = v := by
  have hl : (∑ a ∈ u, deg l s a) ≤ ∑ a ∈ u', deg l s a := sum_le_sum_of_subset left
  have hr : (∑ b ∈ v, deg r s b) ≤ ∑ b ∈ v', deg r s b := sum_le_sum_of_subset right
  unfold load at lo
  exact ⟨HomSpine.clean u u' _ left (fun a _ _ => pos a) (by omega),
    HomSpine.clean v v' _ right (fun b _ _ => pos' b) (by omega)⟩

/-- Only the true endpoints survive. M,m are global across a support,
not chosen separately for the summand under consideration. -/
theorem expose {k : ℕ} {z : I → R} (hz : ∀ d, moment z d ≠ 0 ↔ d = 0 ∨ k ≤ d)
    (s : Finset E) (pos : ∀ a, 0 < deg l s a) (pos' : ∀ b, 0 < deg r s b)
    (M m : ℕ) (hi : (core l r k s).card ≤ M) (lo : (core l r k s).card = M →
      m ≤ load l r s ((core l r k s).image l) ((core l r k s).image r))
    (w : Finset E → Finset A → Finset B → R) :
    (∑ t ∈ s.powerset with t.card = M, factor l r z t *
       ∑ u : Finset A, ∑ v : Finset B,
         if t.image l ⊆ u ∧ t.image r ⊆ v ∧ load l r s u v = m then w t u v else 0) =
      let C := core l r k s
      if C.card = M ∧ load l r s (C.image l) (C.image r) = m then
        factor l r z C * w C (C.image l) (C.image r) else 0 := by
  let C := core l r k s
  have only (t : Finset E) (ht : t ∈ s.powerset) (he : t.card = M)
      (ha : factor l r z t ≠ 0) : t = C :=
    eq_of_subset_of_card_le (greatest l r (mem_powerset.mp ht) ((keep l r hz t).mp ha))
      (he.symm ▸ hi : C.card ≤ t.card)
  by_cases h : C.card = M
  · rw [sum_eq_single_of_mem C (mem_filter.mpr ⟨mem_powerset.mpr (core_sub l r k s), h⟩)]
    · have point (u : Finset A) (v : Finset B)
          (e : C.image l ⊆ u ∧ C.image r ⊆ v ∧ load l r s u v = m) :
          u = C.image l ∧ v = C.image r :=
        strictLoad l r s pos pos' e.1 e.2.1 (e.2.2.le.trans (lo h))
      rw [sum_eq_single (C.image l)]
      · rw [sum_eq_single (C.image r)]
        · simp [C, show (core l r k s).card = M from h, mul_ite]
        · intro v _ ne
          exact ite_eq_right fun e => ne (point _ v e).2
        · simp
      · intro u _ ne
        exact sum_eq_zero fun v _ => ite_eq_right fun e => ne (point u v e).1
      · simp
    · intro t ht ne
      have p := mem_filter.mp ht
      rw [not_not.mp (mt (only t p.1 p.2) ne), zero_mul]
  · simp only [show (core l r k s).card ≠ M from h, false_and, ite_false]
    apply sum_eq_zero
    intro t ht
    obtain ⟨p,e⟩ := mem_filter.mp ht
    have van : factor l r z t = 0 := by
      by_contra a
      exact h ((only t p e a) ▸ e)
    rw [van, zero_mul]

end Layer

open Matrix
section Natural
variable {E : Type*}

/-- Ordered pairs of distinct edges are in a single permutation orbit. -/
theorem transport {a b x y : E} (ab : a ≠ b) (xy : x ≠ y) :
    ∃ σ : Equiv.Perm E, σ a = x ∧ σ b = y := by
  classical
  let τ := Equiv.swap a x
  have h : τ a = x := Equiv.swap_apply_left _ _
  have hx : x ≠ τ b := h ▸ τ.injective.ne ab
  refine ⟨τ.trans (Equiv.swap (τ b) y), ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (τ b) y (τ a) = x
  rw [h, Equiv.swap_apply_of_ne_of_ne hx xy]

/-- T on a matching may be nonlinear. Equivariance forces two orbits. -/
theorem diagonal [DecidableEq E] (W : Matrix E E ℚ)
    (symm : ∀ σ : Equiv.Perm E, ∀ i j, W (σ i) (σ j) = W i j) :
    ∃ b a : ℚ, W = b • (1 : Matrix E E ℚ) + a • vecMulVec (fun _ => 1) (fun _ => 1) := by
  have diag : ∃ d : ℚ, ∀ i, W i i = d := by
    by_cases h : Nonempty E
    · obtain ⟨x⟩ := h
      exact ⟨W x x, fun i => by simpa using symm (Equiv.swap x i) x x⟩
    · exact ⟨0, fun i => (h ⟨i⟩).elim⟩
  have off : ∃ o : ℚ, ∀ i j, i ≠ j → W i j = o := by
    by_cases h : ∃ x y : E, x ≠ y
    · obtain ⟨x,y,h⟩ := h
      refine ⟨W x y, fun i j ne => ?_⟩
      obtain ⟨σ,hx,hy⟩ := transport h ne
      simpa [hx,hy] using symm σ x y
    · exact ⟨0, fun i j ne => (h ⟨i,j,ne⟩).elim⟩
  obtain ⟨d,hd⟩ := diag
  obtain ⟨o,ho⟩ := off
  refine ⟨d-o,o,?_⟩
  ext i j
  by_cases e : i = j
  · subst j
    simp [vecMulVec_apply, hd]
  · simp [vecMulVec_apply, e, ho i j e]

/-- U and V map edge instances to their two endpoints. Every quotient of
one matching uses the same two scalars, for all choices of endpoints. -/
theorem quotients [Fintype E] (W : Matrix E E ℚ)
    (symm : ∀ σ : Equiv.Perm E, ∀ i j, W (σ i) (σ j) = W i j) :
    ∃ b a : ℚ, ∀ (L R : Type*) (U : Matrix L E ℚ) (V : Matrix R E ℚ),
      U * W * Vᵀ = b • (U * Vᵀ) +
        a • vecMulVec (U *ᵥ (fun _ => 1)) (V *ᵥ (fun _ => 1)) := by
  classical
  obtain ⟨b,a,rfl⟩ := diagonal W symm
  refine ⟨b,a,fun L R U V => ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, mul_vecMulVec,
    vecMulVec_mul, vecMul_transpose]

end Natural

section Kernel
variable {L R I J P Q : Type*} [Fintype I] [Fintype J]

/-- The first two entries are the color sums of vertex marks. -/
abbrev Table (P Q I J : Type*) := Matrix P I ℚ × Matrix Q J ℚ × Matrix P Q ℚ

def shear (b : ℚ) (Z : Matrix I J ℚ) (t : Table P Q I J) : Table P Q I J :=
  (t.1, t.2.1, b • t.2.2 + t.1 * Z * t.2.1ᵀ)

theorem undo {b : ℚ} (hb : b ≠ 0) (Z : Matrix I J ℚ) (t : Table P Q I J) :
    shear b⁻¹ ((-b⁻¹) • Z) (shear b Z t) = t := by
  rcases t with ⟨x,y,d⟩
  simp [shear, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, hb]

def project [Fintype L] [Fintype R] (U : Matrix P L ℚ) (V : Matrix Q R ℚ)
    (t : Table L R I J) : Table P Q I J :=
  (U * t.1, V * t.2.1, U * t.2.2 * Vᵀ)

theorem commute [Fintype L] [Fintype R] (b : ℚ) (Z : Matrix I J ℚ)
    (U : Matrix P L ℚ) (V : Matrix Q R ℚ) (t : Table L R I J) :
    project U V (shear b Z t) = shear b Z (project U V t) := by
  simp only [project, shear, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Equality of every signed coefficient after an invertible change of records.
The index e may include the graph, a choice of pins and the coloring. -/
theorem fiber {K E : Type*} [AddCommMonoid K] (s : Finset E) (w : E → K)
    (t : E → Table P Q I J) {b : ℚ} (hb : b ≠ 0) (Z : Matrix I J ℚ)
    [DecidableEq (Table P Q I J)] (x : Table P Q I J) :
    (∑ e ∈ s with shear b Z (t e) = shear b Z x, w e) =
      ∑ e ∈ s with t e = x, w e := by
  have inj : Function.Injective (shear (P := P) (Q := Q) b Z) :=
    Function.LeftInverse.injective (fun t => undo hb Z t)
  simp only [inj.eq_iff]

theorem kernel {K E : Type*} [AddCommMonoid K] (s : Finset E) (w : E → K)
    (t : E → Table P Q I J) {b : ℚ} (hb : b ≠ 0) (Z : Matrix I J ℚ)
    [DecidableEq (Table P Q I J)] :
    (∀ y, (∑ e ∈ s with shear b Z (t e) = y, w e) = 0) ↔
      ∀ x, (∑ e ∈ s with t e = x, w e) = 0 := by
  refine ⟨fun h x => (fiber s w t hb Z x).symm.trans (h _),fun h y => ?_⟩
  by_cases hit : ∃ x, shear b Z x = y
  · obtain ⟨x,rfl⟩ := hit
    exact (fiber s w t hb Z x).trans (h x)
  · have none (e : E) : shear b Z (t e) ≠ y := fun he => hit ⟨t e,he⟩
    simp [none]

end Kernel

open Polynomial HomPowerChart

/-- v e comprises precisely the vertices of positive incidence to the selected
pins. The other vertices contribute a constant absorbed in w e. Extracting
degree N simultaneously enforces coverage and gives a unit mark per vertex,
independently in each color. -/
theorem covered {E V I : Type*} [Finite I] {n N : ℕ}
    (s : Finset E) (v : E → Finset V) (col : E → V → I)
    (idx : E → V → Fin n) (w : E → ℝ)
    (van : ∀ z : I → Vec n, (∑ e ∈ s, w e * ∏ j ∈ v e,
      moments (fun i => i.val + 1) (z (col e j)) (idx e j)) = 0)
    (y : I → ℝ) :
    (∑ e ∈ s with (v e).card = N, w e * ∏ j ∈ v e, y (col e j)) = 0 := by
  classical
  let F := fun f : I → Vec n => ∑ e ∈ s, w e * ∏ j ∈ v e, f (col e j) (idx e j)
  have line (f : I → Vec n) (i : I) (a b : Vec n) :
      ∃ p : ℝ[X], ∀ t : ℝ, p.eval t = F (Function.update f i (a + t • b)) := by
    let g (k : I) (l : Fin n) : ℝ[X] :=
      if k = i then C (a l) + X * C (b l) else C (f k l)
    refine ⟨∑ e ∈ s, C (w e) * ∏ j ∈ v e, g (col e j) (idx e j),fun t => ?_⟩
    have atPoint (k : I) (l : Fin n) : (g k l).eval t =
        Function.update f i (a + t • b) k l := by
      by_cases h : k = i
      · subst k
        simp only [g, ite_true, eval_add, eval_C, eval_mul, eval_X, Function.update_self,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm t (b l)]
      · simp [g,h]
    simp only [F, eval_finsetSum, eval_mul, eval_C, eval_prod, atPoint]
  let p : ℝ[X] := ∑ e ∈ s, C (w e * ∏ j ∈ v e, y (col e j)) * X ^ (v e).card
  have zero : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine Set.infinite_univ.mono fun t _ => ?_
    change p.eval t = 0
    have h := simultaneous (d := fun i : Fin n => i.val + 1)
      (fun _ _ eq => Fin.ext (Nat.add_right_cancel eq)) (fun i => Nat.succ_pos _)
      F line van (fun k _ => y k * t)
    simpa only [F, prod_mul_distrib, prod_const, ← mul_assoc,
      p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using h
  have eq := congrArg (fun q : ℝ[X] => q.coeff N) zero
  simpa only [p, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, sum_filter, @eq_comm _ N] using eq

/-- A complement after the extra unit mark is recovered. -/
theorem complement {L R P Q : Type*} [Fintype L] [Fintype R] (U : Matrix P L ℚ)
    (V : Matrix Q R ℚ) (D : Matrix L R ℚ) :
    U * (vecMulVec (fun _ => 1) (fun _ => 1) - D) * Vᵀ =
      vecMulVec (U *ᵥ (fun _ => 1)) (V *ᵥ (fun _ => 1)) - U * D * Vᵀ := by
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- The two different nonnegative integer levels dominate the original
simple graph or its bipartite complement. -/
theorem twoLevels (a b : ℕ) (ne : a ≠ b) :
    (∀ x : Bool, (if x then 1 else 0 : ℕ) ≤ if x then b else a) ∨
    (∀ x : Bool, (if x then 0 else 1 : ℕ) ≤ if x then b else a) := by
  rcases lt_or_gt_of_ne ne with h | h
  · left; intro x; split <;> omega
  · right; intro x; split <;> omega

end HomCoupled
