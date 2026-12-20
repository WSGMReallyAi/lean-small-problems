module
public import LeanSmallProblems.CHSH.SharedNoise

/-! # Uniform approximation on a full Cartesian menu

A finite seed gives totally bounded families of slices in every coordinate,
including coordinates that sometimes belong to the active partner. Conversely,
finite tests and these intrinsic slice conditions suffice for uniform approximation.
-/

@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Slices
open Parity

variable {J Y E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Membership bits encode a finite partition. -/
def Agree (F : Finset (Set Y)) (x y : Y) := ∀ U ∈ F, x ∈ U ↔ y ∈ U

/-- Each coordinate admits a finite partition of arbitrarily small slice diameter. -/
def SmallSlices (X : Table J Y E) :=
  ∀ j : J, ∀ ε : ℝ, 0 < ε → ∃ F : Finset (Set Y), ∀ s t : J → Y,
    (∀ l, l ≠ j → s l = t l) → Agree F (s j) (t j) → ‖X s - X t‖ ≤ ε

/-- A common finite alphabet of inputs for all receivers contains every finite menu. -/
def FiniteAt (D : Set J) (X : Table J Y E) (δ : ℝ) :=
  ∀ A : Finset Y, ∃ W ∈ K (E := E) (Y := ↥A) D, ∀ s : J → ↥A,
    ‖X (fun j => s j) - W s‖ ≤ 2*δ

/-- This tests the infimal uniform error. Attainment is a separate question. -/
def UniformAt (D : Set J) (X : Table J Y E) (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ P ∈ Physical D, ∀ s x, ‖x‖ = 1 →
    Parity.dist (target X s x) (P s x) ≤ δ + ε

variable {X W : Table J Y E} {D : Set J}

lemma pullback {Z : Type*} (h : W ∈ K D) (r : J → Z → Y) :
    (fun s => W (fun j => r j (s j))) ∈ K D := by
  refine convexHull_min (t := {U : Table J Y E | (fun s => U (fun j => r j (s j))) ∈ K D})
    ?_ ?_ h
  · rintro _ ⟨k,hk,d,u,hu,rfl⟩
    exact subset_convexHull ℝ _ ⟨k,hk,fun j y => d j (r j y),fun y => u (r k y),
      fun _ => hu _,rfl⟩
  · intro U hU V hV a b ha hb hab
    exact convex_convexHull ℝ _ hU hV ha hb hab

omit [Fintype J] [DecidableEq J] in
lemma mix {V : Table J Y E} (h : SmallSlices W) (g : SmallSlices V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    SmallSlices (a • W + b • V) := by
  classical
  intro j ε hε
  obtain ⟨F,p⟩ := h j ε hε
  obtain ⟨G,q⟩ := g j ε hε
  refine ⟨F ∪ G,fun s t st e => ?_⟩
  have x := p s t st (fun U hU => e U (Finset.mem_union_left _ hU))
  have y := q s t st (fun U hU => e U (Finset.mem_union_right _ hU))
  simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left x ha)
    (mul_le_mul_of_nonneg_left y hb)).trans (by rw [← add_mul,hab,one_mul])

lemma net [FiniteDimensional ℝ E] {u : Y → E} (hu : ∀ y, ‖u y‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Set Y), ∀ y z, Agree F y z → ‖u y - u z‖ ≤ ε := by
  classical
  obtain ⟨S,_,fin,cov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : E) 1).totallyBounded (ε/2) (by positivity)
  let U := fun w => u ⁻¹' Metric.ball w (ε/2)
  refine ⟨fin.toFinset.image U,fun y z eq => ?_⟩
  have hy : u y ∈ Metric.closedBall (0 : E) 1 := by simpa using hu y
  obtain ⟨w,hw,hwy⟩ := Set.mem_iUnion₂.mp (cov hy)
  have hwz : u z ∈ Metric.ball w (ε/2) :=
    (eq (U w) (Finset.mem_image.mpr ⟨w,fin.mem_toFinset.mpr hw,rfl⟩)).mp hwy
  rw [Metric.mem_ball] at hwy hwz
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (u y) (u z) w]

theorem small_of_mem [FiniteDimensional ℝ E] (h : W ∈ K D) : SmallSlices W := by
  classical
  refine convexHull_min (t := {U : Table J Y E | SmallSlices U}) ?_
    (fun _ hU _ hV _ _ ha hb hab => mix hU hV ha hb hab) h
  rintro _ ⟨k,_,d,u,hu,rfl⟩ j ε hε
  obtain ⟨F,p⟩ := net hu hε
  let U := {y | d j y = true}
  refine ⟨insert U F,fun s t st e => ?_⟩
  have eq : d j (s j) = d j (t j) :=
    Bool.eq_iff_iff.mpr (e U (Finset.mem_insert_self _ _))
  have eb : base k d s = base k d t := by
    funext l
    by_cases hl : l = j
    · subst l; simp [base,eq]
    · simp [base,st l hl]
  rw [atom,atom,eb,← smul_sub,norm_smul,Real.norm_eq_abs,chi_abs,one_mul]
  by_cases hk : k = j
  · subst k
    exact p _ _ (fun A ha => e A (Finset.mem_insert_of_mem ha))
  · rw [st k hk,sub_self,norm_zero]
    exact hε.le

omit [InnerProductSpace ℝ E] in
lemma triangle {x y z w : E} :
    ‖x - y‖ ≤ ‖x - z‖ + ‖z - w‖ + ‖y - w‖ := by
  simp only [← dist_eq_norm]
  exact (dist_triangle_right _ _ w).trans (add_le_add (dist_triangle x z w) le_rfl)

variable [Nonempty Y]

omit [Fintype J] [DecidableEq J] [InnerProductSpace ℝ E] in
lemma representatives (p : SmallSlices X) {η : ℝ} (hη : 0 < η) (j : J) :
    ∃ r : Y → Y, (Set.range r).Finite ∧ ∀ s t : J → Y,
      (∀ l, l ≠ j → s l = t l) → t j = r (s j) → ‖X s - X t‖ ≤ η := by
  classical
  obtain ⟨F,hF⟩ := p j η hη
  let code := fun y : Y => fun A : ↥F => decide (y ∈ A.val)
  let r := fun y => Function.invFun code (code y)
  refine ⟨r,(Set.finite_range (Function.invFun code)).subset ?_,?_⟩
  · rintro _ ⟨y,rfl⟩
    exact ⟨code y,rfl⟩
  · intro s t e et
    refine hF s t e (fun A hA => ?_)
    have q : code (r (s j)) = code (s j) := Function.invFun_eq ⟨s j,rfl⟩
    rw [et]
    simpa [code] using congrFun q.symm ⟨A,hA⟩

omit [InnerProductSpace ℝ E] [Fintype J] [DecidableEq J] in
lemma grid [Finite J] (p : SmallSlices X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset Y) (r : J → Y → ↥A), ∀ s, ‖X s - X (fun j => (r j (s j)).val)‖ ≤ ε := by
  classical
  let := Fintype.ofFinite J
  let η := ε / (Fintype.card J + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  choose r hr g using representatives p hη
  let f := Set.finite_iUnion hr
  refine ⟨f.toFinset,fun j y => ⟨r j y,f.mem_toFinset.mpr
    (Set.mem_iUnion.mpr ⟨j,Set.mem_range_self y⟩)⟩,fun s => ?_⟩
  let z := fun (B : Finset J) (j : J) => if j ∈ B then r j (s j) else s j
  have bound (B : Finset J) : ‖X s - X (z B)‖ ≤ B.card * η := by
    induction B using Finset.induction_on with
    | empty => simp [z]
    | @insert j B hj ih =>
      have step : ‖X (z B) - X (z (insert j B))‖ ≤ η := by
        apply g j
        · intro l hl
          simp [z,hl]
        · simp [z,hj]
      rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (X (z B)) _).trans (add_le_add ih step)
  have he : (Fintype.card J : ℝ) * η ≤ ε := by
    unfold η
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  simpa [z] using (bound Finset.univ).trans he

variable [FiniteDimensional ℝ E] {δ : ℝ}

theorem of_finite (hδ : 0 ≤ δ) (p : SmallSlices X) (q : FiniteAt D X δ) :
    UniformAt D X δ := by
  intro ε hε
  obtain ⟨A,r,hr⟩ := grid p (show 0 < 2*ε by positivity)
  obtain ⟨W,hW,h⟩ := q A
  apply (physical_fits_iff (by positivity : 0 ≤ δ + ε)).mpr
  refine ⟨_,pullback hW r,fun s => ?_⟩
  have hs := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (hr s) (h (fun j => r j (s j))))
  exact hs.trans (by linarith)

theorem finite_of_uniform (hδ : 0 ≤ δ) (h : UniformAt D X δ) : FiniteAt D X δ := by
  classical
  intro A
  let T : Table J (↥A) E := fun s => X (fun j => s j)
  have app (ε : ℝ) (hε : 0 < ε) :
      ∃ W ∈ K D, ‖T - W‖ ≤ 2*(δ+ε) := by
    obtain ⟨U,hU,e⟩ := (physical_fits_iff (by positivity : 0 ≤ δ+ε)).mp (h ε hε)
    refine ⟨_,pullback hU (fun _ y => y.val),?_⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*(δ+ε))).mpr
      (fun s => e (fun j => (s j).val))
  obtain ⟨U,hU,_⟩ := app 1 one_pos
  obtain ⟨W,hW,m⟩ := (Noise.compact_K D).exists_isMinOn ⟨U,hU⟩
    (show ContinuousOn (fun V => ‖T - V‖) _ by fun_prop)
  have b : ‖T - W‖ ≤ 2*δ := by
    by_contra! bad
    obtain ⟨V,hV,e⟩ := app ((‖T - W‖ - 2*δ)/4) (by linarith)
    have u : ‖T - W‖ ≤ ‖T - V‖ := m hV
    linarith
  exact ⟨W,hW,(pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*δ)).mp b⟩

theorem infimum_iff (p : SmallSlices X) (hδ : 0 ≤ δ) :
    UniformAt D X δ ↔ FiniteAt D X δ :=
  ⟨finite_of_uniform hδ,of_finite hδ p⟩

theorem uniform_iff :
    UniformAt D X 0 ↔ FiniteAt D X 0 ∧ SmallSlices X := by
  refine ⟨fun h => ⟨finite_of_uniform le_rfl h,?_⟩,fun ⟨q,p⟩ => of_finite le_rfl p q⟩
  intro j ε hε
  obtain ⟨W,hW,r⟩ := (physical_fits_iff (by positivity : 0 ≤ 0 + ε/8)).mp
    (h (ε/8) (by positivity))
  obtain ⟨F,p⟩ := small_of_mem hW j (ε/2) (by positivity)
  refine ⟨F,fun s t st e => ?_⟩
  exact (triangle (x := X s) (y := X t) (z := W s) (w := W t)).trans
    (by linarith [r s,r t,p s t st e])

end CHSH.Quantum.Shared.Slices
