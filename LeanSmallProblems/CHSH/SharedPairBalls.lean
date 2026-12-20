module

public import LeanSmallProblems.CHSH.SharedPairs

/-! # From a global collinear test and local orthogonal tests to all vector targets -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Pairs
open Finset
open scoped RealInnerProductSpace

variable {I J Y E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma combine {x y l u : ℝ} (hl : l ≤ x) (hu : y ≤ u) (h : l ≤ u) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ l ≤ a*x+b*y ∧ a*x+b*y ≤ u := by
  by_cases e : x ≤ u
  · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by simpa,by simpa⟩
  by_cases f : l ≤ y
  · exact ⟨0,1,le_rfl,by norm_num,by norm_num,by simpa,by simpa⟩
  have d : 0 < x-y := by linarith
  refine ⟨(l-y)/(x-y),(x-l)/(x-y),div_nonneg (by linarith) d.le,
    div_nonneg (by linarith) d.le,?_,?_⟩
  · field_simp; ring
  · have eq : (l-y)/(x-y)*x+(x-l)/(x-y)*y = l := by field_simp; ring
    rw [eq]
    exact ⟨le_rfl,h⟩

/-- A convex set meeting each outward orthant meets the entire box. -/
theorem box_hit (s : Finset I) {A : Set (I → ℝ)} (ca : Convex ℝ A) {l u : I → ℝ}
    (h : ∀ i, l i ≤ u i)
    (hp : ∀ z : I → Bool, ∃ q ∈ A, ∀ i ∈ s, if z i then l i ≤ q i else q i ≤ u i) :
    ∃ q ∈ A, ∀ i ∈ s, l i ≤ q i ∧ q i ≤ u i := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    obtain ⟨q,hq,_⟩ := hp (fun _ => true)
    exact ⟨q,hq,by simp⟩
  | @insert i s hi ih =>
    let B := {q ∈ A | l i ≤ q i ∧ q i ≤ u i}
    have cb : Convex ℝ B := by
      rintro x ⟨hx,px,tx⟩ y ⟨hy,py,ty⟩ a b ha hb hab
      refine ⟨ca hx hy ha hb hab,?_⟩
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      constructor <;> nlinarith [congrArg (fun t => t * l i) hab, congrArg (fun t => t * u i) hab]
    suffices e : ∀ z : I → Bool, ∃ q ∈ B, ∀ j ∈ s,
        if z j then l j ≤ q j else q j ≤ u j by
      obtain ⟨q,⟨hq,pi⟩,g⟩ := ih cb e
      refine ⟨q,hq,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|t
      · exact pi
      · exact g _ t
    intro z
    obtain ⟨x,hx,px⟩ := hp (Function.update z i true)
    obtain ⟨y,hy,py⟩ := hp (Function.update z i false)
    have lx : l i ≤ x i := by simpa using px i (mem_insert_self _ _)
    have uy : y i ≤ u i := by simpa using py i (mem_insert_self _ _)
    obtain ⟨a,b,ha,hb,hab,c⟩ := combine lx uy (h i)
    refine ⟨_,⟨ca hx hy ha hb hab,c⟩,?_⟩
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    have X := px j (mem_insert_of_mem hj)
    have Y' := py j (mem_insert_of_mem hj)
    simp only [Function.update_of_ne ne,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at X Y' ⊢
    split_ifs at X Y' ⊢ <;>
      nlinarith [congrArg (fun t => t * l j) hab, congrArg (fun t => t * u j) hab]

def Corners (M : Menu I J Y) (r s : I → ℝ) :=
  ∀ z : I → Bool, ∃ q ∈ Code M, ∀ i,
    if z i then r i + s i - 1 ≤ q i else q i ≤ 1 - (r i + s i)

def Balls (M : Menu I J Y) (r s : I → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :=
  ∀ X Z : I → E, (∀ i, ‖X i‖ ≤ r i) → (∀ i, ‖Z i‖ ≤ s i) → Full M X Z

variable {M : Menu I J Y} {r s : I → ℝ}
  [FiniteDimensional ℝ E] [Nonempty Y]

omit [FiniteDimensional ℝ E] in
lemma sum_bound {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b)
    (h : a ^ 2 + b ^ 2 ≤ 1) : ‖x+y‖ + ‖x-y‖ ≤ 2 := by
  nlinarith [parallelogram_law_with_norm ℝ x y, sq_nonneg (‖x+y‖-‖x-y‖),
    norm_nonneg x,norm_nonneg y,norm_nonneg (x+y),norm_nonneg (x-y)]

theorem balls_of_corners [Finite I] (h : Corners M r s)
    (localBound : ∀ i, r i ^ 2 + s i ^ 2 ≤ 1) : Balls M r s E := by
  let := Fintype.ofFinite I
  intro X Z hx hz
  let l := fun i => ‖X i + Z i‖ - 1
  let u := fun i => 1 - ‖X i - Z i‖
  have le : ∀ i, l i ≤ u i := by
    intro i; unfold l u; linarith [sum_bound (hx i) (hz i) (localBound i)]
  apply full_iff.mpr
  have g : ∀ z : I → Bool, ∃ q ∈ Code M, ∀ i ∈ (univ : Finset I),
      if z i then l i ≤ q i else q i ≤ u i := by
    intro z
    obtain ⟨q,hq,p⟩ := h z
    refine ⟨q,hq,?_⟩
    intro i _
    have a := p i
    unfold l u
    split_ifs at a ⊢ <;> linarith [norm_add_le (X i) (Z i),norm_sub_le (X i) (Z i),hx i,hz i]
  obtain ⟨q,hq,e⟩ := box_hit univ (convex_convexHull ℝ _) le g
  refine ⟨q,hq,?_⟩
  intro i
  have a := e i (mem_univ i)
  unfold l u at a
  constructor <;> linarith

theorem two_tests (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (orth : ⟪v, w⟫ = 0)
    (h : Balls M r s E) : Corners M r s ∧ ∀ i, r i ^ 2 + s i ^ 2 ≤ 1 := by
  let X := fun i => r i • v
  have hx (i) : ‖X i‖ = r i := by simp [X,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr i),hv]
  have hn (i) : ‖s i • v‖ = s i := by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hv]
  constructor
  · intro z
    let Z := fun i => if z i then s i • v else -(s i • v)
    have hz (i) : ‖Z i‖ ≤ s i := by unfold Z; split <;> simp [hn]
    obtain ⟨q,hq,p⟩ := full_iff.mp (h X Z (fun i => (hx i).le) hz)
    refine ⟨q,hq,?_⟩
    intro i
    have a : ‖X i + s i • v‖ = r i + s i := by
      rw [show X i = r i • v by rfl,← add_smul,norm_smul,hv,Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (hr i) (hs i)),mul_one]
    have b := p i
    split
    · rename_i e; have t := b.1; simp only [Z,e,ite_true,a] at t; linarith
    · rename_i e; have t := b.2; simp [Z,e,a] at t; linarith
  · let Z := fun i => s i • w
    have hz (i) : ‖Z i‖ = s i := by simp [Z,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hw]
    obtain ⟨q,hq,p⟩ := full_iff.mp (h X Z (fun i => (hx i).le) (fun i => (hz i).le))
    intro i
    have e : ⟪X i,Z i⟫ = 0 := by simp [X,Z,real_inner_smul_left,real_inner_smul_right,orth]
    have a := norm_add_sq_real (X i) (Z i)
    have b := norm_sub_sq_real (X i) (Z i)
    rw [hx,hz,e] at a b
    rcases le_total (q i) 0 with hq'|hq'
    · nlinarith [(p i).1,norm_nonneg (X i + Z i)]
    · nlinarith [(p i).2,norm_nonneg (X i - Z i)]

theorem balls_iff [Finite I] (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (orth : ⟪v, w⟫ = 0) :
    Balls M r s E ↔ Corners M r s ∧ ∀ i, r i ^ 2 + s i ^ 2 ≤ 1 :=
  ⟨two_tests hr hs hv hw orth,fun h => balls_of_corners h.1 h.2⟩

end CHSH.Quantum.Shared.Pairs
