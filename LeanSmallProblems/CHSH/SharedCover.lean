module
public import LeanSmallProblems.CHSH.SharedEnergy
public import LeanSmallProblems.CHSH.SharedNoise

/-! # Fixed-cost mixtures and simultaneous hitting of linear tests

There is one slot per allowed vector atom. In a slot one fixes the owner and
spectator sign functions. The contractive response can vary across tests.
The conclusion recovers a single distribution and response family.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Cover
open Parity Set
open scoped Pointwise

variable {A I J Y E : Type*} [Fintype A] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Signs (A J Y : Type*) := A → J → Y → Bool
abbrev Resp (A Y E : Type*) := A → Y → E

def Weights (A : Type*) [Fintype A] : Set (A → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

lemma weights_convex : Convex ℝ (Weights A) := by
  rintro p ⟨hp,ep⟩ q ⟨hq,eq⟩ a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hp i)) (mul_nonneg hb (hq i))
  · simp [Finset.sum_add_distrib,← Finset.mul_sum,ep,eq,hab]

lemma weights_compact : IsCompact (Weights A) := by
  have eq : Weights A = Icc 0 (1 : A → ℝ) ∩ {p | ∑ i, p i = 1} := by
    ext p
    constructor
    · rintro ⟨hp,ep⟩
      refine ⟨⟨hp,fun i => ?_⟩,ep⟩
      exact (Finset.single_le_sum (f := p) (fun i _ => hp i) (Finset.mem_univ i)).trans_eq ep
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [eq]
  exact isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)

def Unit (u : Resp A Y E) := ∀ a y, ‖u a y‖ ≤ 1

variable (s : I → J → Y) (k : A → J) (d : Signs A J Y)

def entry (a : A) (v : Y → E) : I → E := fun i => atom (k a) (d a) v (s i)

def mix (p : A → ℝ) (u : Resp A Y E) : I → E :=
  ∑ a, p a • entry s k d a (u a)

def Single : Set (I → E) :=
  {X | ∃ a v, (∀ y, ‖v y‖ ≤ 1) ∧ X = entry s k d a v}

def Hull : Set (I → E) :=
  {X | ∃ p ∈ Weights A, ∃ u : Resp A Y E, Unit u ∧ X = mix s k d p u}

def Errors (δ : I → ℝ) : Set (I → E) := {R | ∀ i, ‖R i‖ ≤ 2 * δ i}

def Fits (X : I → E) (δ : I → ℝ) : Prop :=
  ∃ W ∈ Hull s k d, ∀ i, ‖X i - W i‖ ≤ 2 * δ i

/-- Each functional may use its own slot, its own response and its own error. -/
def Hits (X : I → E) (δ : I → ℝ) : Prop :=
  ∀ f : (I → E) →L[ℝ] ℝ, ∃ a v, (∀ y, ‖v y‖ ≤ 1) ∧
    ∃ R ∈ Errors δ, f X ≤ f (entry s k d a v + R)

omit [Fintype A] in
lemma linear (a : A) (v w : Y → E) (b c : ℝ) :
    entry s k d a (b • v + c • w) =
    b • entry s k d a v + c • entry s k d a w := by
  funext i
  simp only [entry,atom,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ b,smul_comm _ c]

lemma hull_convex : Convex ℝ (Hull (E := E) s k d) := by
  rintro _ ⟨p,hp,u,hu,rfl⟩ _ ⟨q,hq,v,hv,rfl⟩ b c hb hc hbc
  let r := b • p + c • q
  have hr : r ∈ Weights A := weights_convex hp hq hb hc hbc
  have bound (a : A) (y : Y) :
      ‖(b*p a) • u a y + (c*q a) • v a y‖ ≤ r a * 1 := by
    have x := mul_nonneg hb (hp.1 a)
    have z := mul_nonneg hc (hq.1 a)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg x,abs_of_nonneg z]
    rw [show r a = b*p a+c*q a by rfl,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu a y) x)
      (mul_le_mul_of_nonneg_left (hv a y) z)
  choose w hw ew using fun a y => Energy.rescale (hr.1 a) zero_le_one (bound a y)
  refine ⟨r,hr,w,hw,?_⟩
  simp only [mix,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  funext i
  simp only [entry,atom,Pi.add_apply,Pi.smul_apply]
  rw [smul_comm (r a),ew,smul_add]
  simp only [smul_smul]
  congr 2 <;> ring

theorem hull_eq : Hull (E := E) s k d = convexHull ℝ (Single s k d) := by
  classical
  apply Set.Subset.antisymm
  · rintro _ ⟨p,hp,u,hu,rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun a _ => hp.1 a) hp.2
      (fun a _ => subset_convexHull ℝ _ ⟨a,u a,hu a,rfl⟩)
  · refine convexHull_min ?_ (hull_convex s k d)
    rintro _ ⟨a,v,hv,rfl⟩
    refine ⟨fun j => if a = j then 1 else 0,⟨fun i => by dsimp; split <;> norm_num,by simp⟩,
      fun _ => v,fun _ => hv,?_⟩
    simp [mix,ite_smul]

variable [FiniteDimensional ℝ E]

omit [Fintype A] in
lemma unit_compact : IsCompact {u : Resp A Y E | Unit u} := by
  have h := isCompact_pi_infinite (fun _ : A => isCompact_pi_infinite
    (fun _ : Y => isCompact_closedBall (0 : E) 1))
  simpa only [Metric.mem_closedBall,dist_zero_right,Set.mem_ofPred_eq,Unit] using h

lemma hull_compact : IsCompact (Hull (E := E) s k d) := by
  let g := fun p : (A → ℝ) × Resp A Y E => mix s k d p.1 p.2
  have eq : Hull s k d = g '' (Weights A ×ˢ {u | Unit u}) := by
    ext X
    constructor
    · rintro ⟨p,hp,u,hu,rfl⟩
      exact ⟨(p,u),⟨hp,hu⟩,rfl⟩
    · rintro ⟨⟨p,u⟩,⟨hp,hu⟩,rfl⟩
      exact ⟨p,hp,u,hu,rfl⟩
  rw [eq]
  refine ((weights_compact).prod unit_compact).image ?_
  unfold g mix entry atom
  fun_prop

lemma errors_compact (δ : I → ℝ) : IsCompact (Errors (E := E) δ) := by
  simpa only [Metric.mem_closedBall,dist_zero_right,Errors] using
    isCompact_pi_infinite (fun i : I => isCompact_closedBall (0 : E) (2 * δ i))

omit [FiniteDimensional ℝ E] in
lemma errors_convex (δ : I → ℝ) : Convex ℝ (Errors (E := E) δ) := by
  intro x hx y hy a b ha hb hab i
  have p := convex_closedBall (0 : E) (2 * δ i)
  simpa using p (x := x i) (y := y i) (by simpa using hx i) (by simpa using hy i) ha hb hab

variable {s k d} {X : I → E} {δ : I → ℝ}

omit [FiniteDimensional ℝ E] in
theorem hits_of_fits (h : Fits s k d X δ) : Hits s k d X δ := by
  obtain ⟨W,hW,e⟩ := h
  intro f
  let R := X - W
  have eR : R ∈ Errors δ := e
  rw [hull_eq] at hW
  by_contra bad
  have hlt : f W < f X - f R := by
    refine convexHull_min (t := {v | f v < f X - f R}) ?_
      (convex_halfSpace_lt f.toLinearMap.isLinear _) hW
    rintro _ ⟨a,v,hv,rfl⟩
    change f _ < _
    by_contra! g
    exact bad ⟨a,v,hv,R,eR,by rw [map_add]; linarith⟩
  unfold R at hlt
  rw [map_sub] at hlt
  linarith

theorem fits_iff_hits : Fits s k d X δ ↔ Hits s k d X δ := by
  refine ⟨hits_of_fits,fun h => ?_⟩
  suffices X ∈ (Hull s k d + Errors δ : Set (I → E)) by
    obtain ⟨W,hW,R,eR,rfl⟩ := this
    exact ⟨W,hW,fun i => by simpa using eR i⟩
  by_contra bad
  obtain ⟨f,b,hb,hf⟩ := geometric_hahn_banach_closed_point
    ((hull_convex s k d).add (errors_convex δ))
    ((hull_compact s k d).add (errors_compact δ)).isClosed bad
  obtain ⟨a,v,hv,R,hR,hit⟩ := h f
  have he : entry s k d a v ∈ Hull s k d := by
    rw [hull_eq]
    exact subset_convexHull ℝ _ ⟨a,v,hv,rfl⟩
  exact (hb _ ⟨_,he,R,hR,rfl⟩).not_ge (hf.le.trans hit)

end CHSH.Quantum.Shared.Cover
