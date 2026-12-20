module

public import LeanSmallProblems.CHSH.SharedPairBalls

/-! # Row-dependent tolerances for a product of vector balls -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Pairs
open Parity
open scoped RealInnerProductSpace

variable {I J Y E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Robust (M : Menu I J Y) (r s δ ε : I → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :=
  ∀ X Z : I → E, (∀ i, ‖X i‖ ≤ r i) → (∀ i, ‖Z i‖ ≤ s i) →
    ∃ P ∈ Physical (E := E) (Y := Y) {M.k}, ∀ i x, ‖x‖ = 1 →
      Parity.dist (target (fun _ => X i) (M.s i) x) (P (M.s i) x) ≤ δ i ∧
      Parity.dist (target (fun _ => Z i) (M.t i) x) (P (M.t i) x) ≤ ε i

def leftOver (r δ : I → ℝ) (i : I) := r i - 2 * δ i

lemma score {x z v w : E} {q : ℝ} (h : Window x z q)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (orth : ⟪v, w⟫ = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ax : a ≤ ⟪v, x⟫) (bz : b ≤ ⟪w, z⟫) :
    a ^ 2 + b ^ 2 ≤ 1 := by
  let d := Real.sqrt (a ^ 2 + b ^ 2)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have eq : d ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have e : ⟪a • v,b • w⟫ = 0 := by simp [real_inner_smul_left,real_inner_smul_right,orth]
  have p : ‖a • v + b • w‖ = d := by
    apply (sq_eq_sq₀ (norm_nonneg _) hd).mp
    simp [norm_add_sq_real,e,norm_smul,Real.norm_eq_abs,hv,hw,eq]
  have m : ‖a • v - b • w‖ = d := by
    apply (sq_eq_sq₀ (norm_nonneg _) hd).mp
    simp [norm_sub_sq_real,e,norm_smul,Real.norm_eq_abs,hv,hw,eq]
  have f := (le_abs_self _).trans (abs_real_inner_le_norm (a • v + b • w) (x+z))
  have g := (le_abs_self _).trans (abs_real_inner_le_norm (a • v - b • w) (x-z))
  rw [p] at f
  rw [m] at g
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,
    real_inner_smul_left] at f g
  have t : d ^ 2 ≤ d := by nlinarith [h.1,h.2]
  nlinarith

lemma small {x : E} {r δ : ℝ} (h : ‖x‖ ≤ r) (hd : 0 ≤ δ) (hr : 0 ≤ r - 2 * δ) :
    ∃ y : E, ‖y‖ ≤ r - 2 * δ ∧ ‖x-y‖ ≤ 2 * δ := by
  obtain ⟨v,hv,ev⟩ := Energy.rescale ((norm_nonneg x).trans h) zero_le_one
    (show ‖x‖ ≤ r * 1 by simpa)
  refine ⟨(r-2 * δ) • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hv
  · rw [← ev,← sub_smul,show r-(r-2 * δ) = 2 * δ by ring,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 2 * δ)]
    exact mul_le_of_le_one_right (by positivity) hv

variable {M : Menu I J Y} {r s δ ε : I → ℝ} [FiniteDimensional ℝ E] [Nonempty Y]

omit [FiniteDimensional ℝ E] [Nonempty Y] in
theorem shrink (hd : ∀ i, 0 ≤ δ i) (he : ∀ i, 0 ≤ ε i)
    (hr : ∀ i, 0 ≤ leftOver r δ i) (hs : ∀ i, 0 ≤ leftOver s ε i)
    (h : Balls M (leftOver r δ) (leftOver s ε) E) : Robust M r s δ ε E := by
  intro X Z hx hz
  choose U hu eu using fun i => small (hx i) (hd i) (hr i)
  choose V hv ev using fun i => small (hz i) (he i) (hs i)
  obtain ⟨P,hp,g⟩ := h U V hu hv
  refine ⟨P,hp,?_⟩
  intro i x hnx
  rw [(g i x hnx).1,(g i x hnx).2,target_dist,target_dist]
  have a := abs_real_inner_le_norm x (X i - U i)
  have b := abs_real_inner_le_norm x (Z i - V i)
  rw [hnx,one_mul] at a b
  constructor <;> linarith [eu i,ev i]

theorem recover (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (h : Robust M r s δ ε E) (v w : I → E) (hv : ∀ i, ‖v i‖ = 1) (hw : ∀ i, ‖w i‖ = 1) :
    ∃ (q : I → ℝ) (U V : I → E), q ∈ Code M ∧ ∀ i, Window (U i) (V i) (q i) ∧
      leftOver r δ i ≤ ⟪v i,U i⟫ ∧ leftOver s ε i ≤ ⟪w i,V i⟫ := by
  obtain ⟨P,hp,p⟩ := h (fun i => r i • v i) (fun i => s i • w i)
    (fun i => by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hr i),hv])
    (fun i => by simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hs i),hw])
  rw [physical_eq] at hp
  obtain ⟨W,hW,e⟩ := Parity.extract hp
  obtain ⟨q,hq,win⟩ := necessary (M := M) (X := W ∘ M.s) (Z := W ∘ M.t)
    ⟨W,hW,fun _ => ⟨rfl,rfl⟩⟩
  refine ⟨q,W ∘ M.s,W ∘ M.t,hq,?_⟩
  intro i
  have a := (moment_dist _ _).trans (mul_le_mul_of_nonneg_left (p i _ (hv i)).1
    (by norm_num : (0:ℝ) ≤ 2))
  have b := (moment_dist _ _).trans (mul_le_mul_of_nonneg_left (p i _ (hw i)).2
    (by norm_num : (0:ℝ) ≤ 2))
  rw [target_moment,e,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at a
  rw [target_moment,e,real_inner_smul_right,real_inner_self_eq_norm_sq,hw,one_pow,mul_one] at b
  refine ⟨win i,?_⟩
  simp only [Function.comp_apply,leftOver]
  constructor <;> linarith [(abs_le.mp a).2,(abs_le.mp b).2]

theorem collinear (r0 : ∀ i, 0 ≤ r i) (s0 : ∀ i, 0 ≤ s i)
    {v : E} (hv : ‖v‖ = 1) (h : Robust M r s δ ε E) :
    Corners M (leftOver r δ) (leftOver s ε) := by
  intro z
  let V := fun i => if z i then v else -v
  have g (i) : ‖V i‖ = 1 := by unfold V; split <;> simp [hv]
  obtain ⟨q,U,W,hq,p⟩ := recover r0 s0 h (fun _ => v) V (fun _ => hv) g
  refine ⟨q,hq,?_⟩
  intro i
  obtain ⟨win,a,b⟩ := p i
  split
  · rename_i f
    have l := (le_abs_self _).trans (abs_real_inner_le_norm v (U i + W i))
    rw [hv,one_mul,inner_add_right] at l
    simp [V,f] at b
    linarith [win.1]
  · rename_i f
    have l := (le_abs_self _).trans (abs_real_inner_le_norm v (U i - W i))
    rw [hv,one_mul,inner_sub_right] at l
    simp [V,f] at b
    linarith [win.2]

theorem regular_iff [Finite I] (hd : ∀ i, 0 ≤ δ i) (he : ∀ i, 0 ≤ ε i)
    (hr : ∀ i, 0 ≤ leftOver r δ i) (hs : ∀ i, 0 ≤ leftOver s ε i)
    {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (orth : ⟪v, w⟫ = 0) :
    Robust M r s δ ε E ↔ Corners M (leftOver r δ) (leftOver s ε) ∧
      ∀ i, leftOver r δ i ^ 2 + leftOver s ε i ^ 2 ≤ 1 := by
  refine ⟨?_,fun h => shrink hd he hr hs (balls_of_corners h.1 h.2)⟩
  intro h
  have r0 (i) : 0 ≤ r i := by have a := hr i; unfold leftOver at a; linarith [hd i]
  have s0 (i) : 0 ≤ s i := by have a := hs i; unfold leftOver at a; linarith [he i]
  constructor
  · exact collinear r0 s0 hv h
  · obtain ⟨q,U,W,hq,p⟩ := recover r0 s0 h (fun _ => v) (fun _ => w) (fun _ => hv) (fun _ => hw)
    intro i
    exact score (p i).1 hv hw orth (hr i) (hs i) (p i).2.1 (p i).2.2

end CHSH.Quantum.Shared.Pairs
