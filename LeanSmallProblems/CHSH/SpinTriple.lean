module

public import LeanSmallProblems.CHSH.SpinClass
public import LeanSmallProblems.CHSH.Contact
public import LeanSmallProblems.CHSH.Volume

/-!
# An algebraic obstruction to the disappearance of the cubic term

Commuting with the first axis would force the alternating triple to
vanish. Taking two further Clifford anticommutators forces the last
generator to vanish. Dual test directions suffice throughout.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Tilt

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Free (e f c d : E) : Prop :=
  ∀ a b s t : ℝ, ∃ x, ⟪x, e⟫ = a ∧ ⟪x, f⟫ = b ∧ ⟪x, c⟫ = s ∧ ⟪x, d⟫ = t

variable {G : E →ₗ[ℝ] Op H}

lemma swap (g : Rank.Clifford G) {a b : E} (h : ⟪a, b⟫ = 0) (x : H) :
    G a (G b x) = -G b (G a x) := by
  have e := g.anti a b x
  rw [h, mul_zero, zero_smul] at e
  exact eq_neg_of_add_eq_zero_left e

lemma shift (g : Rank.Clifford G) {a b : E} (h : ⟪a, b⟫ = 1) (x : H) :
    G a (G b x) = (2:ℝ) • x - G b (G a x) := by
  have e := g.anti a b x
  rw [h, mul_one] at e
  exact eq_sub_of_add_eq e

lemma square (g : Rank.Clifford G) (a : E) (x : H) :
    G a (G a x) = ⟪a, a⟫ • x := by
  have h := g.anti a a x
  rw [mul_smul, ← two_smul ℝ] at h
  exact smul_right_injective H (by norm_num : (2:ℝ) ≠ 0) h

def triple (C F D : Op H) : Op H := C.comp (F.comp D) - D.comp (F.comp C)

lemma tri (C F D : Op H) (x : H) :
    triple C F D x = C (F (D x)) - D (F (C x)) := rfl

lemma skew (g : Rank.Clifford G) (c f d : E) (x y : H) :
    ⟪x, triple (G c) (G f) (G d) y⟫ = -⟪y, triple (G c) (G f) (G d) x⟫ := by
  rw [tri, tri, inner_sub_right, inner_sub_right, ← g.sym c, ← g.sym f, ← g.sym d,
    ← g.sym d x, ← g.sym f (G d x), ← g.sym c (G f (G d x))]
  rw [real_inner_comm y, real_inner_comm y]
  ring

/-- A skew operator with zero mixed matrix elements preserves both eigenspaces. -/
lemma commute (P T : Op H) (hp : ∀ x, P (P x) = x) (sym : P.IsSymmetric)
    (sk : ∀ x y, ⟪x, T y⟫ = -⟪y, T x⟫)
    (h : ∀ x y, P x = x → P y = -y → ⟪y, T x⟫ = 0) :
    ∀ x, P (T x) = T (P x) := by
  intro x
  apply ext_inner_left ℝ
  intro y
  have e (v w : H) := h (v + P v) (w - P w) (by rw [map_add, hp, add_comm])
    (by rw [map_sub, hp, neg_sub])
  have b := e x y
  have a := e y x
  simp only [map_add, inner_sub_left, inner_add_right] at a b
  rw [← sym]
  linarith only [a, b, sk x y, sk x (P y), sk (P x) y, sk (P x) (P y)]

lemma nonzero (g : Rank.Clifford G) (w : H) (hw : ⟪w, w⟫ = 1)
    {e f c d : E} (free : Free e f c d)
    (h : ∀ x, G e (triple (G c) (G f) (G d) x) = triple (G c) (G f) (G d) (G e x)) :
    False := by
  obtain ⟨u, he, hf, hc, hd⟩ := free 1 0 0 0
  let T := triple (G c) (G f) (G d)
  have anti (x) : G u (T x) = -T (G u x) := by
    simp only [T, tri, map_sub, swap g hc, swap g hf, swap g hd, map_neg]
    module
  have zero (x) : T x = 0 := by
    have eq := congrArg (G u) (h x)
    change G u (G e (T x)) = G u (T (G e x)) at eq
    rw [shift g he, anti, anti, shift g he, map_neg, map_sub, map_smul] at eq
    have com : G e (T (G u x)) = T (G e (G u x)) := h _
    rw [com] at eq
    apply smul_right_injective H (by norm_num : (4:ℝ) ≠ 0)
    linear_combination (norm := module) eq
  obtain ⟨v, _, vf, vc, vd⟩ := free 0 0 1 0
  have fd (x) : G f (G d x) = G d (G f x) := by
    have eq := congrArg (G v) (zero x)
    have e' := zero (G v x)
    simp only [T, tri, map_zero, map_sub, shift g vc, swap g vf, swap g vd,
      map_neg, map_smul] at eq e'
    apply smul_right_injective H (by norm_num : (2:ℝ) ≠ 0)
    linear_combination (norm := module) eq + e'
  obtain ⟨r, _, rf, _, rd⟩ := free 0 1 0 0
  have dz (x) : G d x = 0 := by
    have eq := congrArg (G r) (fd x)
    simp only [shift g rf, swap g rd, map_sub, map_smul, map_neg] at eq
    rw [fd] at eq
    apply smul_right_injective H (by norm_num : (4:ℝ) ≠ 0)
    linear_combination (norm := module) eq
  obtain ⟨z, _, _, _, zd⟩ := free 0 0 0 1
  have eq := g.anti z d w
  rw [dz, map_zero, dz, zero_add, zd, mul_one] at eq
  have h0 := congrArg (fun x => ⟪x, w⟫) eq
  simp only [inner_zero_left, real_inner_smul_left, hw] at h0
  norm_num at h0

end CHSH.Quantum.Tilt
