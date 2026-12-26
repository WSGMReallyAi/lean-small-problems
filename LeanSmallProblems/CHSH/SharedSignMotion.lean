module
public import LeanSmallProblems.CHSH.SharedSignScale
public import LeanSmallProblems.CHSH.SharedSignTransfer

/-! # A common approximant for both families of letter tests -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignQuantum

open scoped RealInnerProductSpace
variable {H I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Event

def reflection (A : Event H) : H →ₗ[ℝ] H := (2 : ℝ) • A.op - LinearMap.id

theorem reflection_apply (A : Event H) (v : H) :
    A.reflection v = (2 : ℝ) • A.op v - v := rfl

theorem reflection_norm (A : Event H) (v : H) : ‖A.reflection v‖ ≤ ‖v‖ :=
  le_of_sq_le_sq (A.reflect v).le (norm_nonneg v)

theorem from_neg {A : Event H} {T : H →ₗ[ℝ] H}
    (h : ∀ v, T (A.neg.op v) = A.neg.op (T v)) (x : H) : T (A.op x) = A.op (T x) := by
  have ht := h x
  rw [neg_apply, map_sub, neg_apply] at ht
  exact sub_right_inj.mp ht

theorem reflection_comm (A B : Event H) (h : ∀ v, A.op (B.op v) = B.op (A.op v)) (x : H) :
    A.reflection (B.op x) = B.op (A.reflection x) := by
  rw [reflection_apply, reflection_apply, map_sub, map_smul, h]

end Event

variable [Fintype I] [Fintype J]
namespace Pair
variable (A : Pair I J H)

def motion : Motion H where
  f := A.a.first.op + A.a.group.op - LinearMap.id
  g := A.a.first.op - A.a.group.op
  adjF x y := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, Event.adj]
  adjG x y := by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, Event.adj]
  anti x := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
      map_sub, Event.sq]
    abel
  energy x y := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, Event.sq, Event.adj]
    ring

theorem respects {T : H →ₗ[ℝ] H} (h : ∀ v, T (A.a.first.op v) = A.a.first.op (T v))
    (k : ∀ v, T (A.a.group.op v) = A.a.group.op (T v)) : A.motion.Respects T := by
  constructor <;> intro x <;>
    simp only [motion, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply, map_sub,
      map_add, h, k]

theorem respects_a (i : I) : A.motion.Respects (A.a.click i).op :=
  A.respects (A.a.commFirst i) fun x => A.a.commGroup x i

theorem respects_b (i : J) : A.motion.Respects (A.b.click i).op := by
  apply A.respects
  · apply Event.from_neg
    rw [← A.otherFirst]
    exact A.b.commFirst i
  · apply Event.from_neg
    rw [← A.otherGroup]
    exact fun x => A.b.commGroup x i

/-- A single binary test on the spectator. -/
def central (C : Event H) : Prop :=
  (∀ v, C.op (A.a.first.op v) = A.a.first.op (C.op v)) ∧
  (∀ v, C.op (A.a.group.op v) = A.a.group.op (C.op v))

theorem respects_c {C : Event H} (h : A.central C) : A.motion.Respects C.reflection :=
  A.respects (C.reflection_comm A.a.first h.1) (C.reflection_comm A.a.group h.2)

theorem read_transfer (x : H) (hx : ‖x‖ ^ 2 = 1) (C : Event H) (h : A.central C)
    {u : ℝ} (hb : ∀ n, ⟪A.motion.walk n 0 x, A.diff x⟫ ≤ u) :
    A.read x C ≤ u :=
  A.motion.transfer x hx C.reflection (A.respects_c h) C.reflection_norm hb

theorem score_identity (x : H) {K : H →ₗ[ℝ] H} (hk : ∀ u w, ⟪K u, w⟫ = ⟪u, K w⟫) :
    ⟪K x, A.diff x⟫ = ⟪A.a.group.op x, K (A.a.first.op x)⟫ -
      ⟪A.b.group.op x, K (A.b.first.op x)⟫ := by
  rw [diff, A.otherGroup, A.otherFirst, Event.neg_apply, Event.neg_apply, map_sub,
    inner_sub_left, inner_sub_right, inner_add_right, inner_sub_right,
    inner_sub_right, hk x (A.a.first.op x), real_inner_comm (A.a.group.op x) (K x),
    real_inner_comm x (K x)]
  ring

end Pair

end CHSH.Quantum.Shared.SignQuantum
