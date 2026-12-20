module

public import LeanSmallProblems.CHSH.CapCompact
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Tactic.Module

/-!
# Real qubit tensor factors for Clifford correlations

D H is the two-component realization of ℝ² ⊗ H. A real Pauli direction
acts on the new factor, while lift applies a given operator to both entries.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Spin

abbrev D (H : Type*) := WithLp 2 (H × H)
abbrev Next (E : Type*) := WithLp 2 (ℝ × E)

variable {H E : Type*}

def pair (x y : H) : D H := WithLp.toLp 2 (x, y)

@[simp] lemma fst (x y : H) : (pair x y).fst = x := rfl
@[simp] lemma snd (x y : H) : (pair x y).snd = y := rfl

lemma extD {x y : D H} (h : x.fst = y.fst) (g : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (H × H)).injective (Prod.ext h g)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma dot (x y : D H) : ⟪x, y⟫ = ⟪x.fst, y.fst⟫ + ⟪x.snd, y.snd⟫ := rfl

def lift (T : Op H) : Op (D H) where
  toFun v := pair (T v.fst) (T v.snd)
  map_add' := by intros; apply extD <;> simp
  map_smul' := by intros; apply extD <;> simp

lemma lift_apply (T : Op H) (v : D H) : lift T v = pair (T v.fst) (T v.snd) := rfl

def pauli (a b : ℝ) : Op (D H) where
  toFun v := pair (a • v.fst + b • v.snd) (b • v.fst - a • v.snd)
  map_add' := by intros; apply extD <;> simp <;> module
  map_smul' := by intros; apply extD <;> simp <;> module

lemma pauli_apply (a b : ℝ) (v : D H) :
    pauli a b v = pair (a • v.fst + b • v.snd) (b • v.fst - a • v.snd) := rfl

lemma pauli_obs {a b : ℝ} (e : a ^ 2 + b ^ 2 = 1) :
    Observable (pauli a b : Op (D H)) := by
  have sym (x y : D H) : ⟪pauli a b x, y⟫ = ⟪x, pauli a b y⟫ := by
    simp only [dot, pauli_apply, fst, snd, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    ring
  refine ⟨sym, fun x => ?_⟩
  have sq : pauli a b (pauli a b x) = x := by
    apply extD <;> simp only [pauli_apply, fst, snd]
    · calc
        _ = (a ^ 2 + b ^ 2) • x.fst := by module
        _ = x.fst := by rw [e, one_smul]
    · calc
        _ = (a ^ 2 + b ^ 2) • x.snd := by module
        _ = x.snd := by rw [e, one_smul]
  rw [sym, sq]

lemma lift_obs {T : Op H} (h : Observable T) : Observable (lift T) :=
  ⟨fun x y => congrArg₂ (· + ·) (h.symm x.fst y.fst) (h.symm x.snd y.snd),
    fun x => add_le_add (h.bound x.fst) (h.bound x.snd)⟩

lemma commute (T : Op H) (a b : ℝ) : Function.Commute (lift T) (pauli a b) := by
  intro x
  apply extD <;> simp [lift_apply, pauli_apply]

lemma lift_commute {T S : Op H} (h : Function.Commute T S) :
    Function.Commute (lift T) (lift S) :=
  fun x => extD (h x.fst) (h x.snd)

def up (A : E →ₗ[ℝ] Op H) : E →ₗ[ℝ] Op (D H) where
  toFun x := lift (A x)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply extD <;> simp [lift_apply]
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro z
    apply extD <;> simp [lift_apply]

lemma up_clifford {A : E →ₗ[ℝ] Op H} (h : Rank.Clifford A) : Rank.Clifford (up A) := by
  constructor
  · intro x v w
    exact congrArg₂ (· + ·) (h.sym x v.fst w.fst) (h.sym x v.snd w.snd)
  intro x y v
  exact extD (h.anti x y v.fst) (h.anti x y v.snd)

def extend (A : E →ₗ[ℝ] Op H) : Next E →ₗ[ℝ] Op (D H) where
  toFun x :=
    { toFun := fun v => pair (x.fst • v.fst + A x.snd v.snd) (A x.snd v.fst - x.fst • v.snd)
      map_add' := by intros; apply extD <;> simp <;> module
      map_smul' := by intros; apply extD <;> simp <;> module }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    apply extD <;> simp <;> module
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro v
    apply extD <;> simp <;> module

lemma extend_apply (A : E →ₗ[ℝ] Op H) (x : Next E) (v : D H) :
    extend A x v =
      pair (x.fst • v.fst + A x.snd v.snd) (A x.snd v.fst - x.fst • v.snd) := rfl

lemma extend_clifford {A : E →ₗ[ℝ] Op H} (h : Rank.Clifford A) :
    Rank.Clifford (extend A) := by
  constructor
  · intro x v w
    simp only [dot, extend_apply, fst, snd, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [h.sym x.snd v.snd, h.sym x.snd v.fst]
    ring
  intro x y v
  have eq : ⟪x, y⟫ = y.fst * x.fst + ⟪x.snd, y.snd⟫ := rfl
  apply extD <;>
    simp only [eq, extend_apply, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
      WithLp.smul_snd, fst, snd, map_add, map_sub, map_smul]
  · rw [eq_sub_of_add_eq (h.anti x.snd y.snd v.fst)]
    module
  · rw [eq_sub_of_add_eq (h.anti x.snd y.snd v.snd)]
    module

def scalar : ℝ →ₗ[ℝ] Op ℝ := LinearMap.lsmul ℝ ℝ

lemma scalar_clifford : Rank.Clifford scalar := by
  constructor
  · intro x v w
    change w * (x * v) = x * w * v
    ring
  intro x y v
  change x * (y * v) + y * (x * v) = 2 * (y * x) * v
  ring

abbrev Axis := Next (Next (Next ℝ))
abbrev Alice := D (D (D ℝ))
def gamma : Axis →ₗ[ℝ] Op Alice := extend (extend (extend scalar))

lemma clifford : Rank.Clifford gamma :=
  extend_clifford (extend_clifford (extend_clifford scalar_clifford))

end CHSH.Quantum.Spin
