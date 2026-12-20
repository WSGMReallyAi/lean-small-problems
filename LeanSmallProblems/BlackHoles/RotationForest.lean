module
public import LeanSmallProblems.BlackHoles.RotationBalance

/-! # A graded language for weighted coupling contractions -/
@[expose] public section
noncomputable section
namespace RotationForest

inductive Expr where
  | unit
  | join (u v : Expr)
  | avg (u : Expr)
  | edge (u : Expr)

def degree : Expr → ℕ
  | .unit => 0
  | .join u v => degree u + degree v
  | .avg u => degree u
  | .edge u => degree u + 1

abbrev Row (A : Type) := A → ℝ

structure Model (A : Type) where
  I : Type
  fin : Fintype I
  p : I → ℝ
  row : I → Row A
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

attribute [instance] Model.fin

variable {A : Type}
def mean (m : Model A) (f : Row A → ℝ) := ∑ i, m.p i * f (m.row i)

def dot [Fintype A] (x y : Row A) := ∑ j, x j * y j

def eval [Fintype A] (m : Model A) : Expr → Row A → ℝ
  | .unit => fun _ => 1
  | .join u v => fun x => eval m u x * eval m v x
  | .avg u => fun _ => mean m (eval m u)
  | .edge u => fun x => mean m (fun y => dot x y * eval m u y)

/-- Polynomial functions of a single coupling row, with an upper degree bound. -/
inductive Poly : ℕ → (Row A → ℝ) → Prop where
  | const (r : ℝ) : Poly 0 (fun _ => r)
  | coord (j : A) : Poly 1 (fun x => x j)
  | add {n f g} : Poly n f → Poly n g → Poly n (fun x => f x + g x)
  | mul {n k f g} : Poly n f → Poly k g → Poly (n + k) (fun x => f x * g x)
  | raise {n k f} : n ≤ k → Poly n f → Poly k f

theorem poly_sum {J : Type} (s : Finset J) {n : ℕ} (f : J → Row A → ℝ)
    (h : ∀ j, Poly n (f j)) : Poly n (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Poly.raise (Nat.zero_le n) (Poly.const (A := A) 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact Poly.add (h a) ih

variable [Fintype A]

theorem dot_poly (y : Row A) : Poly 1 (fun x => dot x y) :=
  poly_sum Finset.univ (fun j x => x j * y j) fun j => (Poly.coord j).mul (Poly.const (y j))

theorem eval_poly (m : Model A) (u : Expr) : Poly (degree u) (eval m u) := by
  induction u with
  | unit => exact Poly.const 1
  | join u v hu hv => exact hu.mul hv
  | avg u _ => exact Poly.raise (Nat.zero_le _) (Poly.const _)
  | edge u _ =>
    apply Poly.raise (show 1 ≤ degree u + 1 by omega)
    exact poly_sum Finset.univ
      (fun i x => m.p i * (dot x (m.row i) * eval m u (m.row i))) fun i =>
      (Poly.const _).mul ((dot_poly _).mul (Poly.const _))

omit [Fintype A] in
def Match (m s : Model A) (n : ℕ) :=
  ∀ k ≤ n, ∀ f, Poly k f → mean m f = mean s f

theorem transfer {m s : Model A} {n : ℕ} (h : Match m s n) (u : Expr)
    (hu : degree u ≤ n) : eval m u = eval s u := by
  induction u with
  | unit => rfl
  | join u v iu iv =>
    simp only [degree] at hu
    rw [eval, eval, iu (by omega), iv (by omega)]
  | avg u ih =>
    rw [eval, eval, h _ hu _ (eval_poly m u), ih hu]
  | edge u ih =>
    simp only [degree] at hu
    funext x
    rw [eval, eval, ih (by omega)]
    apply h (1 + degree u) (by omega)
    have hp : Poly 1 (fun y => dot x y) :=
      poly_sum Finset.univ (fun j y => x j * y j) fun j =>
        (Poly.const _).mul (Poly.coord j)
    exact hp.mul (eval_poly s u)

theorem moment {m s : Model A} {n : ℕ} (h : Match m s n) (u : Expr) (hu : degree u ≤ n) :
    mean m (eval m u) = mean s (eval s u) := by
  rw [h _ hu _ (eval_poly m u), transfer h u hu]

def Rows (m : Model A) (r : ℝ) :=
  ∀ i, ∑ j, m.p j * |dot (m.row i) (m.row j)| ≤ r

omit [Fintype A] in
theorem mean_bound (m : Model A) {B : ℝ} {f : Row A → ℝ}
    (h : ∀ i, |f (m.row i)| ≤ B) : |mean m f| ≤ B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, m.p i * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (m.pos i)]
      exact mul_le_mul_of_nonneg_left (h i) (m.pos i)
    _ = B := by rw [← Finset.sum_mul, m.total, one_mul]

theorem bound {m : Model A} {r : ℝ} (hr : 0 ≤ r) (h : Rows m r) (u : Expr) (i : m.I) :
    |eval m u (m.row i)| ≤ r ^ degree u := by
  induction u generalizing i with
  | unit => simp [eval, degree]
  | join u v iu iv =>
    rw [eval, degree, abs_mul, pow_add]
    exact mul_le_mul (iu i) (iv i) (abs_nonneg _) (pow_nonneg hr _)
  | avg u ih => exact mean_bound m ih
  | edge u ih =>
    rw [eval, degree, pow_succ, mul_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr (degree u)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul, abs_of_nonneg (m.pos j), abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih j) (mul_nonneg (m.pos j) (abs_nonneg _))

end RotationForest
