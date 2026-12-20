module
public import LeanSmallProblems.BlackHoles.RotationForestSeries

/-! # Only two averaged contractions can occur at fourth order in the coupling -/
@[expose] public section
noncomputable section
namespace RotationQuarticForest
open RotationForest RotationForestSeries RotationSeries

variable {A : Type} [Fintype A]

def c (m : Model A) := eval m (.edge .unit)
def b (m : Model A) := mean m (c m)
def q (m : Model A) := mean m (fun x => c m x ^ 2)

omit [Fintype A] in
theorem constant (m : Model A) (r : ℝ) : mean m (fun _ => r) = r := by
  rw [mean, ← Finset.sum_mul, m.total, one_mul]

theorem move_edge (m : Model A) (w : Expr) :
    mean m (eval m (.edge w)) = mean m (fun x => c m x * eval m w x) := by
  simp only [c, eval, mean, Finset.mul_sum, Finset.sum_mul, mul_one]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : dot (m.row j) (m.row i) = dot (m.row i) (m.row j) := by
    unfold dot
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  ring

theorem empty (m : Model A) (w : Expr) (h : degree w = 0) : eval m w = fun _ => 1 := by
  induction w with
  | unit => rfl
  | avg u ih => rw [eval, ih h, constant]
  | join u v hu hv =>
    simp only [degree] at h
    rw [eval, hu (by omega), hv (by omega)]
    simp
  | edge => simp [degree] at h

theorem first (w : Expr) (h : degree w = 1) :
    (∀ m : Model A, eval m w = c m) ∨ (∀ m : Model A, eval m w = fun _ => b m) := by
  induction w with
  | unit => simp [degree] at h
  | avg u ih =>
    right
    intro m
    rw [eval]
    rcases ih h with H | H
    · rw [H]; rfl
    · rw [H, constant]
  | join u v hu hv =>
    simp only [degree] at h
    by_cases he : degree u = 0
    · simpa only [eval, fun m : Model A => empty m u he, one_mul] using hv (by omega)
    · have hz : degree v = 0 := by omega
      simpa only [eval, fun m : Model A => empty m v hz, mul_one] using hu (by omega)
  | edge u _ =>
    left
    intro m
    simp only [degree] at h
    rw [eval, empty m u (by omega)]
    rfl

theorem fourth (w : Expr) (h : degree w = 2) :
    (∀ m : Model A, mean m (eval m w) = q m) ∨
    (∀ m : Model A, mean m (eval m w) = b m ^ 2) := by
  induction w with
  | unit => simp [degree] at h
  | avg u ih => simpa only [eval, constant] using ih h
  | join u v hu hv =>
    simp only [degree] at h
    by_cases he : degree u = 0
    · simpa only [eval, fun m : Model A => empty m u he, one_mul] using hv (by omega)
    by_cases hz : degree v = 0
    · simpa only [eval, fun m : Model A => empty m v hz, mul_one] using hu (by omega)
    rcases first (A := A) u (by omega) with U | U <;>
      rcases first (A := A) v (by omega) with V | V
    · left; intro m; rw [eval, U, V]; simp only [q, sq]
    · right; intro m; rw [eval, U, V]; simp only [b, mean, ← mul_assoc, ← Finset.sum_mul, sq]
    · right; intro m; rw [eval, U, V]
      simp_rw [mul_comm (b m) (c m _)]
      simp only [b, mean, ← mul_assoc, ← Finset.sum_mul, sq]
    · right; intro m; rw [eval, U, V, constant, sq]
  | edge u _ =>
    simp only [degree] at h
    rcases first (A := A) u (by omega) with H | H
    · left; intro m; rw [move_edge, H]; simp only [q, sq]
    · right; intro m; rw [move_edge, H]; simp only [b, mean, ← mul_assoc, ← Finset.sum_mul, sq]

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {atom : Expr → E → X} {clock e : X} {P : Series X}
  {m s t : Model A} {R S T : X →L[ℝ] E}

theorem reconstruct (hg : Graded atom clock P e) (hm : Reads m atom clock R)
    (hs : Reads s atom clock S) (ht : Reads t atom clock T)
    (hsb : b s = 1) (hsq : q s = 1) (htb : b t = 1) (htq : q t = 2) :
    let x := coeff P e 2
    R x = (2 * b m ^ 2 - q m) • S x + (q m - b m ^ 2) • T x := by
  suffices ∀ n x, Layer atom clock n x → n = 2 →
      R x = (2 * b m ^ 2 - q m) • S x + (q m - b m ^ 2) • T x from
    this _ _ (coefficients hg 2) rfl
  intro n x hx hn
  induction hx with
  | zero => simp
  | input => contradiction
  | basic w v =>
    rw [hm.basic, hs.basic, ht.basic, smul_smul, smul_smul, ← add_smul]
    congr 1
    rcases fourth (A := A) w hn with h | h
    · rw [h, h, h, hsq, htq]; ring
    · rw [h, h, h, hsb, htb]; ring
  | add _ _ ih ij =>
    rw [map_add, map_add, map_add, ih hn, ij hn, smul_add, smul_add]
    abel
  | scale r _ ih =>
    rw [map_smul, map_smul, map_smul, ih hn, smul_add, smul_comm r, smul_comm r (q m - b m ^ 2)]

end RotationQuarticForest
