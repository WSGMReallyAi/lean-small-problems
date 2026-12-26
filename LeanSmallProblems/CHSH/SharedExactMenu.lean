module
public import LeanSmallProblems.CHSH.Shared

/-! # Rigidity of the setting weights in exact TV compression

These results treat the product-alphabet score matrix and the signed simplex
used for two inputs. The local/quantum constructions are in the research note.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.ExactMenu

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

abbrev Words (A : I → Type*) := (i : I) → A i

def fiber (i : I) (a : A i) : Finset (Words A) :=
  univ.filter fun x => x i = a

def mass (w : Words A → ℝ) (i : I) (a : A i) : ℝ :=
  ∑ x ∈ fiber i a, w x

theorem fiber_change (i : I) (a b : A i) (w : Words A → ℝ) :
    mass w i b = ∑ x ∈ fiber i a, w (Function.update x i b) := by
  unfold mass
  symm
  refine sum_bij' (fun x _ => Function.update x i b) (fun y _ => Function.update y i a)
    (by simp [fiber]) (by simp [fiber]) ?_ ?_ (by simp)
  · intro x hx
    have h : x i = a := (mem_filter.mp hx).2
    simp [← h]
  · intro y hy
    have h : y i = b := (mem_filter.mp hy).2
    simp [← h]

def score (w : Words A → ℝ) (x : Words A) : ℝ :=
  (∑ y, w y) + (∑ i, mass w i (x i)) - 2 * w x

theorem change_one (w : Words A → ℝ) (flat : ∀ x y, score w x = score w y)
    (i : I) (b : A i) (x : Words A) :
    2 * (w x - w (Function.update x i b)) = mass w i (x i) - mass w i b := by
  have h := flat x (Function.update x i b)
  unfold score at h
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _
    (fun j => mass w j (Function.update x i b j)) (mem_univ i),
    Function.update_self] at h
  have e : ∑ j ∈ univ.erase i, mass w j (Function.update x i b j) =
      ∑ j ∈ univ.erase i, mass w j (x j) := by
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [e] at h
  linarith

theorem mass_eq (w : Words A → ℝ) (flat : ∀ x y, score w x = score w y)
    (i : I) (a b : A i) (size : (fiber i a).card ≠ 2) :
    mass w i a = mass w i b := by
  have h : 2 * (mass w i a - mass w i b) =
      ((fiber i a).card : ℝ) * (mass w i a - mass w i b) := by
    calc
      _ = ∑ x ∈ fiber i a, 2 * (w x - w (Function.update x i b)) := by
        rw [← mul_sum, sum_sub_distrib, ← fiber_change]
        rfl
      _ = ∑ _x ∈ fiber i a, (mass w i a - mass w i b) := by
        refine sum_congr rfl fun x hx => ?_
        rw [change_one w flat, (mem_filter.mp hx).2]
      _ = _ := by simp [mul_sub]
  have hn : (2:ℝ) ≠ (fiber i a).card := by exact_mod_cast size.symm
  exact sub_eq_zero.mp (mul_left_cancel₀ (sub_ne_zero.mpr hn)
    (show (2 - ((fiber i a).card : ℝ)) * (mass w i a - mass w i b) =
      (2 - ((fiber i a).card : ℝ)) * 0 by linarith))

/-- A constant hidden score forces uniform weights, with no bound on
the number of coordinates or equality requirement on their alphabets. -/
theorem rigid (w : Words A → ℝ) (flat : ∀ x y, score w x = score w y)
    (size : ∀ i (a : A i), (fiber i a).card ≠ 2) (x y : Words A) :
    w x = w y := by
  have h := flat x y
  unfold score at h
  have e : ∑ i, mass w i (x i) = ∑ i, mass w i (y i) :=
    sum_congr rfl fun i _ => mass_eq w flat i _ _ (size i _)
  linarith

theorem indispensable (w : Words A → ℝ) (flat : ∀ x y, score w x = score w y)
    (size : ∀ i (a : A i), (fiber i a).card ≠ 2) (hw : 0 < ∑ x, w x)
    (x : Words A) : 0 < w x := by
  by_contra! hx
  exact hw.not_ge (sum_nonpos fun y _ => (rigid w flat size y x).le.trans hx)


/-- After undoing common column sign flips the simplex consists of
the all-positive row and the rows with just one positive entry. -/
def simplex (w : I → ℝ) (base : ℝ) (j : I) : ℝ :=
  base + ∑ i, (if i = j then w i else -w i)

theorem simplex_formula (w : I → ℝ) (base : ℝ) (j : I) :
    simplex w base j = base + 2 * w j - ∑ i, w i := by
  have e : ∀ i, (if i = j then w i else -w i) =
      (if i = j then 2 * w i else 0) - w i := by
    intro i
    split <;> ring
  unfold simplex
  simp_rw [e, sum_sub_distrib]
  simp [← add_sub_assoc]

theorem simplex_rigid (w : I → ℝ) (base : ℝ) (bal : ∀ j, simplex w base j = 0)
    (i : I) : (∀ j, w j = w i) ∧ base = ((Fintype.card I : ℝ) - 2) * w i := by
  simp_rw [simplex_formula] at bal
  have e : ∀ j, w j = w i := fun j => by linarith [bal i, bal j]
  have h : ∑ j, w j = (Fintype.card I : ℝ) * w i := by
    rw [sum_congr rfl (fun j _ => e j)]
    simp
  exact ⟨e, by linarith [bal i]⟩

/-- Reassigning a unit of surplus from column j to k within one sign.
The change cannot increase the sum of the two positive excesses. -/
theorem move_excess (a b p q t : ℝ) (ht : 0 ≤ t) (hle : t ≤ max (a - p) 0) :
    max (a-t-p) 0 + max (b+t-q) 0 ≤ max (a - p) 0 + max (b-q) 0 := by
  have h : max (a-t-p) 0 ≤ max (a - p) 0 - t :=
    max_le (by linarith [le_max_left (a - p) 0]) (by linarith)
  have k : max (b+t-q) 0 ≤ max (b-q) 0 + t :=
    max_le (by linarith [le_max_left (b-q) 0]) (by linarith [le_max_right (b-q) 0])
  linarith

theorem surplus (r s p : ℝ) (r0 : 0 ≤ r) (s0 : 0 ≤ s) (h : p < |r - s|) :
    (p < r ∧ r-p ≤ r+s-p) ∨ (p < s ∧ s-p ≤ r+s-p) := by
  rcases lt_abs.mp h with e|e
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

/-- Equalize the two context errors until the unavoidable binary bias
gap is reached. u and v are the two opposite unmatched masses. -/
theorem balance_cost (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ min u v ∧
      max (u + v - 2*t) (2*t) = max |u-v| ((u+v)/2) := by
  refine ⟨min (min u v) ((u+v)/4), le_min (le_min hu hv) (by positivity), min_le_left _ _, ?_⟩
  rw [abs_eq_max_neg]
  grind

end CHSH.Quantum.Shared.ExactMenu
