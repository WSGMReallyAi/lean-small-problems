module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Tactic.Ring

/-! # Degree-free spine: flow on each edge cut, elimination of extra states,
and the largest-first child test. See notes/hom-peel.md. -/
@[expose] public section
namespace HomSpine
open Finset
variable {V E : Type*}

def bit (s : Finset V) [DecidableEq V] (v : V) : ℤ := if v ∈ s then 1 else 0

/-- One oriented incidence contribution at a vertex. -/
def net [DecidableEq V] (u v : V) (f : ℤ) (x : V) :=
  (if u = x then f else 0) - (if v = x then f else 0)

variable [DecidableEq V]

theorem flux (s : Finset V) (u v : V) (f : ℤ) :
    ∑ x ∈ s, net u v f x = (bit s u - bit s v) * f := by
  simp only [net, sum_sub_distrib, sum_ite_eq, bit, sub_mul, ite_mul, one_mul, zero_mul]

/-- On a rooted tree take s to be the descendant set below edge i,
with edge directions pointing away from the root. -/
theorem cut [Fintype E] (u v : E → V) (f : E → ℤ) (z : V → ℤ)
    (a b : V) (flow : ∀ x, ∑ e, net (u e) (v e) (f e) x =
      net a b 1 x + 3 * z x)
    (s : Finset V) (i : E) (out : a ∉ s) (hi : u i ∉ s) (hv : v i ∈ s)
    (others : ∀ e, e ≠ i → (u e ∈ s ↔ v e ∈ s)) (hf : -1 ≤ f i ∧ f i ≤ 1) :
    f i = bit s b := by
  have h := sum_congr (s₁ := s) rfl (fun x _ => flow x)
  rw [sum_comm, sum_add_distrib, ← mul_sum, flux, sum_eq_single i] at h
  · rw [flux, bit, ite_eq_right hi, bit, ite_eq_left hv, bit, ite_eq_right out] at h
    by_cases hb : b ∈ s
    · simp only [bit, ite_eq_left hb] at h ⊢
      omega
    · simp only [bit, ite_eq_right hb] at h ⊢
      omega
  · intro e _ he
    rw [flux]
    simp [bit, others e he]
  · simp

omit [DecidableEq V] in
/-- The exponent of the crossing marker is additive over genuine and
extra vertices. Taking its lowest possible value forbids any extra. -/
theorem clean (p s : Finset V) (d : V → ℕ) (sub : p ⊆ s)
    (pos : ∀ v ∈ s, v ∉ p → 0 < d v)
    (low : (∑ v ∈ s, d v) ≤ ∑ v ∈ p, d v) : s = p := by
  classical
  refine Subset.antisymm (fun v hv => ?_) sub
  by_contra h
  have le : d v ≤ ∑ i ∈ s \ p, d i :=
    single_le_sum (f := d) (fun i _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hv,h⟩)
  have hx := sum_sdiff sub (f := d)
  have := pos v hv h
  omega

/-- If the r largest allowed sizes are d, a group with marker degree
r * d consists entirely of size d. -/
theorem equalSizes (s : Finset E) (w : E → ℕ) (d : ℕ)
    (le : ∀ i ∈ s, w i ≤ d) (total : ∑ i ∈ s, w i = s.card * d) :
    ∀ i ∈ s, w i = d := by
  intro i hi
  by_contra ne
  have h : ∑ j ∈ s, w j < ∑ _j ∈ s, d :=
    sum_lt_sum le ⟨i,hi,lt_of_le_of_ne (le i hi) ne⟩
  simp [total] at h

/-- Parents need not test the ordering of the children within a group. -/
theorem firstBlock (x y : List ℕ) (r d : ℕ)
    (len : x.length = r) (mass : x.sum = r * d)
    (hi : ∀ v ∈ x, v ≤ d) (rest : ∀ v ∈ y, v ≤ d)
    (strict : ∀ v ∈ y, v ≠ d) :
    x = List.replicate r d ∧ ∀ v ∈ y, v < d := by
  refine ⟨?_,fun v h => lt_of_le_of_ne (rest v h) (strict v h)⟩
  subst r
  induction x with
  | nil => rfl
  | cons a xs ih =>
    have bound (l : List ℕ) (h : ∀ v ∈ l, v ≤ d) : l.sum ≤ l.length * d := by
      induction l with
      | nil => simp
      | cons b bs rec =>
        simp only [List.mem_cons, forall_eq_or_imp] at h
        simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
        have := rec h.2
        omega
    simp only [List.mem_cons, forall_eq_or_imp] at hi
    have := bound xs hi.2
    simp only [List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at mass
    have eq : a = d := by omega
    rw [List.length_cons, List.replicate_succ, eq, ih hi.2 (by omega), List.length_replicate]

omit [DecidableEq V] in
/-- If the incidence marks already account for the whole excess then
none of the unmarked vertices can branch. -/
theorem saturate (a b : Finset V) (d : V → ℕ)
    (minDeg : ∀ v ∈ b, 2 ≤ d v)
    (mass : ∑ v ∈ a, (d v - 2) = ∑ v ∈ b, (d v - 2))
    (sub : a ⊆ b) : ∀ v ∈ b, v ∉ a → d v = 2 := by
  classical
  intro v h hv
  have le : d v - 2 ≤ ∑ i ∈ b \ a, (d i - 2) :=
    single_le_sum (f := fun i => d i - 2) (fun i _ => Nat.zero_le _) (mem_sdiff.mpr ⟨h,hv⟩)
  have hx := sum_sdiff sub (f := fun i => d i - 2)
  have := minDeg v h
  omega

omit [DecidableEq V] in
/-- A marker of order d names one vertex if all positive contributions
are at least d. -/
theorem anchor (s : Finset V) (f : V → ℕ) {d : ℕ} (hd : 0 < d)
    (gap : ∀ v ∈ s, f v = 0 ∨ d ≤ f v)
    (mass : ∑ v ∈ s, f v = d) :
    ∃! v, v ∈ s ∧ f v ≠ 0 := by
  classical
  obtain ⟨v,h,hv⟩ : ∃ v ∈ s, f v ≠ 0 := by
    by_contra! hh
    have := sum_eq_zero hh
    omega
  refine ⟨v,⟨h,hv⟩,?_⟩
  rintro w ⟨hw,ne⟩
  by_contra hne
  have le : f w ≤ ∑ i ∈ s.erase v, f i :=
    single_le_sum (f := f) (fun i _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hw⟩)
  have := add_sum_erase s f h
  have a := (gap v h).resolve_left hv
  have b := (gap w hw).resolve_left ne
  omega

end HomSpine
