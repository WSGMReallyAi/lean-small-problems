module
public import LeanSmallProblems.HomPolynomials.Center
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-! # The signed subset gadget with an action on p ports
Transitions are the degree-three vertices before adding the endpoint markers.
The state type uses two signs for each subset instead of storing its orderings. -/

@[expose] public section
namespace HomParity
open Finset Equiv
variable {p : ℕ}
abbrev State (p : ℕ) := Finset (Fin p) × ℤˣ
abbrev Gate (p : ℕ) := {x : State p × Fin p // x.2 ∉ x.1.1}

def orient (i j : Fin p) : ℤˣ := if i < j then 1 else -1
def rel (σ : Perm (Fin p)) (i j : Fin p) : ℤˣ :=
  if i < j then orient (σ i) (σ j) else 1

def twist (σ : Perm (Fin p)) (s : Finset (Fin p)) : ℤˣ :=
  ∏ j ∈ s, ∏ i ∈ s, rel σ i j

def step (x : State p) (j : Fin p) : State p :=
  (insert j x.1, x.2 * ∏ i ∈ x.1, orient i j)

def lift (σ : Perm (Fin p)) (x : State p) : State p :=
  (x.1.map σ.toEmbedding, x.2 * twist σ x.1)

theorem pair (σ : Perm (Fin p)) {i j : Fin p} (ne : i ≠ j) :
    rel σ i j * rel σ j i = orient i j * orient (σ i) (σ j) := by
  rcases lt_or_gt_of_ne ne with h|h
  · simp [rel,orient,h,h.not_gt]
  rcases lt_or_gt_of_ne (σ.injective.ne ne) with u|u <;>
    simp [rel,orient,h,h.not_gt,u,u.not_gt]

theorem insert_twist (σ : Perm (Fin p)) (s : Finset (Fin p)) (j : Fin p) (hj : j ∉ s) :
    twist σ (insert j s) = twist σ s * (∏ i ∈ s, orient i j) *
      ∏ i ∈ s, orient (σ i) (σ j) := by
  unfold twist
  simp only [prod_insert hj,show rel σ j j = 1 by simp [rel],one_mul,prod_mul_distrib]
  have e : (∏ i ∈ s, rel σ i j) * (∏ i ∈ s, rel σ j i) =
      (∏ i ∈ s, orient i j) * ∏ i ∈ s, orient (σ i) (σ j) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl fun i h => pair σ (by rintro rfl; contradiction)
  rw [← mul_assoc,e]
  ac_rfl

theorem equivariant (σ : Perm (Fin p)) (x : State p) (j : Fin p) (h : j ∉ x.1) :
    lift σ (step x j) = step (lift σ x) (σ j) := by
  simp only [lift,step,map_insert,prod_map,Equiv.coe_toEmbedding,insert_twist σ _ _ h]
  congr 1
  calc
    _ = x.2 * twist σ x.1 * ((∏ i ∈ x.1, orient i j) * (∏ i ∈ x.1, orient i j)) *
        (∏ i ∈ x.1, orient (σ i) (σ j)) := by ac_rfl
    _ = _ := by rw [Int.units_mul_self,mul_one]

theorem full (σ : Perm (Fin p)) : twist σ univ = Perm.sign σ := by
  rw [Perm.sign_eq_prod_prod_Iio]
  apply prod_congr rfl
  intro j _
  have e : Iio j = univ.filter fun i => i < j := by ext; simp
  rw [e,prod_filter]
  rfl

theorem boundary (σ : Perm (Fin p)) :
    lift σ (∅,1) = (∅,1) ∧ lift σ (univ, 1) = (univ, Perm.sign σ) := by
  constructor
  · simp [lift,twist]
  · simp [lift,full]

theorem bijective (σ : Perm (Fin p)) : Function.Bijective (lift σ) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have eq : s = t := Finset.map_injective σ.toEmbedding (congrArg Prod.fst h)
  subst t
  exact Prod.ext rfl (mul_right_cancel (congrArg Prod.snd h :
    a * twist σ s = b * twist σ s))

def move (σ : Perm (Fin p)) (v : Gate p) : Gate p :=
  ⟨(lift σ v.val.1, σ v.val.2), by simpa [lift] using v.property⟩

theorem move_bijective (σ : Perm (Fin p)) : Function.Bijective (move σ) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  apply Subtype.ext
  exact Prod.ext ((bijective σ).1 (congrArg (fun v : Gate p => v.val.1) h))
    (σ.injective (congrArg (fun v : Gate p => v.val.2) h))

def link (x : State p) (v : Gate p) := x = v.val.1 ∨ x = step v.val.1 v.val.2
def port (j : Fin p) (v : Gate p) := j = v.val.2

theorem graph (σ : Perm (Fin p)) (x : State p) (j : Fin p) (v : Gate p) :
    (link (lift σ x) (move σ v) ↔ link x v) ∧ (port (σ j) (move σ v) ↔ port j v) := by
  simp only [link,move,port,← equivariant σ _ _ v.property,
    (bijective σ).1.eq_iff,σ.injective.eq_iff]
  simp

def initial (p n : ℕ) : State p := (univ.filter fun i : Fin p => i.val < n, 1)

theorem next (j : Fin p) :
    j ∉ (initial p j.val).1 ∧ step (initial p j.val) j = initial p (j.val+1) := by
  constructor
  · simp [initial]
  apply Prod.ext
  · ext i
    simp only [step,initial,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  · simp only [step,initial,one_mul]
    apply prod_eq_one
    intro i hi
    simp [orient,show i < j from (mem_filter.mp hi).2]

def run (σ : Perm (Fin p)) : ℕ → State p
  | 0 => (∅,1)
  | n+1 => if h : n < p then step (run σ n) (σ ⟨n,h⟩) else run σ n

theorem track (σ : Perm (Fin p)) (t : ℕ) (h : t ≤ p) :
    run σ t = lift σ (initial p t) := by
  induction t with
  | zero => simp [run,initial, (boundary σ).1]
  | succ t ih =>
    have lt : t < p := h
    have a := next (⟨t,lt⟩ : Fin p)
    rw [run,dite_eq_left lt,ih lt.le, ← equivariant _ _ _ a.1,a.2]

theorem endpoint (σ : Perm (Fin p)) : run σ p = (univ,Perm.sign σ) := by
  rw [track σ _ le_rfl]
  have e : initial p p = (univ, 1) := by simp [initial]
  rw [e,(boundary σ).2]

theorem accepted (σ : Perm (Fin p)) : run σ p = (univ, 1) ↔ Perm.sign σ = 1 := by
  rw [endpoint]
  simp

theorem states (n : ℕ) : Fintype.card (State n) = 2^n * 2 := by
  simp [State,Fintype.card_units_int]

theorem gates (n : ℕ) : Fintype.card (Gate n) ≤ 2^n * 2 * n := by
  exact (Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_prod,states,Fintype.card_fin])

/-- Matched ports along two positive paths force an even matching. -/
theorem compatible (a b σ : Perm (Fin p)) (ha : run a p = (univ, 1))
    (hb : run b p = (univ, 1)) (links : ∀ i, σ (a i) = b i) : Perm.sign σ = 1 := by
  have e : σ * a = b := Equiv.ext links
  have h := (accepted b).mp hb
  rw [← e,Perm.sign_mul,(accepted a).mp ha,mul_one] at h
  exact h

/-- Explicit constants for the logarithmic threshold, with arbitrary fixed
multipliers and enough zero padding for the balancing construction. -/
theorem log_window {N q C D : ℕ} (c : C ≤ 2 ^ p)
    (lo : 2 ^ p ≤ N) (hi : N ≤ C * p * 2 ^ p)
    (lb : p ≤ q) (ub : q ≤ D * p) :
    Nat.log 2 N ≤ 3*q ∧ q ≤ D * Nat.log 2 N := by
  have a : p ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) lo
  have b : N ≤ 2 ^ (p+p+p) := by
    rw [pow_add,pow_add]
    exact hi.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul c Nat.lt_two_pow_self.le))
  have u := Nat.log_mono_right (b := 2) b
  rw [Nat.log_pow (by decide)] at u
  exact ⟨by omega,ub.trans (Nat.mul_le_mul_left _ a)⟩

/-- A new marker height changes the degree by precisely that amount. -/
theorem degree_count {I : Type*} [Fintype I] (d : I → ℤ) (m : ℤ) :
    (univ.image fun i => m + d i).card = (univ.image d).card := by
  change (univ.image ((fun z => m + z) ∘ d)).card = _
  rw [← Finset.image_image (f := d) (g := fun z => m + z)]
  exact card_image_of_injective _ fun i j h => add_left_cancel h

/-- The local deck budget is linear whenever a witness needs a non-forest
pattern on at least g vertices and each chosen point exposes d neighbours. -/
theorem budget {N g d s b : ℕ} (small : N ≤ b * g) (witness : g ≤ (d + 1) * s) :
    N ≤ b * (d+1) * s := by
  rw [mul_assoc]
  exact small.trans (Nat.mul_le_mul_left _ witness)

/-- A fully injective observation has a triangular row. Only this incidence
condition on the observation matrix is used, with no relation between the
sizes of different support graphs. -/
theorem imbalance {I R K : Type*} [Fintype I] [Field K]
    (l r : I → ℕ) (w : I → K) (A : R → I → K) {V q a : ℕ}
    (dim : V = q + a) (cap : ∀ i, l i + r i ≤ V)
    (nz : ∀ i, w i ≠ 0)
    (van : ∀ b, ∑ i, w i * A b i = 0)
    (tri : ∀ i, l i ≤ q → r i ≤ q → ∃ b, A b i ≠ 0 ∧
      ∀ j, A b j ≠ 0 → j = i ∨
        (l i ≤ l j ∧ r i ≤ r j ∧ l i + r i < l j + r j)) :
    ∀ i, min (l i) (r i) < a := by
  classical
  intro u
  by_contra! hu
  let s := univ.filter fun i => a ≤ min (l i) (r i)
  have ne : s.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨i,hi,mx⟩ := exists_max_image s (fun j => l j + r j) ne
  have h := (mem_filter.mp hi).2
  have c := cap i
  obtain ⟨b,hb,ho⟩ := tri i (by omega) (by omega)
  have e := van b
  rw [sum_eq_single i] at e
  · exact (mul_ne_zero (nz i) hb) e
  · intro j _ hji
    suffices A b j = 0 by rw [this,mul_zero]
    by_contra hbj
    obtain ⟨x,y,z⟩ := (ho j hbj).resolve_left hji
    exact z.not_ge (mx j (mem_filter.mpr ⟨mem_univ _,by omega⟩))
  · simp

/-- Arithmetic of a possible dependence after the maximum-matching bound.
Here a is the unused label budget V-q and z combines the two logarithms. -/
theorem sparseGap {V q a k t v z : ℕ} (dim : V = q + a) (ka : k < a)
    (tz : t ≤ z) (vz : 1 ≤ v) (zz : 1 ≤ z)
    (miss : q < k + 1 + 6 * z * (t + 2 * k * v)) :
    V < 20 * (z * z + a * z * v) := by
  have h := Nat.mul_le_mul_left (6 * z) (Nat.add_le_add tz
    (Nat.mul_le_mul_right v (Nat.mul_le_mul_left 2 ka.le)))
  have h' : a ≤ a * z * v :=
    (Nat.le_mul_of_pos_right a zz).trans (Nat.le_mul_of_pos_right _ vz)
  nlinarith

/-- Support obstruction with an explicit dichotomy and no division. -/
theorem supportFloor {V a v z : ℕ} (h : V < 20 * (z * z + a * z * v)) :
    V < 40 * z * z ∨ V < 40 * a * z * v := by
  by_contra! contra
  nlinarith [contra.1,contra.2]

/-- A common sufficient label budget for excluding every kernel vector,
given the numerical consequence of the matching argument. -/
theorem uniformBudget {V a v z B : ℕ} (zv : z ≤ B * v)
    (large : 40 * (B * v) * (B * v) ≤ V)
    (cost : 40 * a * (B * v) * v ≤ V) :
    ¬ V < 20 * (z * z + a * z * v) := by
  intro h
  rcases supportFloor h with h₁ | h₂
  · exact h₁.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul_left 40 zv) zv).trans large)
  · exact h₂.not_ge ((Nat.mul_le_mul_right v (Nat.mul_le_mul_left _ zv)).trans cost)

end HomParity
