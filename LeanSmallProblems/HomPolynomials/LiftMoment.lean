module
public import LeanSmallProblems.HomPolynomials.Lift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reading switch-invariant binary moments

Two row colours are reserved locally for a type. Other row colours are
allowed, and the two actual rows can receive the same colour. Summing
the response over both rows recovers any simultaneous flip invariant.
-/
@[expose] public section

namespace HomSignal
open Finset
variable {J C K : Type*} [Field K]

def emit (a b : C) (x : J → Bool) : J → C :=
  fun i => if x i then b else a

def flip (x : J → Bool) : J → Bool := fun i => !(x i)

def Symmetric (g : (J → Bool) → K) : Prop := ∀ x, g (flip x) = g x

def Flat (y : J → C) : Prop := ∃ t, ∀ i, y i = t

def Allowed (r s : C) (y : J → C) : Prop := ∀ i, y i = r ∨ y i = s

variable [Fintype C]

open Classical in
noncomputable def signal (r s : C) (g : (J → Bool) → K) (y : J → C) : K :=
  if Allowed r s y then
    if Flat y then g (fun _ => false) / (2 * Fintype.card C)
    else (g (fun i => decide (y i = s)) - g (fun _ => false) / Fintype.card C) / 2
  else 0

open Classical in
theorem constant [Nonempty J] (r s : C) (g : (J → Bool) → K) (a : C) :
    signal r s g (fun _ => a) =
      if a = r ∨ a = s then g (fun _ => false) / (2 * Fintype.card C) else 0 := by
  classical
  have flat : Flat (fun _ : J => a) := ⟨a,by simp⟩
  simp [signal,flat,Allowed]

theorem both (x : J → Bool) (n : ¬ Flat x) (b : Bool) : ∃ i, x i = b := by
  by_contra! bad
  apply n
  refine ⟨!b,fun i => ?_⟩
  have := bad i
  cases b <;> cases h : x i <;> simp_all

theorem ordered (r s : C) (rs : r ≠ s) (g : (J → Bool) → K) (x : J → Bool)
    (n : ¬ Flat x) :
    signal r s g (emit r s x) = (g x - g (fun _ => false) / Fintype.card C) / 2 := by
  classical
  have good : Allowed r s (emit r s x) := by
    intro i
    cases h : x i <;> simp [emit,h]
  have nf : ¬ Flat (emit r s x) := by
    obtain ⟨i,hi⟩ := both x n false
    obtain ⟨j,hj⟩ := both x n true
    rintro ⟨a,h⟩
    exact rs (by simpa [emit,hi,hj] using (h i).trans (h j).symm)
  have recov : (fun i => decide (emit r s x i = s)) = x := by
    funext i
    cases h : x i <;> simp [emit,h,rs]
  unfold signal
  rw [ite_eq_left good,ite_eq_right nf,recov]

variable [CharZero K]

theorem oneRow [Nonempty J] (r s : C) (rs : r ≠ s) (g : (J → Bool) → K) :
    ∑ a : C, signal r s g (fun _ => a) = g (fun _ => false) / Fintype.card C := by
  classical
  have h (a : C) : signal r s g (fun _ => a) =
      if a ∈ ({r,s} : Finset C) then g (fun _ => false) / (2 * Fintype.card C) else 0 := by
    rw [constant]; simp
  simp only [h,← sum_filter,filter_mem_eq_inter, univ_inter, sum_pair rs]
  ring

/-- The two true rows choose colours independently. A collapsed pair is
counted with its actual multiplicity, including a free unused row. -/
theorem recover [Nonempty J] (r s : C) (rs : r ≠ s) (g : (J → Bool) → K)
    (sym : Symmetric g) (x : J → Bool) :
    ∑ a : C, ∑ b : C, signal r s g (emit a b x) = g x := by
  classical
  have : Nonempty C := ⟨r⟩
  have nc : (Fintype.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  by_cases n : Flat x
  · obtain ⟨t,ht⟩ := n
    have eq : x = fun _ => t := funext ht
    rw [eq]
    cases t
    · rw [sum_comm]
      simp only [show ∀ a b : C, emit a b (fun _ : J => false) = fun _ => a
        from fun a b => by ext; simp [emit],oneRow r s rs,sum_const,card_univ,nsmul_eq_mul]
      field_simp
    · have sf : g (fun _ => true) = g (fun _ => false) := sym (fun _ => false)
      simp only [show ∀ a b : C, emit a b (fun _ : J => true) = fun _ => b
        from fun a b => by ext; simp [emit],oneRow r s rs,sum_const,card_univ,nsmul_eq_mul,sf]
      field_simp
  let A : Finset C := {r,s}
  have diag (a : C) : emit a a x = fun _ => a := by ext; simp [emit]
  have rev : emit s r x = emit r s (flip x) := by
    ext i
    cases h : x i <;> simp [emit,flip,h]
  have nf : ¬ Flat (flip x) := by
    rintro ⟨b,hb⟩
    apply n
    exact ⟨!b,fun i => by simpa [flip] using congrArg Bool.not (hb i)⟩
  have vanish (a b : C) (bad : a ∉ A ∨ b ∉ A) : signal r s g (emit a b x) = 0 := by
    have h : ¬ Allowed r s (emit a b x) := by
      intro ok
      obtain ⟨i,hi⟩ := both x n false
      obtain ⟨j,hj⟩ := both x n true
      rcases bad with h|h
      · exact h (by simpa [A,emit,hi] using ok i)
      · exact h (by simpa [A,emit,hj] using ok j)
    exact ite_eq_right h
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, signal r s g (emit a b x) := by
      symm
      refine Eq.trans (sum_congr rfl (fun a _ =>
        sum_subset (subset_univ A) (fun b _ hb => vanish a b (Or.inr hb)))) ?_
      exact sum_subset (subset_univ A) fun a _ ha =>
        sum_eq_zero fun b _ => vanish a b (Or.inl ha)
    _ = _ := by
      simp only [A,sum_pair rs,diag,rev,ordered r s rs g x n,ordered r s rs g (flip x) nf,
        constant, sym x, true_or, or_true, ↓reduceIte]
      ring

section Many
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The two-colour palettes need not be globally disjoint.
All tests use the same two row colours at each vertex. -/
theorem joint (U : I → Type*) [∀ i, Nonempty (U i)]
    (r s : I → C) (rs : ∀ i, r i ≠ s i)
    (g : ∀ i, (U i → Bool) → K) (sym : ∀ i, Symmetric (g i))
    (x : ∀ i, U i → Bool) :
    ∑ f : I → C × C, ∏ i, signal (r i) (s i) (g i) (emit (f i).1 (f i).2 (x i)) =
      ∏ i, g i (x i) := by
  rw [← Fintype.prod_sum (κ := fun _ : I => C × C)
    (fun i v => signal (r i) (s i) (g i) (emit v.1 v.2 (x i)))]
  exact prod_congr rfl fun i _ => by
    rw [Fintype.sum_prod_type]
    exact recover _ _ (rs i) _ (sym i) (x i)

end Many

section Bundles
variable {A X : Type*} [Fintype J] [DecidableEq J] [Fintype X]

omit [CharZero K] in
/-- Competing pairings introduced by a shared column colour vanish if
each different pairing uses one column type with zero signed moment. -/
theorem unwanted (p : Finset A) (target : A) (ht : target ∈ p)
    (f : A → J → X → K)
    (off : ∀ a ∈ p, a ≠ target → ∃ j, ∑ x, f a j x = 0) :
    ∑ a ∈ p, ∑ y : J → X, ∏ j, f a j (y j) = ∏ j, ∑ x, f target j x := by
  simp_rw [← Fintype.prod_sum]
  exact sum_eq_single_of_mem target ht fun a ha ne => by
    obtain ⟨j,h⟩ := off a ha ne
    exact prod_eq_zero (mem_univ j) h

omit [Fintype X] in
/-- The same physical column cannot be needed by two distinct bundles
whose sets of possible endpoint pairs are disjoint. -/
theorem different {U V : Type*} (used : U → X) (kind : X → V) (zone : U → Set V)
    (inside : ∀ u, kind (used u) ∈ zone u)
    (apart : ∀ u v, u ≠ v → Disjoint (zone u) (zone v)) :
    Function.Injective used := by
  intro u v h
  by_contra ne
  exact Set.disjoint_left.mp (apart u v ne) (inside u) (h.symm ▸ inside v)

/-- The partition of requests by equality of the actual column chosen. -/
def kernel (y : J → X) (i j : J) : Prop := y i = y j

open Classical in
omit [CharZero K] in
theorem collisions (f : J → X → K) (bounds : Finset (J → J → Prop))
    (complete : ∀ y : J → X, kernel y ∈ bounds) :
    ∏ j, ∑ x, f j x =
      ∑ r ∈ bounds, ∑ y : J → X with kernel y = r, ∏ j, f j (y j) := by
  rw [Fintype.prod_sum]
  exact (sum_fiberwise_of_maps_to (s := univ) (fun y _ => complete y) _).symm

omit [Fintype J] [DecidableEq J] [Fintype X] in
/-- In one kernel class, assign one distinct column to each block. -/
theorem blocks {U : Type*} (p : J → U) (onto : Function.Surjective p)
    (y : J → X) (same : kernel y = kernel p) :
    ∃ z : U → X, Function.Injective z ∧ ∀ i, y i = z (p i) := by
  choose rep hr using onto
  have eq (i j : J) : y i = y j ↔ p i = p j :=
    Iff.of_eq (congrFun (congrFun same i) j)
  refine ⟨fun u => y (rep u),?_,fun i => (eq i _).mpr (hr (p i)).symm⟩
  intro u v h
  simpa only [hr] using (eq (rep u) (rep v)).mp h

omit [CharZero K] [DecidableEq J] [Fintype X] in
theorem blockProduct {U : Type*} [Fintype U] [DecidableEq U]
    (p : J → U) (y : J → X) (z : U → X) (h : ∀ i, y i = z (p i)) (f : J → X → K) :
    ∏ u, ∏ i with p i = u, f i (z u) = ∏ i, f i (y i) := by
  rw [← prod_fiberwise_of_maps_to (s := univ) (fun i _ => mem_univ (p i))
    (fun i => f i (y i))]
  exact prod_congr rfl fun u _ => prod_congr rfl fun i hi => by
    rw [h,(mem_filter.mp hi).2]

end Bundles
end HomSignal
