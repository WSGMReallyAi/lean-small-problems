module

public import LeanSmallProblems.CHSH.JointCover

/-! # Independent parity blocks as a zero-sum law on columns -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Joint

abbrev Code (I Y : Type*) [Fintype I] [AddCommGroup Y] :=
  {x : I → Y // ∑ i, x i = 0}

variable {I Y : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Y]

def puncture (i : I) : Code I Y ≃ ({j : I // j ≠ i} → Y) where
  toFun x j := x.val j
  invFun y := ⟨fun j => if h : j ≠ i then y ⟨j,h⟩ else -∑ a, y a, by
    rw [← sum_erase_add _ _ (mem_univ i)]
    rw [sum_subtype (p := fun j => j ≠ i) (F := inferInstance) _ (fun j => by simp)]
    simp [show ∀ j : {j : I // j ≠ i}, j.val ≠ i from fun j => j.property]⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases h : j ≠ i
    · simp [h]
    · have h' : j = i := not_ne_iff.mp h
      subst j
      have z := x.property
      rw [← sum_erase_add _ _ (mem_univ i),
        sum_subtype (p := fun j => j ≠ i) (F := inferInstance) _ (fun j => by simp)] at z
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte]
      exact neg_eq_of_add_eq_zero_right z
  right_inv y := by
    funext j
    simp [j.property]

variable [Fintype Y] [DecidableEq Y]

theorem code_size (i : I) :
    Fintype.card (Code I Y) = Fintype.card Y ^ (Fintype.card I - 1) := by
  rw [Fintype.card_congr (puncture i), Fintype.card_fun, Fintype.card_subtype_compl]
  simp

theorem delete_mass (p : I → Y → ℝ) (hs : ∀ i, ∑ y, p i y = 1) (i : I) :
    ∑ x : Code I Y, ∏ j ∈ univ.erase i, p j (x.val j) = 1 := by
  let f : {j : I // j ≠ i} → Y → ℝ := fun j => p j.val
  calc
    _ = ∑ y : {j : I // j ≠ i} → Y, ∏ j, f j (y j) := by
      apply Fintype.sum_equiv (puncture i)
      intro x
      rw [prod_subtype (p := fun j => j ≠ i) _ (fun j => by simp)]
      rfl
    _ = 1 := by rw [← Fintype.prod_sum f]; simp [f, hs]

/-- For Y a bit string, the uniform law on Code I Y is the array of
independent even-parity rows. Any product across columns has small overlap. -/
theorem parity_overlap [Nonempty I] (p : I → Y → ℝ) (hp : ∀ i y, 0 ≤ p i y)
    (hs : ∀ i, ∑ y, p i y = 1) {r : ℝ} (hr : 0 ≤ r)
    (root : r ^ Fintype.card I = 1 / (Fintype.card (Code I Y) : ℝ)) :
    ∑ x : Code I Y, min (1 / (Fintype.card (Code I Y) : ℝ)) (∏ i, p i (x.val i)) ≤ r := by
  rw [← root]
  exact deletion_bound (X := Code I Y) (I := I) (fun i x => p i (x.val i))
    (fun i x => hp i (x.val i))
    (fun i => (delete_mass p hs i).le) hr

variable {B : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B]

def pin (a : Y × B) : ℝ := if a.2 = 0 then 1 / (Fintype.card Y : ℝ) else 0

omit [DecidableEq Y] in
lemma pin_prob : (∀ y : Y × B, 0 ≤ pin y) ∧ ∑ y : Y × B, pin y = 1 := by
  constructor
  · intro y
    unfold pin
    split <;> positivity
  rw [Fintype.sum_prod_type]
  simp [pin, div_eq_mul_inv, Fintype.card_ne_zero]

private def pad (x : Code I Y) : Code I (Y × B) := ⟨fun i => (x.val i,0), by
  apply Prod.ext
  · simpa [Prod.fst_sum] using x.property
  · simp [Prod.snd_sum]⟩

/-- Keep the Y coordinates fair and pin every B coordinate at zero. -/
theorem parity_attains (i : I)
    (size : Fintype.card (Code I (Y × B)) = Fintype.card Y ^ Fintype.card I) :
    ∑ x : Code I (Y × B), min (1 / (Fintype.card (Code I (Y × B)) : ℝ))
        (∏ j, pin (x.val j)) = 1 / (Fintype.card Y : ℝ) := by
  let a := (Fintype.card Y : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have e : Function.Injective (pad (I := I) (Y := Y) (B := B)) := by
    intro x y h
    exact Subtype.ext (funext fun j => congrArg (fun z : Code I (Y × B) => (z.val j).1) h)
  symm
  calc
    _ = ∑ _ : Code I Y, (1 / a) ^ Fintype.card I := by
      rw [sum_const, card_univ, code_size i, nsmul_eq_mul, Nat.cast_pow]
      change 1/a = a ^ (Fintype.card I - 1) * (1/a) ^ Fintype.card I
      conv => rhs; rhs; rw [← Nat.sub_add_cancel hi, pow_succ]
      rw [← mul_assoc, ← mul_pow, mul_one_div_cancel ha.ne', one_pow, one_mul]
    _ = _ := by
      apply Fintype.sum_of_injective pad e
      · intro x hx
        have bad : ∃ j, (x.val j).2 ≠ 0 := by
          by_contra! h
          have h' : ∑ j, (x.val j).1 = 0 := by
            simpa [Prod.fst_sum] using congrArg Prod.fst x.property
          exact hx ⟨⟨fun j => (x.val j).1,h'⟩, Subtype.ext (funext fun j =>
            Prod.ext rfl (h j).symm)⟩
        obtain ⟨j,hj⟩ := bad
        rw [prod_eq_zero (mem_univ j) (by simp [pin, hj]), min_eq_right (by positivity)]
      · intro x
        simp [pin, pad, size, a]

end CHSH.Quantum.Joint
