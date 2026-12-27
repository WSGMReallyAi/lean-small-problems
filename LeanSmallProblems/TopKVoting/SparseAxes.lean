module

public import LeanSmallProblems.TopKVoting.SparseCeiling

/-! # Seven simultaneous report levels with pairwise intersections at most one

The candidates are coordinate lines. A voter lists the unique line in
each direction through that voter. No expansion of the Cartesian product
into a list of ballots or an enumeration of its permutations is needed.
-/

@[expose] public section
noncomputable section
open Finset Function
namespace TopKVoting.SparseAxes
open SparseBlock SparseTerminal SparseSharing SparseLines SparseCeiling

abbrev J := Fin 7
abbrev Axis (j : J) := Fin (j.val + 3)
abbrev V := (j : J) → Axis j
abbrev A := {p : J × V // p.2 p.1 = 0}

def level (a : A) := a.val.1

def line (i : V) (j : J) : A := ⟨(j, update i j 0),update_self _ _ _⟩

lemma level_line (i : V) (j : J) : level (line i j) = j := rfl

lemma incidence (i : V) (a : A) :
    line i (level a) = a ↔ ∀ j, j ≠ level a → i j = a.val.2 j := by
  constructor
  · intro h j hj
    have he := congrArg (fun b : A => b.val.2 j) h
    exact (update_of_ne hj _ i).symm.trans he
  intro h
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change update i (level a) 0 = a.val.2
  funext j
  by_cases hj : j = level a
  · subst j
    rw [update_self]
    exact a.property.symm
  rw [update_of_ne hj,h _ hj]

def key (i : V) (a : A) := if line i (level a) = a then 7 - (level a).val else 0
def price (a : A) : ℝ := if level a = 6 then 1 else 0

lemma listed (i : V) (a : A) : 0 < key i a ↔ line i (level a) = a := by
  unfold key
  split <;> simp_all only [lt_self_iff_false,iff_true]
  omega

lemma mine (i : V) (j : J) : key i (line i j) = 7 - j.val := by simp [key,level_line]

lemma by_stage (i : V) (a : A) (ha : 0 < key i a) : key i a = 7 - (level a).val :=
  ite_eq_left ((listed i a).mp ha)

def t (j : J) : ℝ := (j.val + 3 : ℝ) / 3

theorem count (a : A) :
    (∑ i : V, (1:ℝ) / 3 * (if 0 < key i a then 1 else 0)) = t (level a) := by
  have he : ∑ i ∈ univ.filter (fun i => 0 < key i a), (1:ℝ) / 3 =
      ∑ _ : Axis (level a), (1:ℝ) / 3 := by
    refine sum_bij' (fun i _ => i (level a)) (fun x _ => update a.val.2 (level a) x)
      (fun _ _ => mem_univ _) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _,(listed _ _).mpr ((incidence _ _).mpr fun j hj =>
        update_of_ne hj _ _)⟩
    · intro i hi
      have h := (incidence _ _).mp ((listed _ _).mp (mem_filter.mp hi).2)
      funext j
      by_cases hj : j = level a
      · subst j; rw [update_self]
      rw [update_of_ne hj,h j hj]
    exact fun _ _ => update_self _ _ _
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat,t]
  ring

lemma covers (i : V) : 1 ≤ ∑ a : A, (if 0 < key i a then price a else 0) := by
  have h : (if 0 < key i (line i 6) then price (line i 6) else 0) = 1 := by
    norm_num [mine,price,level_line]
  refine h.ge.trans (single_le_sum (f := fun a => if 0 < key i a then price a else 0) ?_
    (mem_univ (line i 6)))
  intro a _
  unfold price
  split_ifs <;> norm_num

/-- All choices of a common radius matrix on these reports. -/
structure Data where
  p : A → ℝ
  x : A → A → ℝ
  I : V → A → ℝ
  p0 : ∀ s, 0 ≤ p s
  x0 : ∀ s a, 0 ≤ x s a
  I0 : ∀ i s, 0 ≤ I i s
  col : ∀ a, (∑ s, p s) + t (level a) ≤ ∑ s, x s a
  ref : ∀ i s a, 0 < key i a → x s a - p s ≤ I i s
  front : ∀ i s a, 0 < key i a → key i s ≤ key i a → x s a ≤ I i s
  order : ∀ i s a b, 0 < key i a → key i b ≤ key i a → x s a - x s b ≤ I i s

def point : Data where
  p _ := 0
  x _ _ := 3
  I _ _ := 3
  p0 _ := le_rfl
  x0 _ _ := by norm_num
  I0 _ _ := by norm_num
  col a := by
    have h : t (level a) ≤ 3 := by
      have h7 : (level a).val ≤ 6 := by omega
      have hc : ((level a).val : ℝ) ≤ 6 := by exact_mod_cast h7
      unfold t; linarith
    rw [sum_const_zero,zero_add]
    exact h.trans (single_le_sum (f := fun _ : A => (3:ℝ)) (fun _ _ => by norm_num) (mem_univ a))
  ref _ _ _ _ := by norm_num
  front _ _ _ _ _ := le_rfl
  order _ _ _ _ _ _ := by norm_num

abbrev pack (D : Data) : Block where
  A := A
  V := V
  key := key
  w _ := 1/3
  p := D.p
  u := price
  x := D.x
  I := D.I
  w0 _ := by norm_num
  p0 := D.p0
  u0 a := by unfold price; split <;> norm_num
  x0 := D.x0
  I0 := D.I0
  cover := covers
  col a := by rw [count]; exact D.col a
  ref := D.ref
  front := D.front
  order := D.order

variable (D : Data)

theorem size (a : A) : mass (pack D) a = t (level a) := by
  change (∑ _i ∈ univ.filter (fun i : V => 0 < key i a), (1:ℝ)/3) = t (level a)
  simpa only [sum_filter,mul_ite,mul_one,mul_zero] using count a

lemma reports (i : V) (a : A) : i ∈ names (pack D) a ↔ line i (level a) = a :=
  (mem_names _ _ _).trans (listed _ _)

theorem linear : Linear (pack D) := by
  intro f a hfa i j hfi hfj hai haj
  have hd : level f ≠ level a := by
    intro h
    apply hfa
    exact ((reports D i f).mp hfi).symm.trans (by rw [h]; exact (reports D i a).mp hai)
  apply funext
  intro k
  by_cases hk : k = level f
  · have hne : k ≠ level a := hk ▸ hd
    exact ((incidence i a).mp ((reports D i a).mp hai) k hne).trans
      ((incidence j a).mp ((reports D j a).mp haj) k hne).symm
  exact ((incidence i f).mp ((reports D i f).mp hfi) k hk).trans
    ((incidence j f).mp ((reports D j f).mp hfj) k hk).symm

end TopKVoting.SparseAxes
