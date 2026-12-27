module

public import LeanSmallProblems.TopKVoting.SparseRectangles
public import LeanSmallProblems.TopKVoting.SparseAxisCost

/-! # A strict gap between group prices and simultaneous exchange -/

@[expose] public section
noncomputable section
open Finset Function
namespace TopKVoting.SparseAxisGrid
open SparseBlock SparseTerminal SparseSwitch SparseRectangles SparseAxes SparseAxisCost

abbrev K := Fin 3
abbrev U := {i : V // i 0 = 0 ∧ i 6 = 0} × K

def pair : K × K ≃ Axis 6 := finProdFinEquiv

def voter (u : U) (x y : K) : V := update (update u.1.val 0 x) 6 (pair (y,u.2))

lemma low (u : U) (x y : K) : voter u x y 0 = x := by
  simp only [voter,update_of_ne (show (0:J) ≠ 6 by decide),update_self]

lemma high (u : U) (x y : K) : voter u x y 6 = pair (y,u.2) := update_self _ _ _

lemma middle (u : U) (x y : K) (j : J) (hl : j ≠ 0) (hh : j ≠ 6) :
    voter u x y j = u.1.val j := by simp only [voter,update_of_ne hl,update_of_ne hh]

def base (i : V) : {i : V // i 0 = 0 ∧ i 6 = 0} :=
  ⟨update (update i 0 0) 6 0,by
    simp only [update_of_ne (show (0:J) ≠ 6 by decide),update_self,and_self]⟩

lemma base_cell (u : U) (x y : K) : base (voter u x y) = u.1 := by
  apply Subtype.ext
  funext j
  by_cases hl : j = 0
  · subst j
    exact (base _).property.1.trans u.1.property.1.symm
  by_cases hh : j = 6
  · subst j
    exact (base _).property.2.trans u.1.property.2.symm
  simp only [base,update_of_ne hl,update_of_ne hh,middle _ _ _ _ hl hh]

def cell : U × K × K ≃ V where
  toFun := fun p => voter p.1 p.2.1 p.2.2
  invFun := fun i => ((base i,(pair.symm (i 6)).2),i 0,(pair.symm (i 6)).1)
  left_inv := by
    rintro ⟨⟨u,c⟩,x,y⟩
    simp only [base_cell,high,low,Equiv.symm_apply_apply]
  right_inv := by
    intro i
    dsimp only
    funext j
    by_cases hl : j = 0
    · subst j; exact low _ _ _
    by_cases hh : j = 6
    · subst j; rw [high]; exact pair.apply_symm_apply _
    rw [middle _ _ _ _ hl hh]
    simp only [base,update_of_ne hl,update_of_ne hh]

def first (i : V) := line i 0
def last (i : V) := line i 6

lemma same_line (i i' : V) (j : J) (h : ∀ k, k ≠ j → i k = i' k) :
    line i j = line i' j := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change update i j 0 = update i' j 0
  funext k
  by_cases hk : k = j
  · subst k; rw [update_self,update_self]
  rw [update_of_ne hk,update_of_ne hk,h k hk]

variable (D : Data)

def grid : Grid (pack D) first last U K where
  cell := cell
  weight _ := 1/3
  first u y := first (voter u 0 y)
  last u x := last (voter u x 0)
  weights _ _ _ := rfl
  left u x y := by
    change line (voter u x y) 0 = line (voter u 0 y) 0
    apply same_line
    intro k hk
    by_cases he : k = 6
    · subst k; rw [high,high]
    rw [middle _ _ _ _ hk he,middle _ _ _ _ hk he]
  right u x y := by
    change line (voter u x y) 6 = line (voter u x 0) 6
    apply same_line
    intro k hk
    by_cases he : k = 0
    · subst k; rw [low,low]
    rw [middle _ _ _ _ he hk,middle _ _ _ _ he hk]

lemma contact (s : A) (i : V) (h : risk (pack D) last s i) :
    line i (level s) = s ∧ level s ≠ 6 := by
  change key i (line i 6) < key i s at h
  rw [mine] at h
  have hpos : 0 < key i s := lt_of_le_of_lt (Nat.zero_le _) h
  refine ⟨(listed _ _).mp hpos,fun he => ?_⟩
  rw [by_stage i _ hpos,he] at h
  exact h.false

theorem efficient : (7:ℝ)/3 * (pack D).W ≤ (pack D).E + (pack D).b := by
  have ha (i : V) : 0 < key i (first i) ∧ ∀ s, key i s ≤ key i (first i) := by
    unfold first
    rw [mine]
    refine ⟨by decide,fun s => ?_⟩
    unfold key
    split <;> norm_num
  have hb (i : V) : 0 < key i (last i) := by unfold last; rw [mine]; decide
  have hs (s : A) : mass (pack D) s ≤ 1 ∨
      ∃ π : U → Equiv.Perm K, ∀ i, risk (pack D) last s i → (grid D).use π i = 1 := by
    by_cases h0 : level s = 0
    · left; rw [size D s,h0]; norm_num [t]
    right
    apply (grid D).through
    intro u x y x' y' h h'
    have h1 := contact D s (voter u x y) h
    have h2 := contact D s (voter u x' y') h'
    have hh (k : J) (hk : k ≠ level s) :=
      ((incidence _ _).mp h1.1 k hk).trans ((incidence _ _).mp h2.1 k hk).symm
    have hx := hh 0 (Ne.symm h0)
    have hy := hh 6 (Ne.symm h1.2)
    rw [low,low] at hx
    rw [high,high] at hy
    exact ⟨hx,congrArg Prod.fst (pair.injective hy)⟩
  have he := (grid D).estimate zero_le_one ha hb hs
  have h1 (i : (pack D).V) : mass (pack D) (first i) = 1 := by
    rw [size D (first i)]; norm_num [first,level_line,t]
  have h2 (i : (pack D).V) : mass (pack D) (last i) = 3 := by
    rw [size D (last i)]; norm_num [last,level_line,t]
  rw [Grid.score (K := K) h1 h2,one_mul] at he
  norm_num [K] at he
  linarith only [he]

theorem strict :
    7/2 * (pack D).W - 15/4 * (pack D).T < (pack D).E + (pack D).b := by
  linarith only [SparseAxisCost.cost D,SparseAxisCost.positive D,efficient D]

end TopKVoting.SparseAxisGrid
