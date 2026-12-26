module

public import LeanSmallProblems.FairScarfRank
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A discrete simplex with an extra upper region. A point with no
simultaneous decrease lies less than the dimension above its base.
There are no limits or assumptions on a continuous extension. -/
@[expose] public section
namespace FairMany.Scarf
open Set Function

abbrev Grid (I : Type*) [Fintype I] (M : ℕ) :=
  {x : I → Fin (M+1) // M ≤ ∑ i, (x i).val}

variable {I : Type*} [Fintype I] {M : ℕ}

def coord (x : Grid I M) (i : I) : ℕ := (x.val i).val

lemma coord_le (x : Grid I M) (i) : coord x i ≤ M := Nat.le_of_lt_succ (x.val i).isLt

lemma axis (M : ℕ) (i : I) : ∃ x : Grid I M, ∀ j, j ≠ i → coord x j = 0 := by
  classical
  let x (j) : Fin (M+1) := if j = i then ⟨M,by omega⟩ else 0
  have a := Finset.single_le_sum (f := fun j ↦ (x j).val)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [show (x i).val = M by simp [x]] at a
  exact ⟨⟨x,a⟩,fun j b ↦ by simp [coord,x,b]⟩

lemma ceiling (f : I → Grid I M) :
    ∃ v : I → ℕ, (∀ i, v i ≤ M) ∧ (∀ i j, coord (f j) i ≤ v i) ∧
      ∀ i n, (∀ j, coord (f j) i ≤ n) → v i ≤ n := by
  refine ⟨fun i ↦ Finset.univ.sup (fun j ↦ coord (f j) i),?_,?_,?_⟩
  · exact fun i ↦ Finset.sup_le fun _ _ ↦ coord_le _ _
  · exact fun i j ↦ Finset.le_sup (f := fun j ↦ coord (f j) i) (Finset.mem_univ _)
  exact fun i n h ↦ Finset.sup_le fun j _ ↦ h j

lemma near {v : I → ℕ} (x : Grid I M) (h : ∀ i, coord x i ≤ v i)
    (s : (∑ i, v i) < M + Fintype.card I) (i : I) :
    v i < coord x i + Fintype.card I := by
  have e : (∑ i, coord x i) + ∑ i, (v i - coord x i) = ∑ i, v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Nat.add_sub_of_le (h j)
  have := Finset.single_le_sum (f := fun j ↦ v j - coord x j)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have : M ≤ ∑ i, coord x i := x.property
  omega

theorem grid [Nonempty I] (c : Grid I M → I) (g : ∀ x, 0 < coord x (c x)) :
    ∃ (f : I → Grid I M) (v : I → ℕ), (∀ i, c (f i) = i) ∧
      (∀ i, 0 < v i ∧ v i ≤ M) ∧ (∑ i, v i) < M + Fintype.card I ∧
      ∀ j i, coord (f j) i ≤ v i ∧ v i < coord (f j) i + Fintype.card I := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let : Nonempty (Grid I M) := ⟨(axis M i).choose⟩
  obtain ⟨f,q,n⟩ := rainbow coord_le g (axis M)
  obtain ⟨v,b,h,l⟩ := ceiling f
  have pos (i) : 0 < v i := (g (f i)).trans_le (by rw [q]; exact h i i)
  let y (i) : Fin (M+1) := ⟨v i - 1,by have := b i; omega⟩
  have s : (∑ i, v i) < M + Fintype.card I := by
    have e : (∑ i, v i) = (∑ i, (y i).val) + Fintype.card I := by
      have a : ∀ j, v j = (y j).val + 1 := by intro j; exact (Nat.sub_add_cancel (pos j)).symm
      exact (Finset.sum_congr rfl (fun j _ ↦ a j)).trans (by simp [Finset.sum_add_distrib])
    by_contra! r
    let t : Grid I M := ⟨y,by omega⟩
    obtain ⟨j,d⟩ := n t
    have m := l j (coord t j) d
    change v j ≤ v j - 1 at m
    have := pos j
    omega
  exact ⟨f,v,q,fun j ↦ ⟨pos _,b _⟩,s,fun j i ↦ ⟨h _ _,near _ (fun a ↦ h a j) s i⟩⟩

end FairMany.Scarf
