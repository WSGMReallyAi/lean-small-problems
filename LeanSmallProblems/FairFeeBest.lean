module

public import LeanSmallProblems.FairFeeHall

/-! The integral net amount has a maximum even though prices are unbounded. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G]

def Gains (u : I → Set G → R) (k : ℕ) :=
  {d : ℕ | ∃ w : G → ℕ, d + ∑ z, w z ≤ ∑ j, rate u k w j}

noncomputable def best (u : I → Set G → R) (k : ℕ) := sSup (Gains u k)

lemma account (hu : ∀ j, StrictMono (u j)) (x : Feasible X)
    (m : ∀ j, Pays (u j) k (X j)) (w : G → ℕ) :
    Nat.card I + ∑ j, rate u k w j + cost w (Free X) ≤ Nat.card G + ∑ z, w z := by
  have t := total w x
  rw [← t,← norm]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ ↦
    (paid_value (benchmark_ne hu (m j)) (joint_rate u k w X x m j)).1) _

lemma Gains.bound (hu : ∀ j, StrictMono (u j)) : BddAbove (Gains u k) := by
  refine ⟨Nat.card G,?_⟩
  rintro d ⟨w,e⟩
  by_cases a : ∃ X, Feasible X ∧ ∀ j, Pays (u j) k (X j)
  · obtain ⟨X,x,m⟩ := a
    have := account hu x m w
    omega
  have t (j) : rate u k w j = 0 := by
    have b : {d : ℕ | ∃ Y, Feasible Y ∧
        (∀ i, Pays (u i) k (Y i)) ∧ value k w (Y j) = d} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro _ ⟨Y,y,g,_⟩
      exact a ⟨Y,y,g⟩
    simp [rate,b]
  simp only [t,Finset.sum_const_zero] at e
  omega

lemma Gains.attained (hu : ∀ j, StrictMono (u j)) : best u k ∈ Gains u k := by
  have a : (Gains u k).Nonempty := ⟨0,fun _ ↦ 0,by simp⟩
  exact Nat.sSup_mem a (Gains.bound hu)

theorem Gains.iff (hu : ∀ j, StrictMono (u j)) : d ∈ Gains u k ↔ d ≤ best u k := by
  constructor
  · exact le_csSup (Gains.bound hu)
  intro g
  obtain ⟨w,h⟩ := Gains.attained (k := k) hu
  exact ⟨w,le_trans (Nat.add_le_add_right g _) h⟩

theorem best_free (hu : ∀ j, StrictMono (u j)) (x : Feasible X)
    (m : ∀ j, Pays (u j) k (X j)) :
    Nat.card I + best u k + (Free X).ncard ≤ Nat.card G := by
  obtain ⟨w,h⟩ := Gains.attained (k := k) hu
  have t := account hu x m w
  unfold cost at t
  omega

end FairMany.Fee
