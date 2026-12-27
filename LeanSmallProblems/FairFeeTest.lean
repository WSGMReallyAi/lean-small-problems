module

public import LeanSmallProblems.FairFeeValue

/-! One affine test with the exceptional equality line identified. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

variable [Fintype I] [Fintype G] [Nonempty I]

theorem Joint.test (c : Joint u k p w) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (a : Nat.card G + ∑ z, w z ≤ Nat.card I + k + ∑ j, p j)
    (m : Nat.card G + ∑ z, w z = Nat.card I + k + ∑ j, p j →
      Nat.card G ≤ Nat.card I + 2 * k) : Solution u k := by
  by_contra n
  obtain ⟨F,b⟩ := Ceiling.obstruction hu h n
  have r : Rule u F p w k := by
    refine ⟨b.toBase,?_,?_,h,by omega⟩
    · intro X x g i
      exact paid_value (Axis.positive b.pos g i) (c X x (b.pay g) i)
    intro X x g i e t
    exact value_marked (c X x (b.pay g) i) e t
  obtain ⟨W,y,g⟩ := b.att
  obtain ⟨_,_,_,_,e⟩ := r.next hu n y g
  exact n (r.solve hu (m (by omega)))

theorem Joint.affine {a' b' : ℝ} (c : Joint u k p w) (hu : ∀ j, StrictMono (u j))
    (h : 0 < k) (m : (Nat.card G : ℝ) ≤ a' * Nat.card I + b' * k)
    (s : (a' - 1) * Nat.card I + (b' - 1) * k + ((∑ z, w z : ℕ) : ℝ) <
      ((∑ j, p j : ℕ) : ℝ) + slackUnit (k + ∑ z, w z) (∑ j, p j)) :
    Solution u k := by
  have z : (Nat.card G : ℝ) + ((∑ l, w l : ℕ) : ℝ) <
      (Nat.card I : ℝ) + k + ((∑ j, p j : ℕ) : ℝ) +
        slackUnit (k + ∑ l, w l) (∑ j, p j) := by linarith
  have v : Nat.card G + ∑ l, w l < Nat.card I + k + (∑ j, p j) +
      slackUnit (k + ∑ l, w l) (∑ j, p j) := by exact_mod_cast z
  unfold slackUnit at v
  apply c.test hu h
  · split at v <;> omega
  intro d
  split at v <;> omega

theorem Joint.twice (c : Joint u k p w) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (a : Nat.card G + ∑ z, w z ≤ Nat.card I + k + ∑ j, p j)
    (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := c.test hu h a (fun _ ↦ m)

end FairMany.Fee
