module

public import LeanSmallProblems.FairJointSmall

/-! Population-independent phase diagram for a prescribed number of
failed group checks. Includes supply below the number of agents. -/
@[expose] public section
namespace FairMany.Atlas.Joint
variable {T : Type} [Fintype T] {k Q : ℕ}

def across (T : Type) (k Q : ℕ) :=
  ∀ (I G : Type) [Finite I] [Finite G] [Nonempty I],
    Nat.card G ≤ Nat.card I + Q → guarantee I G T k

theorem across_many (r : 3 ≤ Fintype.card T) (hk : 0 < k) :
    across T k Q ↔ Q + 1 ≤ k + k / (Fintype.card T - 2) := by
  constructor
  · intro a
    have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
    have size : Nat.card (Fin (Nat.card T + Q)) = Nat.card T + Q := Nat.card_fin _
    exact (scale r ((Nat.card_eq_fintype_card (α := T)).symm.le) size).mp (a _ _ size.le)
  intro cap I G _ _ _ size u m X x l j O f
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  have lo := room x l
  let q := Nat.card G - Nat.card I
  have z : Nat.card G = Nat.card I + q := by unfold q; omega
  by_cases n : 3 ≤ Nat.card I
  · apply many m n z r _ X x l j O f
    rw [Nat.mul_comm,← Nat.le_div_iff_mul_le (by omega : 0 < Fintype.card T - 2)]
    rw [Nat.sub_le_iff_le_add,Nat.add_comm (k / _)]
    exact (Nat.add_le_add_right (show q ≤ Q by omega) 1).trans cap
  have le := Nat.div_le_self k (Fintype.card T - 2)
  exact small_population m (by omega) z hk (by omega) x l f

theorem across_two (hk : 0 < k) :
    across Bool k Q ↔ Q ≤ 4 * k + 1 := by
  constructor
  · intro a
    have size : Nat.card (Fin (2 + Q)) = Nat.card Bool + Q := by simp
    exact (two_iff (by simp) size hk).mp (a _ _ size.le)
  intro h I G _ _ _ size u m X x l j O f
  have lo := room x l
  obtain ⟨i,_,ne,_⟩ := outside (f true)
  have n := Set.ncard_le_card ({i,j true} : Set I)
  rw [Set.ncard_pair ne] at n
  exact double m n (q := Nat.card G - Nat.card I) (by omega) (fun _ ↦ k)
    (fun _ ↦ hk) (by omega) X x l j O f

omit [Fintype T] in
theorem across_single [Nonempty T] [Subsingleton T] : across T k Q :=
  fun _ _ _ _ _ _ _ m _ x l _ _ f ↦ single m x l f

/-- At the original slope two, the first incompatible arity is three,
uniformly for every positive deletion budget. -/
theorem at_two (hk : 0 < k) :
    across Bool k (2 * k) ∧ ¬ across (Fin 3) k (2 * k) := by
  rw [across_two hk,across_many (by simp) hk]
  simp
  omega

end FairMany.Atlas.Joint
