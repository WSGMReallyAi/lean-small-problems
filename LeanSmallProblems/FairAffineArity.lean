module

public import LeanSmallProblems.FairAffinePivot
public import LeanSmallProblems.FairAffineInfinite
public import LeanSmallProblems.FairAffineSlope

/-! One, two and infinite tests at fixed sizes. -/
@[expose] public section
namespace FairMany.Atlas.Joint
variable {I G T : Type*} [Finite I] [Finite G] {k d : ℕ}

theorem one_test [Nonempty T] [Subsingleton T] : guarantee I G T k :=
  fun _ m _ x l _ _ f ↦ single m x l f

theorem two_tests [Fintype T] (r : Fintype.card T = 2)
    (n : 2 ≤ Nat.card I) (size : Nat.card G = Nat.card I + k + d) (hk : 0 < k) :
    guarantee I G T k ↔ d ≤ 3 * k + 1 := by
  let e : T ≃ Bool := Fintype.equivOfCardEq (by simp [r])
  have : Nonempty T := ⟨e.symm true⟩
  have z : guarantee I G T k ↔ guarantee I G Bool k :=
    ⟨pull e.symm.toEmbedding,pull e.toEmbedding⟩
  rw [z,two_iff n (q := k + d) (by omega) hk]; omega

theorem infinite_phase [Infinite T] (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d)
    (away : Nat.card I ≠ 2 + k / (d + 1) ∨ (d + 1) / 2 ≤ k % (d + 1)) :
    guarantee I G T k ↔ Nat.card I ≤ 2 + k / (d + 1) := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  rw [infinite_iff (by omega : Nat.card I ≤ Nat.card G),phase n size away]

end FairMany.Atlas.Joint
