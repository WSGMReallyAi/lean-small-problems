module

public import LeanSmallProblems.FairFrontier

/-! Three-agent consequences of the fixed-population bound. -/

@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k r : ℕ}

omit [Finite I] in
private lemma three_nonempty (n : Nat.card I = 3) : Nonempty I :=
  Nat.card_pos_iff.mp (by omega) |>.1

/-- Closed sufficient bound for every positive budget, including the
first three budgets covered by the earlier estimate. -/
theorem three_guarantee (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (hk : 0 < k)
    (m : Nat.card G ≤ min (3 + 2 * k) ((3 * k + 10) / 2)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  let := three_nonempty n
  by_cases small : k = 1
  · subst k
    obtain ⟨Y,hy,full,po,h⟩ := extra_goods (k := 1) (by omega) (by omega) hu
    exact ⟨Y,⟨hy,full⟩,po,h⟩
  exact frontier_fixed (r := (k + 2) / 2) hu n.ge hk
    (by omega) (by rw [n]; omega) (by omega)

/-- The even-budget boundary, now with smaller instances included. -/
theorem three_boundary (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (m : Nat.card G ≤ 3 * r + 2)
    (e : k + 2 = 2 * r) (hr : 3 ≤ r) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  three_guarantee hu n (by omega) (by omega)

theorem eleven_goods (hu : ∀ l, StrictMono (u l))
    (n : Nat.card I = 3) (m : Nat.card G ≤ 11) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 4 u Y :=
  three_guarantee hu n (by omega) m

theorem three_weak (hu : ∀ l, Monotone (u l))
    (n : Nat.card I = 3) (hk : 0 < k)
    (m : Nat.card G ≤ min (3 + 2 * k) ((3 * k + 10) / 2)) :
    ∃ Y, Partitioned Y ∧ WeakEfficient u Y ∧ UniformEF k u Y := by
  let := three_nonempty n
  obtain ⟨Y,p,po,h⟩ := three_guarantee (fun l ↦ FairDivision.refineValue.strict (hu l)) n hk m
  exact ⟨Y,p,transfer_weak po h⟩

theorem three_corners (n : Nat.card I = 3) (hk : 0 < k)
    (m : Nat.card G ≤ min (3 + 2 * k) ((3 * k + 10) / 2)) :
    Passes (I := I) (G := G) (Common fun _ D ↦ D.ncard ≤ k) := by
  let := three_nonempty n
  exact (uniform_cover_iff k).mpr fun _ hu ↦ three_guarantee hu n hk m

end FairMany
