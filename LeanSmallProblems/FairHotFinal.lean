module

public import LeanSmallProblems.FairHotDeficit

/-! The two coefficients and the matching consequences at every small-bundle level. -/
@[expose] public section
namespace FairMany.Hot
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}

variable [Finite I] [Finite G] [Nonempty I]

theorem affine {a' b' : ℝ} (hu : ∀ j, StrictMono (u j)) (h : 0 < k) (p : 0 < b)
    (c : Hits u k b D U) (m : (Nat.card G : ℝ) ≤ a' * Nat.card I + b' * k)
    (s : D = univ → (a' - 1) * Nat.card I + (b' - 2) * k < 1)
    (t : (a' - 1) * Nat.card I + (b' - 1) * k <
      (b : ℝ) * ((D.ncard : ℝ) - U.ncard) + 1) : Solution u k := by
  apply any_group hu h p c
  · intro e
    have v : (Nat.card G : ℝ) < (Nat.card I : ℝ) + 2 * k + 1 := by linarith [s e]
    exact Nat.le_of_lt_succ (by exact_mod_cast v)
  have v : (Nat.card G : ℝ) + b * (U.ncard : ℝ) <
      (Nat.card I : ℝ) + k + b * (D.ncard : ℝ) + 1 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast v)

theorem singletons (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (s : Nat.card G + (GoodFor u k univ).ncard ≤ 2 * Nat.card I + k) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  apply any_group hu h (show 0 < (1 : ℕ) by omega) (single_hit hu univ k) (fun _ ↦ m)
  rw [ncard_univ,one_mul,one_mul]
  omega

theorem no_shortage (c : Tags u k b P) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (z : 0 < b) (l : b ≤ k) (m : Nat.card G ≤ Nat.card I + k + b)
    (n : ¬ Solution u k) : ∃ f : I → G, Function.Injective f ∧ ∀ j, f j ∈ P j := by
  have r := c.deficit hu h z l m n
  rw [Nat.div_eq_of_lt (show b - 1 < b by omega)] at r
  have a : Access.Hall P (fun _ ↦ 1) := fun S ↦ (r S).trans (by simp)
  obtain ⟨W,w,g,e⟩ := Access.hall_iff.mp a
  choose f t using fun i ↦ ncard_eq_one.mp (e i)
  have v (i) : f i ∈ W i := by rw [t]; exact mem_singleton _
  exact ⟨f,fun i j d ↦ w (v i) (d.symm ▸ v j),fun j ↦ g _ (v j)⟩

theorem match_singletons (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (l : d ≤ k) (m : Nat.card G ≤ Nat.card I + k + d) (n : ¬ Solution u k) :
    ∃ f : I → G ⊕ Fin (d - 1), Function.Injective f ∧
      ∀ i y, f i = .inl y → Pays (u i) k {y} := by
  have t : Tags u k 1 (fun i ↦ {y | Pays (u i) k {y}}) := by
    intro i A a e
    obtain ⟨z,rfl⟩ := ncard_eq_one.mp (e.antisymm
      ((ncard_pos (by toFinite_tac)).mpr (benchmark_ne hu a)))
    exact ⟨z,rfl,a⟩
  have a := t.assign hu h (by omega) l m n
  rw [Nat.div_one] at a
  exact a

end FairMany.Hot
