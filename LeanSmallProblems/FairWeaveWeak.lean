module

public import LeanSmallProblems.FairWeaveBudget
import Mathlib.Tactic.Linarith

/-! Weak inclusion monotonicity. Efficiency is tested against the
original preferences, allowing ties along proper inclusions. -/
@[expose] public section
namespace FairMany.Weave
open Set Affine
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k n : ℕ} {a c : ℝ}

theorem weak_extend [Nonempty I] (m : ∀ i, Monotone (u i))
    {Z : I → Set G} (z : Feasible Z) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ ∀ i, u i (Z i) ≤ u i (Y i) := by
  classical
  obtain ⟨a⟩ := ‹Nonempty I›
  let val (X : I → Set G) (i) := u i (X i)
  obtain ⟨X,⟨x,g⟩,top⟩ := Set.Finite.exists_maximalFor val
    {X | Feasible X ∧ val Z ≤ val X} (toFinite _) ⟨Z,z,le_rfl⟩
  let Y i := X i ∪ {b | i = a ∧ ∀ j, b ∉ X j}
  have h : val X ≤ val Y := fun i ↦ m i subset_union_left
  refine ⟨Y,⟨?_,?_⟩,?_,g.trans h⟩
  · intro i j b p q
    rcases p with p|⟨e,p⟩ <;> rcases q with q|⟨w,q⟩
    · exact x p q
    · exact False.elim (q i p)
    · exact False.elim (p j q)
    exact e.trans w.symm
  · intro b
    by_cases v : ∃ i, b ∈ X i
    · obtain ⟨i,f⟩ := v
      exact ⟨i,.inl f⟩
    exact ⟨a,.inr ⟨rfl,not_exists.mp v⟩⟩
  intro W w l
  have u' : val X ≤ val W := h.trans l
  exact (top (j := W) ⟨w,g.trans u'⟩ u').trans h

def weakModel (n m k : ℕ) :=
  ∀ u : Fin n → Set (Fin m) → ℕ, (∀ i, Monotone (u i)) → solved u k

noncomputable def plateau (k : ℕ) (A : Set G) : ℕ :=
  if A.ncard ≤ k then 0 else if A.ncard ≤ 2 * k then 1 else 2

theorem weak_failure (hn : 2 ≤ n) (k : ℕ) : ¬ weakModel n (2 * k + 1) k := by
  classical
  let G := Fin (2 * k + 1)
  let u (_ : Fin n) (A : Set G) := plateau k A
  have mono (i) : Monotone (u i) := by
    intro A B h
    have := ncard_le_ncard h
    unfold u plateau
    split_ifs <;> omega
  intro yes
  obtain ⟨Y,y,e,f⟩ := yes u mono
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  obtain ⟨i,only⟩ : ∃ i, ∀ j, j ≠ i → (Y j).ncard ≤ k := by
    by_cases any : ∃ i, k < (Y i).ncard
    · obtain ⟨i,h⟩ := any
      refine ⟨i,fun j ne ↦ ?_⟩
      have t := ncard_le_card (Y i ∪ Y j)
      rw [ncard_union_eq (disjoint_left.mpr fun _ p q ↦ ne (y.1 q p)),Nat.card_fin] at t
      omega
    push Not at any
    exact ⟨⟨0,by omega⟩,fun j _ ↦ any j⟩
  let Z (j : Fin n) : Set G := if j = i then univ else ∅
  have z : Feasible Z := by
    intro a b g x y
    simp [Z] at x y
    exact x.trans y.symm
  have up (j) : u j (Y j) ≤ u j (Z j) := by
    by_cases p : j = i
    · exact mono j (by simp [Z,p])
    simp [u,plateau,only j p]
  have v := e Z z up i
  have big : (Y i).ncard > 2 * k := by
    unfold u plateau at v
    rw [show Z i = univ by simp [Z],ncard_univ,show Nat.card G = 2 * k + 1 from Nat.card_fin _] at v
    split_ifs at v <;> omega
  obtain ⟨j,p⟩ := exists_ne i
  obtain ⟨D,s,r,w⟩ := f i
  have q := w j
  unfold u plateau at q
  rw [ncard_sdiff s] at q
  have := only j p
  split_ifs at q <;> omega

theorem weak_outer (ha : 0 ≤ a) (p : plane weakModel a c) : a = 0 ∧ c ≤ 2 := by
  have bound (n k : ℕ) (h : 2 ≤ n) (v : 0 < k) :
      a * n + c * k < 2 * (k : ℝ) + 1 := by
    by_contra! b
    exact weak_failure h k (p _ _ k (by omega) v (by push_cast; linarith))
  have z : a ≤ 0 := by
    apply per_unit (y := 3 - 2*a - c)
    intro t _
    have q := bound (t+2) 1 (by omega) (by omega)
    push_cast at q
    linarith
  have w : c - 2 ≤ 0 := by
    apply per_unit (y := 1 - 2*a)
    intro t ht
    have q := bound 2 t (by omega) ht
    push_cast at q
    linarith
  exact ⟨le_antisymm z ha,by linarith⟩

theorem weak_base (hc : c ≤ 1) : plane weakModel 0 c := by
  intro n m k hn _ b u v
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have small : m ≤ k := by
    have h : (m : ℝ) ≤ k := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast h
  obtain ⟨Y,y,e,_⟩ := weak_extend v (Z := fun _ ↦ ∅) (by simp [Feasible])
  exact ⟨Y,y,e,fun i ↦ ⟨_,Subset.rfl,(ncard_le_card _).trans (by simpa using small),
    fun j ↦ v j (by simp)⟩⟩

theorem weak_two {m k : ℕ} (small : m ≤ 2 * k) : weakModel 2 m k := by
  classical
  intro u v
  obtain ⟨H,p,best⟩ := Set.Finite.exists_maximalFor (u 0)
    {A : Set (Fin m) | A.ncard ≤ k} (toFinite _) ⟨∅,by simp⟩
  change H.ncard ≤ k at p
  let Z (i : Fin 2) := if i = 0 then H else Hᶜ
  have z : Feasible Z := by
    intro i j g a b
    unfold Z at a b
    split_ifs at a b <;> first | omega | contradiction
  obtain ⟨Y,y,e,h⟩ := weak_extend v z
  refine ⟨Y,y,e,fun i ↦ ?_⟩
  have t := ncard_le_card (Y i)
  rw [Nat.card_fin] at t
  have room := ncard_le_ncard_sdiff_add_ncard (Y i) H
  obtain ⟨A,r,l⟩ := exists_subset_card_eq
    (show (Y i).ncard - k ≤ (Y i \ H).ncard by omega)
  refine ⟨Y i \ A,sdiff_subset,?_,fun j ↦ ?_⟩
  · rw [ncard_sdiff (r.trans sdiff_subset)]; omega
  apply ((v j) (show Y i \ (Y i \ A) ⊆ A by grind)).trans
  apply le_trans _ (h j)
  by_cases f : j = 0
  · subst j
    simp only [Z,ite_true]
    exact le_of_not_gt fun u ↦ u.not_ge (best (j := A) (show A.ncard ≤ k by omega) u.le)
  exact v j (by simp only [Z,ite_eq_right f]; exact fun _ b ↦ (r b).2)

end FairMany.Weave
