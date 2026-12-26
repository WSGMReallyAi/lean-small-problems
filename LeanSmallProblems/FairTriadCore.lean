module

public import LeanSmallProblems.FairTriadProject
public import LeanSmallProblems.FairTriadPeel

/-! All obstructions must coexist on a single minimal coalition.
Its common stock and all its projected floors are independent of d. -/
@[expose] public section
namespace FairMany.Triad
open Set Growing
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k : ℕ} {S : Set I} {P : Set G}

/-- Every smaller group must have a transfer across its boundary
or a residual claimed within S but only outside the smaller group. -/
def linked (u : I → Set G → R) (k : ℕ) (M : I → I → Set G) (S : Set I) :=
  ∀ T, T ⊂ S → T.Nonempty →
    (∃ i ∈ T, ∃ l ∈ T, ∃ x ∈ Items (M i) T, x ∉ Items (M l) T) ∨
    ∃ i ∈ T, ∃ A ⊆ M i i, A.ncard + k = (M i i).ncard ∧
      (∀ j ∈ T, u j A ≤ u j (M i j)) ∧ ∃ j ∈ S \ T, u j (M i j) < u j A

structure Restrictions (u : I → Set G → R) (k : ℕ) (F : I → Set G) (d : ℕ) : Prop where
  stuck : ¬ Local.actual u k d
  dense : ∀ Q : Set G, d + 2 ≤ Q.ncard → ∃ A ⊆ Q, FloorDemand u F d A
  kernel : ∀ Q, Local.calm u F d Q → Q.ncard = d + 1 →
    ∃ L : Set G, L.ncard = d ∧ ∀ U, Local.calm u F d U → U.ncard = d + 1 → L ⊆ U
  pack : ∀ p : ℕ, 2 ≤ p → ∀ Q : Set G, p * d + 1 ≤ Q.ncard →
    ∃ T ⊆ Local.layer u F d Q, T.ncard = p ∧ T.PairwiseDisjoint id

lemma combine [Nonempty I] (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    {F : I → Set G} {M : I → I → Set G} (h : Schedule u k F M)
    {d : ℕ} (hd : 3 ≤ d) (size : Nat.card G ≤ Nat.card I + k + d) :
    Restrictions u k F d := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨?_,Local.dense h hu hk size hd i,
    fun _ a b ↦ Local.common_kernel h hu hk size hd a b i,Local.packing h hu hk size hd i⟩
  intro a
  obtain ⟨w,g⟩ := Local.actual_iff.mp a
  exact Local.excludes_rows hu hk size hd w g h

/-- All the displayed conclusions refer to the same original rows,
the same coalition and the same projected schedule. Projection need
not preserve nonexistence of a fair allocation by itself. -/
theorem core [Nonempty I] (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (m : Nat.card G ≤ Nat.card I + 2 * k)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    5 ≤ k ∧ ∃ F M, Schedule u k F M ∧ ∃ (S : Set I) (P : Set G),
      4 ≤ S.ncard ∧ P.ncard ≤ S.ncard + 2 * k ∧
      (∀ i ∈ S, Items (M i) S = P) ∧ internal u k M S ∧ linked u k M S ∧
      ∃ D, Schedule (localValue u S P) k D (fun i : S ↦ localRow S P (M i.val)) ∧
        ∀ d, 3 ≤ d → P.ncard ≤ S.ncard + k + d → Restrictions (localValue u S P) k D d := by
  have five : 5 ≤ k := by_contradiction fun t ↦ no (twice_four hu hk (by omega) m)
  obtain ⟨F,M,h⟩ := schedule_exists hu no
  let family := {S : Set I | S.Nonempty ∧ internal u k M S ∧ ∃ P, ∀ i ∈ S, Items (M i) S = P}
  have init : (univ : Set I) ∈ family := by
    refine ⟨univ_nonempty,?_,univ,fun i _ ↦ eq_univ_of_forall ?_⟩
    · intro i _ A a c
      have g := threat (fun j ↦ le_refl (u j (M i j))) (h.row i).bad
        (show (M i i).ncard = k + A.ncard by omega) a le_rfl
      unfold Safe at g
      push Not at g
      obtain ⟨q,z⟩ := g
      exact ⟨q,mem_univ _,z⟩
    intro x
    obtain ⟨j,v⟩ := (h.row i).part.2 x
    exact ⟨j,mem_univ _,v⟩
  obtain ⟨S,⟨ne,c,P,e⟩,mn⟩ := Set.Finite.exists_minimalFor id family (toFinite _) ⟨_,init⟩
  obtain ⟨i,b⟩ := ne
  have : Nonempty S := ⟨⟨i,b⟩⟩
  have bound := stock_size (h.row i).part.1 (Local.occupied h hu hk i) (e i b) m
  obtain ⟨D,g⟩ := project hu h e c
  have grow : ∀ j, StrictMono (localValue u S P j) := by
    intro j A B v
    exact hu _ ⟨image_mono v.1,fun t ↦ v.2 ((image_subset_image_iff Subtype.val_injective).mp t)⟩
  have n := at_least_four grow (by omega : 3 ≤ k) bound g
  rw [Nat.card_coe_set_eq] at n
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at bound
  refine ⟨five,F,M,h,S,P,n,bound,e,c,?_,D,g,fun d z q ↦ combine grow hk g z (by
    rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq]; exact q)⟩
  intro T sub pos
  by_cases w : internal u k M T
  · left
    by_contra! stop
    obtain ⟨j,a⟩ := pos
    apply sub.2
    exact mn (j := T) ⟨⟨j,a⟩,w,Items (M j) T,fun l v ↦ Subset.antisymm
      (fun x y ↦ stop l v j a x y) (fun x y ↦ stop j a l v x y)⟩ sub.1
  right
  unfold internal at w
  push Not at w
  obtain ⟨j,a,A,v,y,t⟩ := w
  obtain ⟨q,z,r⟩ := c j (sub.1 a) A v y
  exact ⟨j,a,A,v,y,t,q,⟨z,fun p ↦ r.not_ge (t q p)⟩,r⟩

end FairMany.Triad
