module

public import LeanSmallProblems.FairColdThree

/-! Pareto efficiency at a prescribed total reserve. No upper bound
on the size of any one package and no ceiling at the floors. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

structure Stage (u : I → Set G → R) (r : ℕ) (W : I → Set G) : Prop where
  feasible : Feasible W
  left : (Free W).ncard = r
  live : ∀ i, u i ∅ < u i (W i)
  best : ∀ Y, Feasible Y → Meets u W Y → r ≤ (Free Y).ncard → Meets u Y W

lemma Stage.nonempty (w : Stage u r W) (i) : (W i).Nonempty := by
  by_contra! y
  have := w.live i
  rw [y] at this
  exact lt_irrefl _ this

lemma Stage.strict (w : Stage u r W) (y : Feasible Y) (m : Meets u W Y)
    (h : u i (W i) < u i (Y i)) : (Free Y).ncard < r :=
  lt_of_not_ge fun a ↦ h.not_ge (w.best _ y m a i)

variable [Finite G]

lemma one_more (x : Feasible X) (hu : ∀ i, StrictMono (u i)) (i : I)
    (d : r < (Free X).ncard) :
    ∃ Y, Feasible Y ∧ Meets u X Y ∧ u i (X i) < u i (Y i) ∧ r ≤ (Free Y).ncard := by
  obtain ⟨a,f⟩ := (ncard_pos (by toFinite_tac)).mp (Nat.lt_of_le_of_lt (Nat.zero_le _) d)
  have g := hu i (ssubset_insert (f i))
  have s : insert a (X i) ⊆ X i ∪ Free X := insert_subset (Or.inr f) subset_union_left
  obtain ⟨Y,y,m,n,_,_,e⟩ := Space.put (F := X) x s (fun _ _ ↦ le_rfl) g.le
  rw [ncard_insert_of_notMem (f i)] at e
  exact ⟨Y,y,m,by rwa [n],by omega⟩

variable [Nonempty I]

theorem Stage.cap (w : Stage u r W) (hu : ∀ i, StrictMono (u i)) : Space.Cap u W r := by
  intro Y y m
  by_contra! h
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨Z,z,p,g,t⟩ := one_more y hu i h
  exact ((m i).trans_lt g).not_ge (w.best _ z (fun j ↦ (m j).trans (p j)) t i)

theorem Stage.level (w : Stage u r W) (hu : ∀ i, StrictMono (u i)) :
    Domain.L u W univ ∅ ∅ r ∧ Domain.Height u W univ univ ∅ r 0 := by
  have b : Meets u W W := fun _ ↦ le_rfl
  refine ⟨Domain.all_stock.mpr ⟨⟨W,w.feasible,b,w.left.ge⟩,w.cap hu⟩,?_,?_⟩
  · exact ⟨W,Domain.all_pay.mpr ⟨w.feasible,b⟩,fun _ ↦ trivial,Nat.zero_le _,w.left.ge⟩
  rintro h ⟨X,x,_,l,a⟩
  obtain ⟨f,m⟩ := Domain.all_pay.mp x
  have e : Domain.gains u W (univ ∩ univ) X = ∅ := by
    ext i
    exact iff_of_false (fun g ↦ g.2.not_ge (w.best _ f m a i)) (by simp)
  rwa [e,ncard_empty] at l

variable [Finite I]

theorem choose_stage (hu : ∀ i, StrictMono (u i)) (x : Feasible X)
    (v : ∀ i, u i ∅ < u i (X i)) (e : r ≤ (Free X).ncard) :
    ∃ W, Stage u r W ∧ Meets u X W := by
  let value (Z : I → Set G) := fun i ↦ u i (Z i)
  obtain ⟨W,⟨f,g,h⟩,o⟩ := Set.Finite.exists_maximalFor value
    {W | Feasible W ∧ Meets u X W ∧ r ≤ (Free W).ncard} (by toFinite_tac)
    ⟨X,x,fun _ ↦ le_rfl,e⟩
  have b (Y) (y : Feasible Y) (m : Meets u W Y) (l : r ≤ (Free Y).ncard) : Meets u Y W :=
    o (j := Y) ⟨y,fun i ↦ (g i).trans (m i),l⟩ m
  refine ⟨W,⟨f,le_antisymm ?_ h,fun i ↦ (v i).trans_le (g i),b⟩,g⟩
  by_contra! d
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  obtain ⟨Y,y,m,z,t⟩ := one_more f hu i d
  exact z.not_ge (b _ y m t i)

theorem exists_stage (hu : ∀ i, StrictMono (u i))
    (e : Nat.card I + r ≤ Nat.card G) : ∃ W, Stage u r W := by
  obtain ⟨f,_,b,_⟩ := pool_exists u (show Nat.card I ≤ Nat.card G by omega)
  let X (j) : Set G := {f j}
  have x : Feasible X := fun _ _ _ a b' ↦ b
    ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp b'))
  have v : ∀ j, u j ∅ < u j (X j) := fun j ↦ hu j (empty_ssubset.mpr (singleton_nonempty _))
  have z := Cold.receipt (T := univ) x (fun j _ ↦ ncard_singleton (f j))
    (fun _ h ↦ False.elim (h (mem_univ _)))
  rw [ncard_univ,mul_one] at z
  obtain ⟨W,w,_⟩ := choose_stage hu x v (r := r) (by omega)
  exact ⟨W,w⟩

end FairMany.Retain
