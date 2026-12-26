module

public import LeanSmallProblems.FairScaleOrder
public import LeanSmallProblems.FairEnvelopePrice
public import LeanSmallProblems.FairCeilingCost
public import Mathlib.Order.Prod.Lex.Basic

/-! Compare all ways to divide two people's entire stock. The same
complete PO allocation satisfies all these tests. -/
@[expose] public section
namespace FairMany.Scale
open Set Envelope Ceiling

variable {I G R S : Type*} [LinearOrder R] [LinearOrder S] {u : I → Set G → R}
  {w : I → Set G → S} {X : I → Set G} {i j : I} {A : Set G}

def Pair (w : I → Set G → S) (X : I → Set G) :=
  ∀ i j, i ≠ j → ∀ A ⊆ X i ∪ X j, w i (X i) < w i A →
    w j ((X i ∪ X j) \ A) ≤ w i (X i)

structure Choice (u : I → Set G → R) (w : I → Set G → S) (X : I → Set G) : Prop where
  same : ∀ i, Same (u i) (w i)
  part : Partitioned X
  po : Efficient u X
  test : Pair w X

lemma Choice.off (x : Choice u w X) (hu : ∀ i, StrictMono (u i))
    (e : i ≠ j) (a : A ⊂ X j) : w j A ≤ w i (X i) := by
  obtain ⟨z,b,d⟩ := exists_of_ssubset a
  have p : z ∉ X i := fun g ↦ e (x.part.1 g b)
  apply le_trans _ (x.test i j e (insert z (X i)) (insert_subset (Or.inr b) subset_union_left)
    ((x.same i).lt.mp (hu i (ssubset_insert p))))
  apply ((x.same j).strict (hu j)).monotone
  refine fun y g ↦ ⟨Or.inr (a.1 g),?_⟩
  rintro (rfl|h)
  · exact d g
  exact e (x.part.1 h (a.1 g))

variable [Finite G]

theorem optimal [Fintype I] (x : Feasible X)
    (b : ∀ W, Feasible W → cost w X ≤ cost w W) : Pair w X := by
  classical
  intro i j e A s v
  by_contra! high
  obtain ⟨Y,y,p,q,o⟩ := split_stock x e s
  let T := (Finset.univ : Finset I).erase i
  have eq (Z : I → Set G) : cost w Z = price w (w i (Z i)) +
      (price w (w j (Z j)) + ∑ l ∈ T.erase j, price w (w l (Z l))) := by
    unfold cost
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase T _ (by simp [T,e.symm] : j ∈ T)]
  have g : (∑ l ∈ T.erase j, price w (w l (Y l))) =
      ∑ l ∈ T.erase j, price w (w l (X l)) := by
    apply Finset.sum_congr rfl
    intro l h
    simp only [T,Finset.mem_erase] at h
    rw [o l h.2.1 h.1]
  have z := b Y y
  rw [eq,eq,g,p,q] at z
  have := cheaper v
  have := cheaper high
  omega

variable [Finite I] [Nonempty I]

theorem choice (hu : ∀ i, StrictMono (u i)) (s : ∀ i, Same (u i) (w i)) :
    ∃ X, Choice u w X := by
  let := Fintype.ofFinite I
  obtain ⟨Y,y,o⟩ := Set.Finite.exists_minimalFor (cost w) {X | Feasible X}
    (by toFinite_tac) ⟨fun _ ↦ ∅,by simp [Feasible]⟩
  obtain ⟨X,x,c,p,g⟩ := extend hu y
  have best (W) (e : Feasible W) : cost w Y ≤ cost w W :=
    le_of_not_gt fun d ↦ d.not_ge (o (j := W) e d.le)
  have t := optimum_po best X x (fun i ↦ (s i _ _).mp (g i))
  have m (i) : w i (X i) = w i (Y i) := le_antisymm (t i) ((s i _ _).mp (g i))
  have l : cost w X = cost w Y := by simp [cost,m]
  exact ⟨X,s,⟨x,c⟩,p,optimal x (fun W e ↦ l.trans_le (best _ e))⟩

/-- One independent tie priority for each score and person. -/
def refineAt (v : I → Set G → ℕ) (f : ℕ → I → ℕ) (i : I) (A : Set G) : ℕ ×ₗ ℕ :=
  toLex (v i A, f (v i A) i)

variable {v : I → Set G → ℕ} {f : ℕ → I → ℕ} {B : Set G}

omit [Finite I] [Nonempty I] [Finite G] in
lemma compare (h : refineAt v f i A ≤ refineAt v f j B) :
    v i A ≤ v j B ∧ (v i A = v j B → f (v i A) i ≤ f (v j B) j) := by
  rcases Prod.Lex.toLex_le_toLex.mp h with g | ⟨g,z⟩
  · exact ⟨g.le,fun e ↦ (g.ne e).elim⟩
  exact ⟨g.le,fun _ ↦ z⟩

omit [Finite I] [Nonempty I] [Finite G] in
lemma refine_same (s : Same (u i) (v i)) (f : ℕ → I → ℕ) :
    Same (u i) (refineAt v f i) := by
  intro A B
  rw [s A B]
  refine ⟨?_,fun e ↦ (compare e).1⟩
  rintro (e : v i A ≤ v i B)
  apply Prod.Lex.toLex_le_toLex.mpr
  rcases e.eq_or_lt with z|z
  · exact .inr ⟨z,by dsimp only; rw [z]⟩
  exact .inl z

end FairMany.Scale
