module

public import LeanSmallProblems.FairWeaveLimit

/-! A simultaneous constraint on all the rows of the Pareto family.
Tests are chosen after the family and may have arbitrary index type. -/
@[expose] public section
namespace FairMany.Weave
open Set Atlas Atlas.Joint Deletion
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {k d t : ℕ}

def misses (u : I → Set G → R) (Y : I → I → Set G) (X : I → Set G) (O : Set I) :=
  {a | ¬ ∃ i ∈ O, u i (X i) < u i (Y a i)}

/-- Each index is a designated person. Repetitions among the outcomes
are allowed. The size counts indices, even for coincident outcomes. -/
theorem rows (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (ht : 0 < t)
    (cost : (Nat.card I - 2) * (d + 1) + t ≤ k + 1) :
    ∃ Y : I → I → Set G, (∀ a, Partitioned (Y a) ∧ Efficient u (Y a) ∧ live (Y a) = univ) ∧
      ∀ X, Feasible X → live X = univ → ∀ j O, ¬ Pass u X j O k →
      (∀ a ∈ misses u Y X O, narrow k t u a X j O) ∧
      (misses u Y X O).ncard * (t - 1) + (X j).ncard ≤ k + d + 1 := by
  choose Y y p l h using isolate m n size ht cost
  refine ⟨Y,fun a ↦ ⟨y a,p a,l a⟩,?_⟩
  intro X x v j O bad
  have w (a) (e : a ∈ misses u Y X O) := (h a _ x v j O bad).resolve_left e
  have off : j ∉ misses u Y X O := fun b ↦ by
    obtain ⟨_,_,_,_,_,ne,_⟩ := w j b
    exact ne rfl
  have lo (a) (e : a ∈ misses u Y X O) : t - 1 < (X a).ncard := by
    obtain ⟨_,_,_,_,g,_⟩ := w a e
    omega
  have bill := ledger x v lo j
  rw [sdiff_singleton_eq_self off] at bill
  exact ⟨w,by omega⟩

def charge (k d t v : ℕ) := if k + t < v then k + d + 1 - v else 0

theorem charged {T : Type*} [Fintype T] (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + k + d) (ht : 2 ≤ t)
    (cost : (Nat.card I - 2) * (d + 1) + t ≤ k + 1)
    {X : T → I → Set G} {j : T → I} {O : T → Set I}
    (x : ∀ e, Feasible (X e)) (l : ∀ e, live (X e) = univ)
    (bad : ∀ e, ¬ Pass u (X e) (j e) (O e) k)
    (cheap : (∑ e, charge k d t (X e (j e)).ncard) < Nat.card I * (t - 1)) :
    raised univ O u (fun e i ↦ u i (X e i)) := by
  classical
  obtain ⟨Y,y,h⟩ := rows m n size (by omega : 0 < t) cost
  let S (e) := misses u Y (X e) (O e)
  have price (e) : (S e).ncard * (t - 1) ≤ charge k d t (X e (j e)).ncard := by
    obtain ⟨w,c⟩ := h _ (x e) (l e) _ _ (bad e)
    unfold charge S
    split
    · omega
    rename_i notbig
    have z : S e = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a r
      obtain ⟨_,_,f,b,_⟩ := w a r
      omega
    rw [show misses u Y (X e) (O e) = ∅ from z,ncard_empty,zero_mul]
  have debt := Finset.sum_le_sum (s := Finset.univ) (fun e _ ↦ price e)
  rw [← Finset.sum_mul] at debt
  have lt := (Nat.mul_le_mul_right (t - 1) (ncard_iUnion_le_of_fintype S)).trans_lt
    (debt.trans_lt cheap)
  obtain ⟨a,good⟩ := not_forall.mp (show ¬ ∀ a, a ∈ ⋃ e, S e from fun f ↦ by
    rw [eq_univ_of_forall f,ncard_univ] at lt
    omega)
  exact ⟨Y a,(y a).1,(y a).2.1,(y a).2.2,fun e ↦
    by_contradiction fun f ↦ good (mem_iUnion.mpr ⟨e,f⟩)⟩

end FairMany.Weave
