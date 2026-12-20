module

public import LeanSmallProblems.FairJointLimit

/-! For single observers the entire family, even with repetitions, can be
compressed to one worst failed origin per agent. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R T : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] {k q : ℕ}

def lost (k : ℕ) (u : I → Set G → R) (i : I) (X : I → Set G) :=
  Feasible X ∧ live X = univ ∧ ∃ j, ¬ Pass u X j {i} k

def shields (k : ℕ) (u : I → Set G → R) (Y : I → Set G) :=
  ∀ i X, lost k u i X → u i (X i) < u i (Y i)

theorem worst (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + q) (h : (Nat.card I - 2) * (q + 1 - k) ≤ k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ shields k u Y := by
  classical
  have : Nonempty I := (Nat.card_pos_iff.mp (show 0 < Nat.card I by omega)).1
  by_cases any : ∃ i X, lost k u i X
  · obtain ⟨i₀,X₀,l₀⟩ := any
    have pick (i : I) : ∃ a X, lost k u a X ∧
        ∀ Z, lost k u i Z → a = i ∧ u i (Z i) ≤ u i (X i) := by
      by_cases e : ∃ X, lost k u i X
      · obtain ⟨X,l,b⟩ := Set.Finite.exists_maximalFor (fun Z ↦ u i (Z i))
          {Z | lost k u i Z} (toFinite _) e
        exact ⟨i,X,l,fun Z z ↦ ⟨rfl,le_of_not_gt fun t ↦ t.not_ge (b (j := Z) z t.le)⟩⟩
      exact ⟨i₀,X₀,l₀,fun Z z ↦ False.elim (e ⟨Z,z⟩)⟩
    choose a X l b using pick
    choose j fail using fun i ↦ (l i).2.2
    let := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card] at h
    obtain ⟨Y,y,e,v,g⟩ := many m n size (by rwa [← Nat.card_eq_fintype_card]) h X
      (fun i ↦ (l i).1) (fun i ↦ (l i).2.1) j (fun i ↦ {a i}) fail
    refine ⟨Y,y,e,v,fun i Z z ↦ (b i Z z).2.trans_lt ?_⟩
    obtain ⟨w,t,d⟩ := g i
    rw [mem_singleton_iff,(b i Z z).1] at t
    subst w
    exact d
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨Y,y,e,v,_⟩ := peak m (mem_univ i) (by rw [ncard_univ]; omega)
  exact ⟨Y,y,e,v,fun i X z ↦ False.elim (any ⟨i,X,z⟩)⟩

theorem ordinary (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + q) (h : (Nat.card I - 2) * (q + 1 - k) ≤ k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ EF k u Y := by
  obtain ⟨Y,y,e,v,z⟩ := worst m n size h
  refine ⟨Y,y,e,v,fun i j ↦ ?_⟩
  by_contra bad
  apply (lt_irrefl (u i (Y i)))
  refine z i Y ⟨y.1,v,j,?_⟩
  rintro ⟨D,d,c,a⟩
  exact bad ⟨D,d,c,a i rfl⟩

theorem singleton_family (m : ∀ i, StrictMono (u i)) (n : 3 ≤ Nat.card I)
    (size : Nat.card G = Nat.card I + q) (h : (Nat.card I - 2) * (q + 1 - k) ≤ k)
    (a : T → I) (X : T → I → Set G) (l : ∀ t, lost k u (a t) (X t)) :
    raised univ (fun t ↦ {a t}) u (fun t ↦ utility u (X t)) := by
  obtain ⟨Y,y,e,v,z⟩ := worst m n size h
  exact ⟨Y,y,e,v,fun t ↦ ⟨a t,rfl,z _ _ (l t)⟩⟩

theorem worst_iff (n : 3 ≤ Nat.card I) (size : Nat.card G = Nat.card I + q) :
    (∀ u : I → Set G → ℕ, (∀ i, StrictMono (u i)) →
      ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ shields k u Y) ↔
      (Nat.card I - 2) * (q + 1 - k) ≤ k := by
  refine ⟨fun h ↦ le_of_not_gt fun over ↦ ?_,fun b _ m ↦ worst m n size b⟩
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at over
  obtain ⟨w,X,j,m,l,bad⟩ := obstruction (by rwa [← Nat.card_eq_fintype_card])
    (Function.Embedding.refl I) size over
  obtain ⟨Y,y,e,v,z⟩ := h (fun _ ↦ w) (fun _ ↦ m)
  exact bad ⟨Y,y,e,v,fun t ↦ ⟨t,rfl,z t (X t) ⟨(l t).1.1,(l t).2.2.1,j t,(l t).2.2.2⟩⟩⟩

end FairMany.Atlas.Joint
