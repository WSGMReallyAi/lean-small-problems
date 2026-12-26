module

public import LeanSmallProblems.FairBalanceTree

/-! A common base of held items and its recipient-specific subsets.
Intersecting the latter is exactly what prevents delivering a residual
by choosing either the reference or the new package for everyone else. -/
@[expose] public section
namespace FairMany.Retain
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F W X Y V P Q : I → Set G} {i j q : I} {D E S T U : Set I}
  {Z A B : Set G} {m n k h d r s t : ℕ}

open Swap

def Path (W X : I → Set G) (i : I) (T : Set I) :=
  Force W X T {i}

def Gate (W X : I → Set G) (i : I) (T : Set I) :=
  Held W X {i} (Path W X i T)

def Blocked (u : I → Set G → R) (W X : I → Set G) (k : ℕ) (i : I) :=
  ∀ q A, Scale.Claim u X k q i A → (A ∩ Gate W X i {q}).Nonempty

lemma path_root : i ∈ Path W X i T := force_start rfl

lemma path_cut (a : i ∉ T) : Disjoint (Path W X i T) T :=
  force_avoid (disjoint_singleton_left.mpr a)

lemma gate_eq : Gate W X i T = X i ∩ Items W (Path W X i T) := by
  rw [Gate,Held,single_items]

lemma gate_sub : Gate W X i T ⊆ X i := by rw [gate_eq]; exact inter_subset_left

lemma gate_antitone (a : i ∉ T) (t : U ⊆ T) :
    Gate W X i T ⊆ Gate W X i U := by
  rintro _ ⟨g,j,d,e⟩
  exact ⟨g,j,(force_mono t (disjoint_singleton_left.mpr a) d).1,e⟩

lemma gate_avoid (w : Feasible W) (a : i ∉ T) :
    Disjoint (Gate W X i T) (Items W T) :=
  (items_dis w (path_cut a)).mono_left inter_subset_right

lemma gate_plan (w : Feasible W) (x : Feasible X) (a : i ∉ T)
    (s : Internal P T) (t : Items P T ⊆ X i)
    (v : Disjoint (Items P T) (Gate W X i T)) :
    ∃ Y, Plan W X P T (Path W X i T) Y := by
  apply Split.plan _ w x
  refine ⟨path_cut a,s,disjoint_left.mpr (fun _ p h ↦
    disjoint_left.mp v p (gate_eq.symm ▸ (show _ ∈ X i ∩ Items W (Path W X i T) from
      ⟨t p,h⟩))),?_,closed_iff.mp force_closed⟩
  rw [disjoint_left]
  rintro z p ⟨j,d,y⟩
  exact d (Or.inl (x (t p) y ▸ path_root))

theorem gate_iff (w : Feasible W) (x : Feasible X) (b : i ≠ q)
    (p : A ⊆ X i) (h : A.Nonempty) :
    Disjoint A (Gate W X i {q}) ↔
      ∃ D Y, Disjoint D {q} ∧ Plan W X (fun _ ↦ A) {q} D Y := by
  constructor
  · intro a
    have t : Internal (fun _ ↦ A) {q} :=
      fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
    obtain ⟨Y,y⟩ := gate_plan w x (show i ∉ ({q} : Set I) from b) t
      (by rwa [single_items]) (by rwa [single_items])
    exact ⟨_,Y,path_cut b,y⟩
  rintro ⟨D,Y,d,y⟩
  obtain ⟨_,_,c,g,_⟩ := split_iff.mp (y.split d)
  have l : Path W X i {q} ⊆ D := by
    apply force_in d _ c
    obtain ⟨z,e⟩ := h
    exact singleton_subset_iff.mpr (g ⟨⟨z,p e,by rwa [single_items]⟩,b⟩)
  have a := (y.split d).2.2.1
  rw [single_items] at a
  exact a.mono_right fun _ v ↦ by obtain ⟨j,t,r⟩ := v.2; exact ⟨j,l t,r⟩

variable [Finite I] [Finite G]

theorem gate_count (w : Feasible W) (x : Feasible X) (e : ∀ j, (W j).Nonempty)
    (a : i ∉ T) :
    (Gate W X i T).ncard + (Free W).ncard + Nat.card I +
      Excess W (Path W X i T)ᶜ + Loss W X {i} (Path W X i T) = Nat.card G + 1 := by
  simpa [Gate,Path] using force_count w x e (disjoint_singleton_left.mpr a)

/-- Every way to actually get around a gate has the same lower reserve bound. -/
theorem bypass (hu : ∀ l, StrictMono (u l)) (w : Feasible W) (x : Feasible X)
    (e : ∀ j, u j ∅ < u j (W j)) (g : Meets u W X) (l : Scale.Claim u X k q i A)
    (v : Disjoint A (Gate W X i {q})) :
    ∃ Y, Feasible Y ∧ Meets u W Y ∧ Y q = A ∧ (∀ j, j ≠ q → Y j = W j ∨ Y j = X j) ∧
      (Free Y).ncard + Nat.card G = Nat.card I + k + (Free W).ncard +
        Credit W X {i} {q} (Path W X i {q}) := by
  have b : i ∉ ({q} : Set I) := (l.ne hu).symm
  have t : Internal (fun _ ↦ A) {q} :=
    fun _ _ _ h g _ _ ↦ (mem_singleton_iff.mp h).trans (mem_singleton_iff.mp g).symm
  obtain ⟨Y,y⟩ := gate_plan w x b t (by rw [single_items]; exact l.sub) (by rwa [single_items])
  have a : q ∉ Path W X i {q} := disjoint_singleton_right.mp (path_cut b)
  refine ⟨Y,y.1,y.meet g (by rintro j (rfl : j = q); exact (g _).trans l.want.le),
    y.2.1 q rfl,?_,y.actual w x e g a path_root l⟩
  intro j z
  by_cases d : j ∈ Path W X i {q}
  · exact Or.inl (y.2.2.1 _ d)
  exact Or.inr (y.2.2.2 _ (fun h ↦ h.elim d z))

end FairMany.Retain
