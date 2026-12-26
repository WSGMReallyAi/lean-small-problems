module

public import LeanSmallProblems.FairCeilingChain
public import LeanSmallProblems.FairCeilingPrice

/-! A partial singleton matching with protected recipients of arbitrary
bundles. A failure outside the protected set costs at least one more
good than the budget alone would charge. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Z H : I → Set G} {D : Set I} {i j : I} {k : ℕ}

structure Bench (u : I → Set G → R) (F : I → Set G) (D : Set I) : Prop where
  available : ∃ Z, Feasible Z ∧ Meets u F Z ∧ Single D Z
  max : ∀ W, Feasible W → Meets u F W → Single D W → ∀ l ∉ D, u l (W l) ≤ u l (F l)

lemma Bench.safe (b : Bench u F D) (w : Feasible X) (g : Meets u F X)
    (s : Single D X) {z : G} (a : z ∈ Free X) (o : i ∉ D) : u i {z} ≤ u i (F i) := by
  apply le_of_not_gt
  intro n
  obtain ⟨W,y,f,r,_⟩ := put (i := i) w ((singleton_subset_iff.mpr a).trans subset_union_right)
  have m : Meets u F W := by
    intro l
    by_cases e : l = i
    · rw [e,f]; exact n.le
    rw [r l e]; exact g l
  have t : Single D W := by
    intro l d
    by_cases e : l = i
    · rw [e,f,ncard_singleton]
    rw [r l e]; exact s l d
  exact n.not_ge (by rw [← f]; exact b.max W y m t i o)

variable [Finite I] [Finite G]

theorem Group.bench (b : Group u F k D)
    (single : ∃ Z, Feasible Z ∧ Meets u F Z ∧ Single D Z) :
    ∃ H, Group u H k D ∧ Bench u H D ∧ Meets u F H := by
  classical
  obtain ⟨T,t,gT,sT⟩ := single
  let C := {W | Feasible W ∧ Single D W ∧ Meets u F W}
  have init : T ∈ C := ⟨t,sT,gT⟩
  obtain ⟨W,⟨w,s,g⟩,mx⟩ := Set.Finite.exists_maximalFor
    (fun W : I → Set G ↦ fun i : ↥Dᶜ ↦ u i.val (W i.val)) C (by toFinite_tac) ⟨T,init⟩
  let H i := if i ∈ D then F i else W i
  have eq (i) (d : i ∈ D) : H i = F i := by simp [H,d]
  have off (i) (d : i ∉ D) : H i = W i := by simp [H,d]
  have base : Meets u H W := by
    intro i
    by_cases e : i ∈ D
    · rw [eq _ e]; exact g i
    rw [off _ e]
  have up : Meets u F H := by
    intro i
    by_cases e : i ∈ D
    · rw [eq _ e]
    rw [off _ e]; exact g i
  refine ⟨H,⟨⟨W,w,base⟩,fun i ↦ (b.pos i).trans_le (up i),?_,?_⟩,⟨⟨W,w,base,s⟩,?_⟩,up⟩
  · intro i d A r a
    rw [eq _ d]
    exact b.cap _ d A r (a.lower up)
  · exact fun i d j e n z ↦ (b.quiet i d j e n z).trans (up i)
  intro U a m q l h
  rw [off _ h]
  exact mx (j := U) ⟨a,q,fun i ↦ (up i).trans (m i)⟩
    (fun i ↦ by simpa [off _ i.property] using m i.val) ⟨l,h⟩
theorem Bench.find (b : Bench u F D) (g : Group u F k D)
    (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (f : Partitioned X) (m : Meets u F X)
    (r : ∀ i ∈ D, 2 ≤ (X i).ncard)
    (o : j ∉ D) (a : k < (X j).ncard)
    (s : ∀ i ∉ D, i ≠ j → (X i).ncard = 1) :
    ∃ W, Feasible W ∧ Meets u F W ∧ Single D W ∧ (X j ∩ Free W).Nonempty := by
  obtain ⟨Z,z,v,t⟩ := b.available
  obtain ⟨q,path,x,e,h⟩ := endpoint g.pos f o s z v t
  obtain ⟨Y,y,uY,w,d,l⟩ := shift g.pos f.1 m path
  have keep (i) (h : i ∈ D) := l i h (fun b ↦ o (b.symm ▸ h))
  have qout : q ∉ D := fun b ↦ (keep q b).1 rfl
  have single (i) (b : i ∉ D) (c : i ≠ q) : (Y i).ncard = 1 := by
    obtain ⟨v,t,n,e⟩ := d i b c
    rw [e]
    exact s _ t n
  have two (i) (b : i ∈ D) : 2 ≤ (Y i).ncard := by rw [(keep _ b).2]; exact r _ b
  have edge : EndItem Y D q x := by
    rcases e with a | ⟨i,b,v⟩
    · exact .inl (uY.symm ▸ a)
    exact .inr ⟨i,b,by rw [(keep _ b).2]; exact v⟩
  rw [← uY]
  exact restore hu p y w single qout two g.cap (by rwa [uY]) edge h

theorem Bench.guard (b : Bench u F D) (g : Group u F k D)
    (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (f : Partitioned X) (m : Meets u F X)
    (r : ∀ i ∈ D, 2 ≤ (X i).ncard)
    (low : ∀ i ∈ D, Quiet u F i)
    (o : j ∉ D) (a : (X j).ncard = k + 1)
    (s : ∀ i ∉ D, i ≠ j → (X i).ncard = 1) : ¬ Fails u X k (X j) := by
  obtain ⟨W,w,v,t,z,l,h⟩ := b.find g hu p f m r o (by omega) s
  apply leave_one hu a.le l
  intro i
  by_cases e : i ∈ D
  · exact (low i e z).trans (m i)
  exact (b.safe w v t h e).trans (m i)

end FairMany.Ceiling
