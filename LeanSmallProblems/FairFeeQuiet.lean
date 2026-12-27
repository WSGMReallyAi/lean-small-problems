module

public import LeanSmallProblems.FairFeeReturn

/-! A restricted one-good matching protects a common survivor of the large bundle. -/
@[expose] public section
namespace FairMany.Fee
open Set Growing Front Swap Retain Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {W X Y F H Z P Q : I → Set G} {i j l q : I} {D E S T : Set I}
  {U V A B : Set G} {k r b s h d : ℕ} {a : G}
  {p : I → ℕ} {w : G → ℕ}

structure Shelter (u : I → Set G → R) (F : I → Set G) (D : Set I) (U : Set G)
    (W : I → Set G) : Prop where
  good : Feasible W
  pay : Meets u F W
  one : Single D W
  plain : ∀ j ∉ D, Disjoint (W j) U

lemma Shelter.safe (t : Shelter u F D U W) (z : a ∈ Free W) (v : a ∉ U)
    (h : u i (W i) < u i {a}) :
    ∃ Y, Shelter u F D U Y ∧ Meets u W Y ∧ u i (W i) < u i (Y i) := by
  obtain ⟨Y,y,d,s,_⟩ := Ceiling.put (i := i) t.good
    ((singleton_subset_iff.mpr z).trans subset_union_right)
  have g : Meets u W Y := by
    intro j
    by_cases e : j = i
    · rw [e,d]; exact h.le
    rw [s j e]
  refine ⟨Y,⟨y,fun j ↦ (t.pay j).trans (g j),?_,?_⟩,g,by rwa [d]⟩
  · intro j p
    by_cases e : j = i
    · rw [e,d,ncard_singleton]
    rw [s j e]; exact t.one j p
  intro j p
  by_cases e : j = i
  · rw [e,d]; exact disjoint_singleton_left.mpr v
  rw [s j e]; exact t.plain j p

variable [Finite I] [Finite G]

theorem Shelter.end_item (b : Shelter u H D U W) (hu : ∀ j, StrictMono (u j)) (h : 0 < k)
    (v : ∀ j, u j ∅ < u j (H j)) (c : ∀ j ∈ D, Enough u H j (k + 1))
    (x : Partitioned X) (m : Meets u H X) (d : i ∉ D) (a : k < (X i).ncard)
    (r : ∀ j ∈ D, ∀ z ∈ X j, z ∉ U → 2 ≤ (X j).ncard)
    (s : ∀ j ∉ D, j ≠ i → (X j).ncard = 1 ∧ Disjoint (X j) U) :
    ∃ V, Shelter u H D U V ∧ (X i ∩ Free V).Nonempty := by
  obtain ⟨q,path,l,out,e,p⟩ := endpoint_free v x d (fun j o n ↦ (s j o n).1)
    b.good b.pay b.one b.plain
  obtain ⟨Y,y,uY,w,o,f⟩ := Ceiling.shift v x.1 m path
  have keep j hj := f j hj (fun n ↦ d (n.symm ▸ hj))
  have qout : q ∉ D := fun n ↦ (keep q n).1 rfl
  have one (j) (hj : j ∉ D) (n : j ≠ q) : (Y j).ncard = 1 ∧ Disjoint (Y j) U := by
    obtain ⟨j',d',n',b'⟩ := o j hj n
    rw [b']; exact s _ d' n'
  have two (j) (a : j ∈ D) : l ∈ Y j → 2 ≤ (Y j).ncard := by
    rw [(keep _ a).2]; exact fun g ↦ r _ a _ g out
  have edge : EndItem Y D q l := by
    rcases e with e|⟨j,b',e⟩
    · exact .inl (uY.symm ▸ e)
    exact .inr ⟨j,b',by rw [(keep _ b').2]; exact e⟩
  obtain ⟨V,g',r',s',l',z⟩ := restore_free hu h y w (fun j o n ↦ (one j o n).1)
    qout two c (by rwa [uY]) edge p out (fun j o n ↦ (one j o n).2)
  exact ⟨V,⟨g',r',s',l'⟩,by rwa [← uY]⟩

end FairMany.Fee
