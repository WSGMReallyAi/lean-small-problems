module

public import LeanSmallProblems.FairSupplements

/-! Give a distinguished agent first choice, then use a Hall deficiency
to force many failed one-good extensions of the same pair. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z W : I → Set G} {q : I} {k d r : ℕ}

/-- A good counts only once, even if many packages beat the extension. -/
def Miss (v : Set G → R) (C P : Set G) (r : ℕ) :=
  {x | x ∉ C ∧ ∃ A ⊆ P, A.ncard = r ∧ v (insert x C) < v A}

variable [Nonempty I]

theorem Limited.many_misses (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (hr : (Big Z).ncard + r = d + 2) (three : 3 ≤ r)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (hw : Feasible W)
    (fixed : ∀ i ∈ Pending u Z W (Free Z) r, W i = Z i) :
    ∃ i ∈ Pending u Z W (Free Z) r, (Free W).ncard <
      (Pending u Z W (Free Z) r).ncard + (Miss (u i) (Z i) (Free Z) r).ncard := by
  let B : Free W → Set G := fun x ↦ {x.val}
  have dis : Feasible B := fun _ _ _ a b ↦ Subtype.ext
    ((mem_singleton_iff.mp a).symm.trans (mem_singleton_iff.mp b))
  obtain ⟨A,a,g⟩ := hz.supplement_gap hu m dk hr three no (P := Free Z)
    Subset.rfl (by omega) hw (fun x ↦ singleton_subset_iff.mpr x.property) dis
  obtain ⟨i,p⟩ := (ncard_pos (s := A) (by toFinite_tac)).mp (by omega)
  let N := Neighbors (Helps u Z W (Free Z) r B) A
  have eq := fixed i (a p)
  have sub : Free W ⊆ Subtype.val '' N ∪ Miss (u i) (Z i) (Free Z) r := by
    intro x f
    have out : x ∉ Z i := fun h ↦ f i (by rwa [eq])
    by_cases bad : x ∈ Miss (u i) (Z i) (Free Z) r
    · exact .inr bad
    have gain := hu i (ssubset_insert out)
    refine .inl ⟨⟨x,f⟩,⟨i,p,?_⟩,rfl⟩
    unfold Helps
    rw [eq,show Z i ∪ B ⟨x,f⟩ = insert x (Z i) by ext; simp [B]]
    exact ⟨gain.le,fun _ ↦ gain,fun T t c ↦ le_of_not_gt fun gt ↦ bad ⟨out,T,t,c,gt⟩⟩
  have := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have := ncard_le_ncard a
  have im : (Subtype.val '' N).ncard ≤ N.ncard := ncard_image_le
  change N.ncard < A.ncard at g
  exact ⟨i,a p,by omega⟩

/-- If q needs a new package, q can use a former root's pair as well
as the free stock. A singleton trade makes this possible even for q
initially holding a singleton. -/
lemma Limited.first_choice (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (edge : (Big Z).ncard + 1 = d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (top : ∀ i, i ≠ q → ∀ t ∉ Big Z, ∀ A ⊆ Free Z, A.ncard = 3 → u i A ≤ u i (Z t))
    (need : q ∈ Pending u Z Z (Free Z) 3) :
    ∃ W, Feasible W ∧ (Free Z).ncard ≤ (Free W).ncard + 1 ∧
      (Pending u Z W (Free Z) 3).ncard < (Big Z).ncard ∧
      ∀ i ∈ Pending u Z W (Free Z) 3, i ∈ Big Z ∧ i ≠ q ∧ W i = Z i := by
  classical
  obtain ⟨b,bb,f,inj,eq,val,off,raised⟩ :
      ∃ b ∈ Big Z, ∃ f : I → I, Injective f ∧ f q = b ∧
        (∀ i, i ≠ q → u i (Z i) ≤ u i (Z (f i))) ∧
        (∀ i ∈ Big Z, i ≠ b → f i = i) ∧
        (b ≠ q → f b ∉ Big Z ∧ u b (Z b) < u b (Z (f b))) := by
    by_cases a : q ∈ Big Z
    · exact ⟨q,a,id,injective_id,rfl,fun _ _ ↦ le_rfl,fun _ _ _ ↦ rfl,
        fun n ↦ False.elim (n rfl)⟩
    obtain ⟨b,bb,f,inj,e,g,v,s,fixed⟩ := (hz.all_traced hu m dk edge no q).redirect hu hz.toGood a
    exact ⟨b,bb,f,inj,e,v,fixed,fun _ ↦ ⟨s,g⟩⟩
  have stock := hz.two_stock m
  have := (ncard_pos (by toFinite_tac)).mpr (show (Big Z).Nonempty from ⟨b,bb⟩)
  have pair : (Z b).ncard = 2 := by
    have := hz.cap b
    have := (ncard_pos (by toFinite_tac)).mpr (hz.ne b)
    change (Z b).ncard ≠ 1 at bb
    omega
  let P := Free Z ∪ Z b
  have num : P.ncard = (Free Z).ncard + 2 := by
    rw [← pair]
    exact ncard_union_eq (disjoint_left.mpr fun _ a h ↦ a b h)
  obtain ⟨C,sub,_,sz⟩ := exists_subset_ncard_eq (show 3 ≤ P.ncard by omega)
  obtain ⟨A,⟨a,c⟩,mx⟩ := Set.Finite.exists_maximalFor (u q)
    {A | A ⊆ P ∧ A.ncard = 3} (by toFinite_tac) ⟨C,sub,sz⟩
  have best (T) (p : T ⊆ P) (t : T.ncard = 3) := le_of_not_gt
    (show ¬ u q A < u q T from fun g ↦ g.not_ge (mx ⟨p,t⟩ g.le))
  have gain : u q (Z q) < u q A := by
    by_cases bq : q ∈ Big Z
    · have e : q = b := by_contradiction fun h ↦ h ((off q bq h).symm.trans eq)
      clear eq; subst b
      obtain ⟨x,w⟩ := (ncard_pos (s := Free Z) (by toFinite_tac)).mp (by omega)
      exact (hu q (ssubset_insert (w q))).trans_le
        (best _ (insert_subset (.inl w) subset_union_right) (by
          rw [ncard_insert_of_notMem (w q),pair]))
    by_contra! bad
    exact need ⟨le_rfl,fun h ↦ False.elim (bq h),
      fun T t e ↦ (best T (t.trans subset_union_left) e).trans bad⟩
  let W i := if i = q then A else Z (f i)
  have wq : W q = A := by simp [W]
  have rest (i) (h : i ≠ q) : W i = Z (f i) := ite_eq_right h
  have apart (i) (h : i ≠ q) (x) (y : x ∈ Z (f i)) : x ∉ P := by
    rintro (v|z)
    · exact v _ y
    exact h (inj ((hz.alloc y z).trans eq.symm))
  have feas : Feasible W := by
    intro i l x y z
    unfold W at y z
    split at y <;> split at z
    · exact by grind
    · exact False.elim (apart l (by assumption) x z (a y))
    · exact False.elim (apart i (by assumption) x y (a z))
    exact inj (hz.alloc y z)
  have spare : P \ A ⊆ Free W := by
    rintro x ⟨p,o⟩ i h
    unfold W at h
    split at h
    · exact o h
    exact apart i (by assumption) x h p
  have := ncard_le_ncard spare
  have := ncard_sdiff_add_ncard_of_subset a
  have pending (i) (p : i ∈ Pending u Z W (Free Z) 3) :
      i ∈ Big Z \ {b} ∧ i ≠ q ∧ W i = Z i := by
    have ne : i ≠ q := by
      rintro rfl
      apply p
      rw [wq]
      exact ⟨gain.le,fun _ ↦ gain,fun T t e ↦ best T (t.trans subset_union_left) e⟩
    have nb : i ≠ b := by
      rintro rfl
      apply p
      rw [rest i ne]
      exact ⟨val i ne,fun _ ↦ (raised ne).2,top i ne _ (raised ne).1⟩
    have bi : i ∈ Big Z := by
      by_contra h
      apply p
      rw [rest i ne]
      exact ⟨val i ne,fun t ↦ False.elim (h t),fun T t e ↦
        (top _ ne _ h T t e).trans (val i ne)⟩
    exact ⟨⟨bi,nb⟩,ne,by rw [rest i ne,off i bi nb]⟩
  refine ⟨W,feas,by omega,?_,fun i h ↦ ⟨(pending i h).1.1,(pending i h).2⟩⟩
  have v := ncard_le_ncard (show Pending u Z W (Free Z) 3 ⊆ Big Z \ {b} from
    fun _ p ↦ (pending _ p).1)
  rw [ncard_sdiff_singleton_of_mem bb] at v
  omega


theorem Limited.miss_edge (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (edge : (Big Z).ncard + 1 = d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y)
    (top : ∀ i, i ≠ q → ∀ t ∉ Big Z, ∀ A ⊆ Free Z, A.ncard = 3 → u i A ≤ u i (Z t)) :
    ∃ i ∈ Big Z, i ≠ q ∧ k + 2 < d + (Miss (u i) (Z i) (Free Z) 3).ncard := by
  have := hz.two_stock m
  by_cases need : q ∈ Pending u Z Z (Free Z) 3
  · obtain ⟨W,hw,f,c,w⟩ := hz.first_choice hu m dk edge no top need
    obtain ⟨i,a,g⟩ := hz.many_misses hu m dk (by omega) (by decide : 3 ≤ 3) no hw
      (fun i a ↦ (w i a).2.2)
    exact ⟨i,(w i a).1,(w i a).2.1,by omega⟩
  have sub : Pending u Z Z (Free Z) 3 ⊆ Big Z := by
    intro i p
    have ne : i ≠ q := fun e ↦ need (e ▸ p)
    by_contra t
    exact p ⟨le_rfl,fun a ↦ False.elim (t a),top _ ne _ t⟩
  obtain ⟨i,a,g⟩ := hz.many_misses hu m dk (by omega) (by decide : 3 ≤ 3) no hz.alloc
    (fun _ _ ↦ rfl)
  have := ncard_le_ncard sub
  exact ⟨i,sub a,fun e ↦ need (e ▸ a),by omega⟩

end FairMany.Growing
