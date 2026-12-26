module

public import LeanSmallProblems.FairCeilingCost

/-! An alternating path through the singleton holders can end in
any protected bundle. A spare item in the original large bundle
survives even after the endpoint has been compensated. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y Z : I → Set G} {D : Set I} {q i j : I} {k : ℕ} {z : G} {A : Set G}

lemma put (x : Feasible X) (a : A ⊆ X i ∪ Free X) :
    ∃ W, Feasible W ∧ W i = A ∧ (∀ l, l ≠ i → W l = X l) ∧ X i \ A ⊆ Free W := by
  classical
  let W l := if l = i then A else X l
  have d (l : I) (v : l ≠ i) (t : G) (g : t ∈ X l) (b : t ∈ A) : False :=
    (a b).elim (fun e ↦ v (x g e)) (fun e ↦ e l g)
  refine ⟨W,?_,by simp [W],fun l v ↦ by simp [W,v],?_⟩
  · intro l r t v w
    unfold W at v w
    split_ifs at v w
    · exact ‹l = i›.trans ‹r = i›.symm
    · exact False.elim (d r (by assumption) t w v)
    · exact False.elim (d l (by assumption) t v w)
    exact x v w
  intro t b l w
  unfold W at w
  split at w
  · exact b.2 w
  exact ‹l ≠ i› (x w b.1)

def Single (D : Set I) (X : I → Set G) :=
  ∀ i ∉ D, (X i).ncard = 1

/-- The terminal need not be the first person on the path. -/
def EndItem (X : I → Set G) (D : Set I) (j : I) (z : G) :=
  z ∈ X j ∨ ∃ i ∈ D, z ∈ X i

variable [Finite I]

lemma endpoint (pos : ∀ i, u i ∅ < u i (F i)) (f : Partitioned X)
    (o : j ∉ D) (one : ∀ i ∉ D, i ≠ j → (X i).ncard = 1)
    (a : Feasible Z) (b : Meets u F Z) (s : Single D Z) :
    ∃ q ∈ Reach u F (offer X D) j, ∃ z, EndItem X D j z ∧ u q (F q) ≤ u q {z} := by
  let T := Reach u F (offer X D) j
  have inside : T ⊆ Dᶜ := by
    have g : ClosedFor u F (offer X D) Dᶜ := by
      intro i _ l v h
      rw [show offer X D l = ∅ by simp [offer,h]] at v
      exact (pos i).not_ge v
    exact fun _ e ↦ e _ g o
  by_contra n
  have pick (i : ↥T) : ∃ l : ↥T, l.val ≠ j ∧ X l.val = Z i.val := by
    obtain ⟨z,v⟩ := ncard_eq_one.mp (s _ (inside i.property))
    have r : u i.val (F i.val) ≤ u i.val {z} := by rw [← v]; exact b i.val
    have d : ¬ EndItem X D j z := fun t ↦ n ⟨i,i.property,z,t,r⟩
    obtain ⟨l,w⟩ := f.2 z
    have g : l ∉ D := fun t ↦ d (.inr ⟨l,t,w⟩)
    have t : l ≠ j := fun e ↦ d (.inl (e ▸ w))
    obtain ⟨y,c⟩ := ncard_eq_one.mp (one _ g t)
    have eq : X l = {z} := by simp [c,show z = y by simpa [c] using w]
    have lmem : l ∈ T := closed_reach _ _ _ _ _ i.property l (by rw [offer_eq X g,eq]; exact r)
    exact ⟨⟨l,lmem⟩,t,eq.trans v.symm⟩
  choose g hg using pick
  have inj : Injective g := by
    intro i l e
    have c : Z i.val = Z l.val := by rw [← (hg i).2,e,(hg l).2]
    obtain ⟨x,r⟩ := ncard_eq_one.mp (s _ (inside i.property))
    exact Subtype.ext (a (show x ∈ Z i.val by simp [r]) (show x ∈ Z l.val by simp [← c,r]))
  obtain ⟨l,e⟩ := Finite.surjective_of_injective inj ⟨j,root_mem _ _ _ _⟩
  exact (hg l).1 (congrArg Subtype.val e)

variable [Finite G]

omit [Finite I] in
lemma restore (hu : ∀ i, StrictMono (u i)) (p : 0 < k)
    (f : Feasible X) (m : ∀ l, l ≠ q → u l (F l) ≤ u l (X l))
    (s : ∀ l ∉ D, l ≠ q → (X l).ncard = 1) (o : q ∉ D)
    (r : ∀ i ∈ D, 2 ≤ (X i).ncard) (c : ∀ i ∈ D, Enough u F i (k + 1))
    (a : k < (X q).ncard) (t : EndItem X D q z) (v : u q (F q) ≤ u q {z}) :
    ∃ W, Feasible W ∧ Meets u F W ∧ Single D W ∧ (X q ∩ Free W).Nonempty := by
  obtain ⟨l,w,g⟩ : ∃ l ∈ X q, l ≠ z := by
    by_contra! h
    have y := ncard_le_ncard (show X q ⊆ {z} from fun _ e ↦ h _ e)
    rw [ncard_singleton] at y
    omega
  rcases t with y | ⟨i,d,y⟩
  · obtain ⟨W,h,b,e,free⟩ := put f ((singleton_subset_iff.mpr y).trans subset_union_left)
    refine ⟨W,h,?_,?_,l,w,free ⟨w,g⟩⟩
    · intro i
      by_cases n : i = q
      · rwa [n,b]
      rw [e _ n]; exact m i n
    intro i t
    by_cases n : i = q
    · rw [n,b,ncard_singleton]
    rw [e _ n]; exact s i t n
  have n : q ≠ i := fun h ↦ o (h.symm ▸ d)
  obtain ⟨Y,uY,e,b,h⟩ := split_stock f n ((singleton_subset_iff.mpr y).trans subset_union_right)
  have lmem : l ∈ Y i := by rw [b]; exact ⟨.inl w,g⟩
  obtain ⟨W,uW,atI,off,free⟩ := put (i := i) (A := Y i \ {l}) uY
    (sdiff_subset.trans subset_union_left)
  have keep (j) (ji : j ≠ i) (jq : j ≠ q) : W j = X j := (off j ji).trans (h j jq ji)
  have qeq : W q = {z} := (off q n).trans e
  have pay (j) (ji : j ≠ i) : u j (F j) ≤ u j (W j) := by
    by_cases jq : j = q
    · rwa [jq,qeq]
    rw [keep j ji jq]
    exact m j jq
  refine ⟨W,uW,?_,?_,l,w,free ⟨lmem,fun a ↦ a.2 rfl⟩⟩
  · intro j
    by_cases ji : j = i
    · subst j
      apply (c i d).le hu ⟨W,uW,Subset.rfl,pay⟩
      rw [atI,ncard_sdiff_singleton_of_mem lmem,b,ncard_sdiff_singleton_of_mem
        (show z ∈ X q ∪ X i from .inr y),
        ncard_union_eq (disjoint_left.mpr fun _ a b ↦ n (f a b))]
      have := r i d
      omega
    exact pay j ji
  intro j t
  by_cases jq : j = q
  · rw [jq,qeq,ncard_singleton]
  rw [keep j (fun e ↦ t (e.symm ▸ d)) jq]
  exact s j t jq

end FairMany.Ceiling
