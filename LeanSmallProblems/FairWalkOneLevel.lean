module

public import LeanSmallProblems.FairWalkBound

/-! No assumption at the next level. In a selected row *every*
actual claimant has minimum effective cost. Protecting everyone who
can never be large puts all these claimants in the same pool. -/
@[expose] public section
namespace FairMany.Walk
open Set Growing Front Raise Scale Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X H : I → Set G} {p j i : I} {S J B : Set I} {r h k : ℕ} {A : Set G}

structure Witness (u : I → Set G → R) (F : I → Set G) (k r h : ℕ)
    (S : Set I) (X : I → Set G) (i : I) : Prop extends Camp u F h S X where
  po : Efficient u X
  sizeBig : (X i).ncard = k + r + 1
  fail : Fails u X k (X i)
  cover : ∀ A ⊆ X i, A.ncard = r + 1 → ∃ j, Claim u X k j i A
  low : Sᶜ ⊆ possible u F k r h
  pool : voices u X k i ⊆ possible u F k r h

variable [Finite I] [Finite G]

lemma cheap_claim (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h S X) (g : Claim u X k j i A) :
    units u F j (X j) = r := by
  obtain ⟨s,e,_⟩ := x.claim z hu a g
  have l := (x.pay j).trans_lt g.want
  have v := large_end a z hu x e (root_mem _ _ _ j) g.sub l.le
  exact le_antisymm (v.trans (cheap l s).le) (a.units_min hu (x.pay j))

theorem guard (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h S X) (b : ∀ Z, Meets u H Z ↔ Meets u F Z ∧ Improves u F Z S)
    (w : Panel u H (possible u F k r h)ᶜ X) (g : Claim u X k j i A) (v : j ∈ S) :
    j ∈ possible u F k r h := by
  by_contra p
  have ij := g.ne hu
  obtain ⟨_,e,_⟩ := x.claim z hu a g
  have h : i ∈ possible u F k r h := ⟨S,X,x,e⟩
  have sub := g.sub.trans (subset_union_right (s := X j))
  obtain ⟨Y,y,l,t,o⟩ := split_stock x.feasible ij sub
  have up (q) (d : q ≠ i) : u q (X q) ≤ u q (Y q) := by
    by_cases z : q = j
    · rw [z,l]; exact g.want.le
    rw [o _ z d]
  have c : Available u F i (Y i) := ⟨Y,y,Subset.rfl,fun q d ↦ (x.pay _).trans (up q d)⟩
  have u' : u i (F i) < u i (Y i) := by
    apply a.full hu c
    have d := ncard_sdiff_add_ncard_of_subset sub
    rw [← t,ncard_union_eq (disjoint_left.mpr fun _ u v ↦ ij (x.feasible u v))] at d
    have := a.expense (x.up j v)
    have := g.count
    omega
  have yh : Meets u H Y := by
    apply (b _).mpr
    constructor
    · intro q
      by_cases e : q = i
      · rw [e]; exact u'.le
      exact (x.pay q).trans (up q e)
    intro q d
    by_cases e : q = i
    · rw [e]; exact u'
    exact (x.up q d).trans_le (up q e)
  have f := w.top Y y yh (fun q e ↦ up q (fun g ↦ e (g.symm ▸ h))) j p
  rw [l] at f
  exact g.want.not_ge f

variable [Nonempty I]

theorem witness (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (n : ¬ Solution u k) : ∃ S X i, Witness u F k r h S X i := by
  obtain ⟨S,_,_,r'⟩ := Margin.row a z hu n
  obtain ⟨H,t,_,_,b⟩ := z.tight hu (a.live hu) r'.possible r'.size
  obtain ⟨X,w⟩ := panel hu t.feasible (possible u F k r h)ᶜ
  obtain ⟨m,g⟩ := (b _).mp w.base
  have x : Camp u F h S X := ⟨w.part.1,m,z.exact w.part.1 m r'.size g,r'.size⟩
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ UniformEF k u X from fun a ↦ n ⟨X,w.part,w.po,a⟩)
  have d : Fails u X k (X i) := f
  obtain ⟨_,_,c⟩ := bad_claim hu d
  have u' := (x.claim z hu a c).2.1
  refine ⟨S,X,i,x,w.po,u',d,?_,r'.all,?_⟩
  · intro A e y
    have z := threat (fun j ↦ le_refl (u j (X j))) d (show (X i).ncard = k + (r + 1)
      by omega) e y.ge
    unfold Safe at z
    push Not at z
    obtain ⟨l,q⟩ := z
    exact ⟨l,e,by omega,q⟩
  rintro j ⟨A,l⟩
  by_cases v : j ∈ S
  · exact guard a z hu x b w l v
  exact r'.all v

end FairMany.Walk
