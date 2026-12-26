module

public import LeanSmallProblems.FairSpaceExit

/-! Residual demands that can actually be paid with slack. The same
efficient point works for the full residual family avoiding one good. -/
@[expose] public section
namespace FairMany.Space
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k s r : ℕ} {A B : Set G} {a : G}

def tightGroup (u : I → Set G → R) (F : I → Set G) := {q | Short u F q}

def mobile (u : I → Set G → R) (F : I → Set G) :=
  {q | ∃ A, u q (F q) < u q A ∧ Gift u F q A 1}

def Star (u : I → Set G → R) (F : I → Set G) (q : I) :=
  ∀ j, supports u F {q,j}

lemma mobile_paid (m : Meets u F X) (t : Scale.Claim u X k q i A)
    (r : Gift u F q A 1) : q ∈ mobile u F :=
  ⟨A,(m q).trans_lt t.want,r⟩

variable [Finite I] [Finite G]

theorem star (hu : ∀ i, StrictMono (u i)) (e : q ∈ mobile u F) :
    Star u F q := by
  obtain ⟨A,t,Y,y,m,w,v⟩ := e
  intro i
  obtain ⟨W,f,g,b,_⟩ := boost y hu {i} (by rwa [ncard_singleton])
  refine ⟨W,f,fun l ↦ (m l).trans (g l),?_⟩
  rintro l (rfl | (rfl : l = i))
  · exact t.trans_le (by rw [← w]; exact g _)
  exact (m _).trans_lt (b _ rfl)

omit [Finite I] in
theorem cover (m : Meets u F X) (v : ∀ i, u i ∅ < u i (F i))
    (w : Reserve u F A r) (t : Scale.Claim u X k q i A) :
    Gift u F q A 1 := by
  obtain ⟨Y,y,g,s,_⟩ := w
  exact (from_free y g s ((m q).trans t.want.le)).weaken (Axis.size_pos v g q)

theorem protect (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (v : ∀ i, u i ∅ < u i (F i)) (c : ∀ j, Enough u F j (k + 1))
    (x : Panel u F (tightGroup u F)ᶜ X) (e : (X i).ncard = k + s) (l : 0 < s) :
    ∃ a ∈ X i, ∀ A, a ∉ A → ∀ q, Scale.Claim u X k q i A → Gift u F q A 1 := by
  by_cases d : Short u F i
  · obtain ⟨a,f⟩ := Axis.positive v x.base i
    refine ⟨a,f,fun A _ q t ↦ ?_⟩
    have z := Axis.outside hu x v (c i) (fun w ↦ w d) t
    exact (short_claim v x.part.1 x.base (c i) h (by by_contra a; exact z a) t).weaken
      (Nat.le_add_left _ _)
  obtain ⟨a,y,u'⟩ := release v x.part.1 x.base c e h l d
  refine ⟨a,y,fun A g q t ↦ cover x.base v (u' A t.sub g ?_) t⟩
  have := t.count; omega

omit [Finite I] in
lemma strict (f : Fails u X k (X i)) (e : (X i).ncard = k + s)
    (d : A ⊆ X i) (b : A.ncard = s) : ∃ q, Scale.Claim u X k q i A := by
  have t := threat (Z := X) (fun _ ↦ le_rfl) f e d b.ge
  unfold Safe at t
  push Not at t
  obtain ⟨q,v⟩ := t
  exact ⟨q,d,by omega,v⟩

theorem point (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (v : ∀ i, u i ∅ < u i (F i)) (c : ∀ j, Enough u F j (k + 1))
    (x : Panel u F (tightGroup u F)ᶜ X) (f : Fails u X k (X i)) :
    ∃ q A, Scale.Claim u X k q i A ∧ Gift u F q A 1 ∧
      q ∈ mobile u F ∧ Star u F q := by
  have e := fail_large hu f
  let s := (X i).ncard - k
  have z : (X i).ncard = k + s := by unfold s; omega
  obtain ⟨a,y,t⟩ := protect hu h v c x z (by omega)
  obtain ⟨A,d,b⟩ := exists_subset_card_eq
    (show s ≤ (X i \ {a}).ncard by rw [ncard_sdiff_singleton_of_mem y]; omega)
  obtain ⟨q,l⟩ := strict f z (d.trans sdiff_subset) b
  have g := t A (fun w ↦ (d w).2 rfl) q l
  have m := mobile_paid x.base l g
  exact ⟨q,A,l,g,m,star hu m⟩

variable [Nonempty I]

theorem obstruction (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F) (n : ¬ Solution u k) :
    ∃ X i s a, Panel u F (tightGroup u F)ᶜ X ∧ Fails u X k (X i) ∧
      0 < s ∧ (X i).ncard = k + s ∧ a ∈ X i ∧
      (∀ A ⊆ X i, A.ncard = s → ∃ q, Scale.Claim u X k q i A) ∧
      ∀ A, a ∉ A → ∀ q, Scale.Claim u X k q i A →
        Gift u F q A 1 ∧ q ∈ mobile u F ∧ Star u F q := by
  obtain ⟨X,x⟩ := Front.panel hu b.att (tightGroup u F)ᶜ
  obtain ⟨i,f⟩ := not_forall.mp (show ¬ UniformEF k u X from fun t ↦ n ⟨X,x.part,x.po,t⟩)
  have d : Fails u X k (X i) := f
  have e := fail_large hu d
  let s := (X i).ncard - k
  have z : (X i).ncard = k + s := by unfold s; omega
  obtain ⟨a,y,t⟩ := protect hu h b.pos b.cap x z (by omega)
  refine ⟨X,i,s,a,x,d,by omega,z,y,fun _ w v ↦ strict d z w v,?_⟩
  intro A g q l
  have w := t A g q l
  have u' := mobile_paid x.base l w
  exact ⟨w,u',star hu u'⟩

theorem test (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F)
    (no : ∀ q, q ∈ mobile u F → ¬ Star u F q) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ UniformEF k u X := by
  obtain ⟨X,x⟩ := Front.panel hu b.att (tightGroup u F)ᶜ
  refine ⟨X,x.part,x.po,x.base,fun i ↦ ?_⟩
  by_contra n
  obtain ⟨q,_,_,_,s,p⟩ := point hu h b.pos b.cap x (i := i) n
  exact no q s p

end FairMany.Space
