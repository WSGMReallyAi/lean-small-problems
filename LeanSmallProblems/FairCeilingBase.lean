module

public import LeanSmallProblems.FairCeilingPanel

/-! Local ceilings use only bundles that could be reserved while every
other person is paid. A maximal profile either uses all stock or has
simultaneous slack and a binding certificate for every coordinate. -/

@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H X : I → Set G} {L : I → ℕ} {i : I} {A : Set G} {k : ℕ}

structure Base (u : I → Set G → R) (L : I → ℕ) (F : I → Set G) : Prop where
  att : attainable u F
  pos : ∀ i, u i ∅ < u i (F i)
  cap : ∀ i, Enough u F i (L i)

structure Top (u : I → Set G → R) (L : I → ℕ) (F : I → Set G) : Prop extends Base u L F where
  max : ∀ H, Base u L H → Meets u F H → Meets u H F

def Binds (u : I → Set G → R) (L : I → ℕ) (F : I → Set G) (i : I) :=
  ∃ A, A.ncard = L i ∧ Available u F i A ∧ u i A = u i (F i)

lemma Binds.row (a : Binds u L F i) :
    ∃ X, Feasible X ∧ Meets u F X ∧ (X i).ncard = L i ∧ u i (X i) = u i (F i) := by
  classical
  obtain ⟨A,s,⟨Y,y,b,v⟩,e⟩ := a
  let W l := if l = i then A else Y l
  have sub (l) : W l ⊆ Y l := by
    by_cases d : l = i
    · simpa [W,d] using b
    simp [W,d]
  refine ⟨W,fun _ _ _ a b ↦ y (sub _ a) (sub _ b),?_,by simp [W,s],by simp [W,e]⟩
  intro l
  by_cases d : l = i
  · simp [W,d,e]
  simpa [W,d] using v l d

variable [Finite G]

lemma Top.bind (t : Top u L F) (f : Feasible X) (m : Meets u F X)
    (v : u i (F i) < u i (X i)) : Binds u L F i := by
  classical
  by_contra n
  obtain ⟨A,a,r⟩ := Set.Finite.exists_minimalFor (u i)
    {A | u i (F i) < u i A} (by toFinite_tac) ⟨_,v⟩
  change u i (F i) < u i A at a
  have least (B) (b : u i (F i) < u i B) : u i A ≤ u i B :=
    le_of_not_gt fun z ↦ z.not_ge (r b z.le)
  let H j := if j = i then A else F j
  have g : Meets u F H := by
    intro j
    by_cases e : j = i
    · simpa [H,e] using a.le
    simp [H,e]
  have w : Meets u H X := by
    intro j
    by_cases e : j = i
    · simpa [H,e] using least _ v
    simpa [H,e] using m j
  have b : Base u L H := by
    refine ⟨⟨X,f,w⟩,fun j ↦ (t.pos j).trans_le (g j),?_⟩
    intro j B s y
    have l := t.cap j B s (y.lower g)
    by_cases d : j = i
    · subst j
      have z : u i (F i) < u i B :=
        lt_of_le_of_ne l fun e ↦ n ⟨B,s,y.lower g,e.symm⟩
      simpa [H] using least _ z
    simpa [H,d] using l
  exact a.not_ge (by simpa [H] using t.max H b g i)

variable [Finite I]

theorem base (hu : ∀ i, StrictMono (u i)) (p : ∀ i, 0 < L i)
    (m : Nat.card I ≤ Nat.card G) : ∃ F, Base u L F := by
  obtain ⟨f,_,hf,_⟩ := pool_exists u m
  have get (i : I) : ∃ A, u i ∅ < u i A ∧ ∀ B, B.Nonempty → u i A ≤ u i B := by
    obtain ⟨A,d,r⟩ := Set.Finite.exists_minimalFor (u i)
      {A | A.Nonempty} (by toFinite_tac) ⟨_,singleton_nonempty (f i)⟩
    exact ⟨A,hu i (empty_ssubset.mpr d),fun _ h ↦ le_of_not_gt fun z ↦ z.not_ge (r h z.le)⟩
  choose F y z using get
  exact ⟨F,⟨fun i ↦ {f i},fun _ _ _ a b ↦ hf ((mem_singleton_iff.mp a).symm.trans b),
    fun i ↦ z i _ (singleton_nonempty _)⟩,y,fun i A e _ ↦
      z _ _ ((ncard_pos (by toFinite_tac)).mp (e.symm ▸ p i))⟩

theorem extend_base (b : Base u L F) : ∃ H, Top u L H ∧ Meets u F H := by
  obtain ⟨H,⟨h,z⟩,r⟩ := Set.Finite.exists_maximalFor (fun H : I → Set G ↦ fun i ↦ u i (H i))
    {H | Base u L H ∧ Meets u F H} (by toFinite_tac) ⟨F,b,fun _ ↦ le_rfl⟩
  exact ⟨H,⟨h,fun W w g ↦ r (j := W) ⟨w,fun i ↦ (z i).trans (g i)⟩ g⟩,z⟩

omit [Finite G] [Finite I] in
lemma Base.slack (b : Base u L F) (n : ¬ Tight u F) :
    ∃ X, Feasible X ∧ Meets u F X ∧ (Free X).Nonempty := by
  by_contra e
  refine n ⟨b.att,b.pos,fun X f m ↦ ⟨f,?_⟩⟩
  intro z
  by_contra! g
  exact e ⟨X,f,m,z,g⟩

theorem Top.dichotomy (t : Top u L F) (hu : ∀ i, StrictMono (u i)) :
    Tight u F ∨ ((∃ X, Feasible X ∧ Meets u F X ∧ (Free X).Nonempty) ∧
      ∀ i, Binds u L F i) := by
  by_cases a : Tight u F
  · exact .inl a
  have g := t.toBase.slack a
  refine .inr ⟨g,?_⟩
  obtain ⟨X,x,m,d⟩ := g
  intro i
  obtain ⟨Y,y,s,b,_⟩ := boost x hu {i} (by
    rw [ncard_singleton]; exact (ncard_pos (by toFinite_tac)).mpr d)
  exact t.bind y (fun l ↦ (m l).trans (s l)) ((m i).trans_lt (b i rfl))

end FairMany.Ceiling
