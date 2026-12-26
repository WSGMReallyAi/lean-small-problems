module

public import LeanSmallProblems.FairAxisShort

/-! For arbitrary increasing preferences, a counterexample requires
two simultaneous strict gains above *every* admissible floor vector. -/
@[expose] public section
namespace FairMany.Axis
open Set Growing Front Raise Ceiling Margin

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y W : I → Set G} {i j p q : I} {S T D : Set I}
  {h b k : ℕ} {A B : Set G} {a : G}

variable [Finite I] [Finite G]

omit [Finite I] in
theorem outside (hu : ∀ i, StrictMono (u i)) (x : Panel u F T X)
    (d : ∀ l, u l ∅ < u l (F l)) (c : Enough u F i (k + 1))
    (e : i ∉ T) (t : Scale.Claim u X k q i A) : q ∉ T := by
  intro p
  have := size_pos d x.base q
  have := t.count
  have := Ceiling.price hu x e p c t.sub t.want
  omega

theorem panel (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (v : ∀ l, u l ∅ < u l (F l)) (c : ∀ l, Enough u F l (k + 1))
    (x : Panel u F {l | ¬ Short u F l} X)
    (z : Limit u F 1) : UniformEF k u X := by
  intro i
  by_contra n
  have f : Fails u X k (X i) := n
  have p := owner hu x.po x.part.1 x.base (c i) v f
  have o : Camp u F 1 {i} X :=
    ⟨x.part.1,x.base,z.exact x.part.1 x.base (ncard_singleton i)
      (by rintro j (a : j = i); rwa [a]), ncard_singleton i⟩
  have b : i ∈ Big X := by
    have := fail_large hu f
    change (X i).ncard ≠ 1
    omega
  have g := short z hu v o c hk f
  obtain ⟨q,_,t⟩ := bad_claim hu f
  have d := outside hu x v (c i) (fun a ↦ a g) t
  have a : Short u F q := by by_contra h; exact d h
  obtain ⟨l,y,r⟩ := a.seen x.part.1 x.base
  obtain ⟨e,s⟩ := path z hu o v (only o b) r b (c i) hk t
  have := more o v e.symm y
  omega

/-- The selected efficient point itself witnesses that the domain
contains two distinct people as soon as one target fails. -/
theorem joint (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (v : ∀ l, u l ∅ < u l (F l)) (c : ∀ l, Enough u F l (k + 1))
    (x : Panel u F {l | ¬ Short u F l} X) (n : ¬ UniformEF k u X) :
    ∃ S : Set I, S.ncard = 2 ∧ supports u F S := by
  obtain ⟨i,f⟩ := not_forall.mp n
  have b : Fails u X k (X i) := f
  have p := owner hu x.po x.part.1 x.base (c i) v b
  obtain ⟨q,_,t⟩ := bad_claim hu b
  by_cases a : supports u F univ
  · exact ⟨{q,i},ncard_pair (t.ne hu),smaller a (subset_univ _)⟩
  obtain ⟨h,z⟩ := limit ⟨X,x.part.1,x.base⟩ a
  have l := z.best x.part.1 x.base
  have g := (ncard_pos (s := high u F X) (by toFinite_tac)).mpr ⟨i,p⟩
  have e : h ≠ 1 := by rintro rfl; exact n (panel hu hk v c x z)
  obtain ⟨T,s,y⟩ := z.sharp
  obtain ⟨S,d,r⟩ := exists_subset_card_eq (show 2 ≤ T.ncard by omega)
  exact ⟨S,r,smaller s d⟩

variable [Nonempty I]

theorem test (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (b : Base u (fun _ ↦ k + 1) F)
    (r : ∀ S : Set I, S.ncard = 2 → ¬ supports u F S) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ UniformEF k u X := by
  obtain ⟨X,x⟩ := Front.panel hu b.att {l | ¬ Short u F l}
  refine ⟨X,x.part,x.po,x.base,?_⟩
  by_contra n
  obtain ⟨S,e,y⟩ := joint hu hk b.pos b.cap x n
  exact r S e y

theorem counter (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (n : ¬ Solution u k) (b : Base u (fun _ ↦ k + 1) F) :
    ∃ S : Set I, S.ncard = 2 ∧ supports u F S := by
  obtain ⟨X,x⟩ := Front.panel hu b.att {l | ¬ Short u F l}
  exact joint hu hk b.pos b.cap x (fun c ↦ n ⟨X,x.part,x.po,c⟩)

theorem obstruction (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (n : ¬ Solution u k) :
    ∃ F S X, Binding u k F ∧ (S : Set I).ncard = 2 ∧
      Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ Improves u F X S := by
  obtain ⟨F,b⟩ := Ceiling.obstruction hu hk n
  obtain ⟨S,t,Y,y,w,g⟩ := counter hu hk n b.toBase
  obtain ⟨X,x,a,p,m⟩ := extend hu y
  exact ⟨F,S,X,b,t,⟨x,a⟩,p,fun i ↦ (w i).trans (m i),fun i u' ↦ (g _ u').trans_le (m i)⟩

end FairMany.Axis
