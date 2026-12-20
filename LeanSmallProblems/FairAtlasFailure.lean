module

public import LeanSmallProblems.FairAtlasTables
public import LeanSmallProblems.FairMonotone

/-! A purely finite obstruction for any family of deletion checks. -/
@[expose] public section
namespace FairMany.Atlas
open Set Reserve Deletion

variable {I G : Type} {F : Tests I} {P : Set (Plan I G)} {w : Ranks I G}
  {u : I → Set G → ℕ}

structure Challenge (I G : Type) where
  target : Plan I G → I
  group : Plan I G → Set I
  limit : Plan I G → ℕ
  agent : Plan I G → Set G → I

def legal (F : Tests I) (P : Set (Plan I G)) (c : Challenge I G) :=
  ∀ X ∈ P, F (c.target X) (c.group X) (c.limit X) ∧
    c.limit X < (X (c.target X)).ncard ∧
    ∀ D ⊆ X (c.target X), D.ncard = c.limit X → c.agent X D ∈ c.group X

def Challenge.asks (c : Challenge I G) : Requests I G :=
  fun X i A ↦ ∃ D ⊆ X (c.target X), D.ncard = c.limit X ∧
    i = c.agent X D ∧ A = X (c.target X) \ D

variable [Finite G] [Nonempty I]

omit [Finite G] in
theorem Exact.challenge (h : Exact P w u) (no : ¬ Solves (examine F) u) :
    ∃ c, legal F P c ∧ Respects P c.asks u := by
  classical
  have get (X : Plan I G) : ∃ (j : I) (S : Set I) (l : ℕ), X ∈ P →
      F j S l ∧ l < (X j).ncard ∧ ∀ D ⊆ X j, D.ncard = l →
        ∃ i ∈ S, u i (X i) < u i (X j \ D) := by
    by_cases x : X ∈ P
    · obtain ⟨a,b⟩ := (h.frontier X).mp x
      have bad : ¬ examine F X (contours u X) := fun f ↦ no ⟨X,a,b,f⟩
      unfold examine contours at bad
      simp only [mem_ofPred_eq] at bad
      push Not at bad
      obtain ⟨j,S,l,f,e⟩ := bad
      refine ⟨j,S,l,fun _ ↦ ⟨f,?_,fun D d q ↦ e D d q.le⟩⟩
      by_contra! t
      obtain ⟨i,_,r⟩ := e _ Subset.rfl t
      exact r.not_ge ((h.strict i).monotone (by simp))
    exact ⟨Classical.arbitrary I,∅,0,fun a ↦ False.elim (x a)⟩
  choose j S l test using get
  have pick (X : Plan I G) (D : Set G) : ∃ i, X ∈ P → D ⊆ X (j X) → D.ncard = l X →
      i ∈ S X ∧ u i (X i) < u i (X (j X) \ D) := by
    by_cases a : X ∈ P ∧ D ⊆ X (j X) ∧ D.ncard = l X
    · obtain ⟨i,b,e⟩ := (test X a.1).2.2 D a.2.1 a.2.2
      exact ⟨i,fun _ _ _ ↦ ⟨b,e⟩⟩
    exact ⟨Classical.arbitrary I,fun x b e ↦ False.elim (a ⟨x,b,e⟩)⟩
  choose i v using pick
  refine ⟨⟨j,S,l,i⟩,fun X x ↦ ⟨(test X x).1,(test X x).2.1,
    fun D d q ↦ (v X D x d q).1⟩,?_⟩
  rintro X x _ _ ⟨D,d,q,rfl,rfl⟩
  exact (v X D x d q).2

omit [Finite G] [Nonempty I] in
theorem Exact.no_solution (h : Exact P w u) {c : Challenge I G}
    (a : legal F P c) (e : Respects P c.asks u) : ¬ Solves (examine F) u := by
  rintro ⟨X,g,b,f⟩
  have x := (h.frontier X).mpr ⟨g,b⟩
  obtain ⟨t,l,z⟩ := a X x
  obtain ⟨D,d,m,v⟩ := f _ _ _ t
  obtain ⟨H,s,r,q⟩ := exists_subsuperset_card_eq d m l.le
  have strict := e X x (c.agent X H) _ ⟨H,r,q,rfl,rfl⟩
  exact strict.not_ge (((h.strict _).monotone (sdiff_subset_sdiff_right s)).trans (v _ (z _ r q)))

variable [Finite I]

theorem failure_iff :
    ¬ Passes (G := G) (examine F) ↔
      ∃ (P : Set (Plan I G)) (w : Ranks I G) (c : Challenge I G),
        (∀ X ∈ P, ∀ i, w X i < 2 ^ Nat.card G) ∧ legal F P c ∧ Complete P w c.asks := by
  constructor
  · intro no
    rw [cover_iff_bounded] at no
    push Not at no
    obtain ⟨v,m,bound,bad⟩ := no
    obtain ⟨c,a,t⟩ := (exact_front m).challenge bad
    exact ⟨front v,pay v,c,fun _ _ i ↦ bound i _,a,(exact_front m).complete t⟩
  rintro ⟨P,w,c,_,a,h⟩ yes
  obtain ⟨v,b,t,_⟩ := complete_iff.mp h
  exact b.no_solution a t (yes.solve b.strict)

def all (I : Type) (k : ℕ) : Tests I := fun _ S l ↦ S = univ ∧ l = k

theorem universal_iff {n m k : ℕ} (hn : 0 < n) :
    ¬ Universal n m k ↔
      ∃ (P : Set (Plan (Fin n) (Fin m))) (w : Ranks (Fin n) (Fin m))
        (c : Challenge (Fin n) (Fin m)), (∀ X ∈ P, ∀ i, w X i < 2 ^ m) ∧
        legal (all (Fin n) k) P c ∧ Complete P w c.asks := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have key := failure_iff (G := Fin m) (F := all (Fin n) k)
  simp only [Nat.card_fin] at key
  rw [← key]
  have eq : examine (G := Fin m) (all (Fin n) k) =
      Common (fun _ D ↦ D.ncard ≤ k) := by
    funext X C
    simp [examine,Common,all]
  rw [eq]; rfl

end FairMany.Atlas
