module

public import LeanSmallProblems.FairShareRoute

/-! Simultaneous realization of a whole prescribed transfer pattern.
No deletion is needed for any observer. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} [Finite I] [Finite G] {k : ℕ} {D : I → PairBlock G k}
  {a : I} {R : Set G}

def Exact (D : I → PairBlock G k) (X : I × Bool → Set G) : Prop :=
  Partitioned X ∧ Efficient (market D) X ∧ ∀ i j, market D i (X j) ≤ market D i (X i)

def Route.Realized (r : Route D a R) (X : I × Bool → Set G) : Prop :=
  ∀ g, X (g, true) ∪ X (g, false) = r.pool g ∧ r.extra g ⊆ X (g, true)

theorem Route.realize (r : Route D a R) (d : Family D) (hk : 0 < k) :
    ∃ X, Exact D X ∧ r.Realized X := by
  classical
  choose A B dis join ex peace src rest using r.plan d hk
  let X (p : I × Bool) := if p.2 then A p.1 else B p.1
  have sub (g i) : X (g,i) ⊆ r.pool g := by
    rw [← join g]
    cases i
    · exact subset_union_right
    exact subset_union_left
  have full : Partitioned X := by
    constructor
    · rintro ⟨g,i⟩ ⟨h,j⟩ x u v
      have e := (r.full d).1 (sub g i u) (sub h j v)
      subst h
      by_cases eq : i = j
      · rw [eq]
      have t : j = !i := by simp [Bool.eq_not_iff,Ne.symm eq]
      subst j
      cases i
      · exact False.elim (disjoint_left.mp (dis g) v u)
      exact False.elim (disjoint_left.mp (dis g) u v)
    intro x
    obtain ⟨g,m⟩ := (r.full d).2 x
    rw [← join g] at m
    exact m.elim (fun h ↦ ⟨(g,true),h⟩) (fun h ↦ ⟨(g,false),h⟩)
  have card (g : I) : mass X g = (r.pool g).ncard := by
    rw [← join g,ncard_union_eq (dis g)]
    rfl
  have po := efficient_many (D := D) full a (fun g ↦ d.common g a) (src a rfl) rest
    (fun g ne ↦ by rw [card,card]; exact r.bound d ne)
  refine ⟨X,⟨full,po,?_⟩,fun g ↦ ⟨join g,ex g⟩⟩
  rintro ⟨g,i⟩ ⟨h,j⟩
  by_cases e : g = h
  · subst h
    by_cases u : i = j
    · rw [u]
    have t : j = !i := by simp [Bool.eq_not_iff,Ne.symm u]
    subst j
    cases i
    · exact ((D g).gain false (peace g).2.2.2).le
    exact ((D g).gain true (peace g).2.2.1).le
  have low := (D g).center_low hk i (r.foreign d e (sub h j))
  have high : 1 ≤ (D g).level i (X (g,i)) := by
    cases i
    · exact (peace g).2.1
    exact (peace g).1
  exact ((D g).gain i (low.trans_le high)).le

omit [Finite I] in
lemma diverse_embedding (f : R ↪ I) (h : 2 ≤ R.ncard) : ∃ x y, f x ≠ f y := by
  by_contra! all
  have small : R.ncard ≤ 1 := by
    apply ncard_le_one_iff_subsingleton.mpr
    exact fun x hx y hy ↦ congrArg Subtype.val (f.injective (all ⟨x,hx⟩ ⟨y,hy⟩))
  omega

/-- The central goods and their destination pairs can be prescribed at
once. The equivalence may be any chosen matching. -/
theorem Family.matching (d : Family D) (hk : 0 < k)
    (sub : R ⊆ (D a).center) (two : 2 ≤ R.ncard) {S : Set I} (avoid : a ∉ S)
    (e : R ≃ S) :
    ∃ X, Exact D X ∧ (D a).z ∈ X (a, true) ∧
      (∀ x : R, x.val ∈ X ((e x).val, true)) ∧
      ∀ g, (D g).M \ R ⊆ X (g, true) ∪ X (g, false) := by
  let f := e.toEmbedding.trans (Embedding.subtype _)
  let r : Route D a R := ⟨sub,f,diverse_embedding f two,
    fun x h ↦ avoid (h ▸ (e x).property)⟩
  obtain ⟨X,p,z⟩ := r.realize d hk
  refine ⟨X,p,(z a).2 (.inl ⟨rfl,rfl⟩),fun x ↦ ?_,fun g ↦ ?_⟩
  · exact (z _).2 (.inr ⟨x.property,rfl⟩)
  rw [(z g).1]
  exact subset_union_left

theorem Family.exists_route (d : Family D) (hk : 0 < k) (a : I)
    {s : ℕ} (lo : 2 ≤ s) (hi : s ≤ 2 * k + 1) (room : s < Nat.card I) :
    ∃ R : Set G, R.ncard = s ∧ ∃ r : Route D a R, ∃ X, Exact D X ∧ r.Realized X := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨R,sub,num⟩ := exists_subset_card_eq (s := (D a).center) (by rwa [center_size] : s ≤ _)
  let := Fintype.ofFinite R
  have cap : Fintype.card R ≤ Fintype.card {g : I // g ≠ a} := by
    rw [Fintype.card_subtype_compl (fun g ↦ g = a)]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,num]
    simp only [Nat.card_eq_fintype_card] at room
    simp
    omega
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le cap
  let t := f.trans (Embedding.subtype _)
  let r : Route D a R := ⟨sub,t,diverse_embedding t (by omega),fun x ↦ (f x).property⟩
  exact ⟨R,num,r,r.realize d hk⟩

end FairMany.PairBlock
