module

public import LeanSmallProblems.FairCeilingStock

/-! A single agent can force the whole range n+k+d. The restriction
on their valuation is only between two separated cardinality layers,
and can be weakened to a test conditional on the shared matching. -/
@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front Function

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X : I → Set G} {i j : I} {k d : ℕ} {f : I → G} {P : Set G}

structure Seed (u : I → Set G → R) (f : I → G) (P : Set G) : Prop where
  inj : Injective f
  cover : Pᶜ ⊆ range f
  safe : ∀ z ∈ P, ∀ l, u l {z} ≤ u l {f l}
  strict : ∀ z ∈ P, ∀ l, f l ∉ P → u l {z} < u l {f l}

lemma Seed.ok (s : Seed u f P) : Feasible (fun l ↦ {f l}) :=
  fun _ _ _ a b ↦ s.inj ((mem_singleton_iff.mp a).symm.trans b)

lemma other (i : I) (n : ¬ Solution u k) (x : Partitioned X) (p : Efficient u X) :
    ({i}ᶜ : Set I).Nonempty := by
  by_contra! e
  have same (l : I) : l = i := by
    by_contra h
    have d : l ∈ ({i}ᶜ : Set I) := h
    rw [e] at d
    exact d
  refine n ⟨X,x,p,fun j ↦ ⟨∅,empty_subset _,by simp,fun q ↦ ?_⟩⟩
  rw [same j,same q,sdiff_empty]

variable [Finite I] [Finite G]

theorem Seed.limit (s : Seed u f P) (hu : ∀ i, StrictMono (u i))
    (h : 2 ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (b : Group u F k {i}) (x : Panel u F {i}ᶜ X)
    (v : ∀ l, u l {f l} ≤ u l (X l)) (n : ¬ Solution u k) :
    (X i).ncard ≤ d := by
  obtain ⟨j,g,y⟩ := b.outside hu x (other i n x.part x.po) n
  have e : i ≠ j := fun z ↦ g z.symm
  by_contra! t
  obtain ⟨_,q,z⟩ := pair_large x.part.1 (b.ne x.base) e t (fail_large hu y) (by omega)
  have c : ({i,j} : Set I).ncard < (X j).ncard := by rw [ncard_pair e]; omega
  obtain ⟨l,r,w⟩ := pool_hit s.inj s.cover s.strict x.part.1 (fun i _ ↦ v i) z
    (show j ∈ ({i,j} : Set I) by simp) c
  exact leave_one hu q.le r (fun i ↦ (s.safe l w i).trans (v i)) y

/-- Worst value among (k+1)-sets available to i, with the other
singleton benchmarks held fixed. -/
def ReservePay (u : I → Set G → R) (f : I → G) (k : ℕ) (i : I) (B : Set G) :=
  ∃ A : Set G, A.ncard = k + 1 ∧ Available u (fun l ↦ {f l}) i A ∧ u i A ≤ u i B

omit [Finite I] in
lemma Seed.available (s : Seed u f P) (i : I) (m : Nat.card I + k ≤ Nat.card G) :
    ∃ A : Set G, A.ncard = k + 1 ∧ Available u (fun l ↦ {f l}) i A := by
  let Z l := ({f l} : Set G)
  have card : (Free Z).ncard + Nat.card I = Nat.card G := by
    have eq : Free Z = (range f)ᶜ := by ext; simp [Free,Z,eq_comm]
    rw [eq,← ncard_range_of_injective s.inj,add_comm,ncard_add_ncard_compl]
  obtain ⟨W,w,c,o⟩ := give s.ok (singleton_nonempty (f i)) (show k ≤ (Free Z).ncard by omega)
  obtain ⟨A,a,v⟩ := exists_subset_card_eq c
  exact ⟨A,v,W,w,a,fun l r ↦ by rw [o l r]⟩

/-- In a negative instance each protected benchmark can be met with
at most d goods for the designated person, while all people retain
the common singleton benchmarks. The allocation may depend on i. -/
theorem Seed.cheap [Nonempty I] (s : Seed u f P) (hu : ∀ i, StrictMono (u i))
    (h : 2 ≤ k) (m : Nat.card G ≤ Nat.card I + k + d)
    (c : Nat.card I + k ≤ Nat.card G) (n : ¬ Solution u k) (i : I) :
    ∃ X, Feasible X ∧ (∀ l, u l {f l} ≤ u l (X l)) ∧
      (X i).ncard ≤ d ∧ ReservePay u f k i (X i) := by
  classical
  let Z l := ({f l} : Set G)
  obtain ⟨A,⟨r,w⟩,low⟩ := Set.Finite.exists_minimalFor (u i)
    {A | A.ncard = k + 1 ∧ Available u Z i A} (by toFinite_tac) (s.available i c)
  have pd : 1 ≤ d := by
    by_contra! y
    obtain ⟨X,x,q,p,a⟩ := few_goods hu (show 0 < k by omega) (by omega)
    exact n ⟨X,⟨x,q⟩,p,a⟩
  by_cases b : u i A ≤ u i (Z i)
  · exact ⟨Z,s.ok,fun _ ↦ le_rfl,by simpa [Z] using pd,A,r,w,b⟩
  let F l := if l = i then A else Z l
  have g : Meets u Z F := by
    intro l
    by_cases a : l = i
    · simpa [F,a] using (lt_of_not_ge b).le
    simp [F,a]
  have e : Group u F k {i} := by
    refine ⟨?_,fun l ↦ (hu l (show ∅ ⊂ Z l from empty_ssubset_singleton)).trans_le
      (g l),?_,?_⟩
    · obtain ⟨Y,y,sub,t⟩ := w
      refine ⟨Y,y,?_⟩
      intro l
      by_cases a : l = i
      · simpa [F,a] using (hu i).monotone sub
      simpa [F,a] using t l a
    · rintro _ (rfl : _ = i) B z v
      simp only [F,ite_true]
      exact le_of_not_gt fun t ↦ t.not_ge (low (j := B) ⟨z,v.lower g⟩ t.le)
    rintro l (rfl : l = i) j (rfl : j = l) a
    exact False.elim (a rfl)
  obtain ⟨X,x⟩ := Front.panel hu e.att {i}ᶜ
  have v : Meets u Z X := fun l ↦ (g l).trans (x.base l)
  exact ⟨X,x.part.1,v,s.limit hu h m e x v n,A,r,w,by simpa [F] using x.base i⟩

variable [Nonempty I]

theorem cheap_joint (hu : ∀ i, StrictMono (u i)) (p : 0 < k) (a : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (n : ¬ Solution u k) :
    ∃ f P, Seed u f P ∧ ∀ i, ∃ X, Feasible X ∧ (∀ l, u l {f l} ≤ u l (X l)) ∧
      (X i).ncard ≤ d ∧ ReservePay u f k i (X i) := by
  have c : Nat.card I + k + 1 < Nat.card G := by
    by_contra! z
    obtain ⟨X,x,r,v,s⟩ := extra_goods p z hu
    exact n ⟨X,⟨x,r⟩,v,s⟩
  obtain ⟨f,P,inj,_,r,s,b⟩ := pool_exists u (by omega)
  have g : Seed u f P := ⟨inj,r,s,b⟩
  exact ⟨f,P,g,g.cheap hu (by omega) m (by omega) n⟩

/-- The other agents' preferences are unrestricted except for strict
inclusion monotonicity. It suffices to separate the d and k+1 layers. -/
theorem separated (hu : ∀ i, StrictMono (u i)) (p : 0 < k) (a : d ≤ k) (i : I)
    (g : ∀ B : Set G, B.ncard ≤ d → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A)
    (m : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  by_contra n
  obtain ⟨_,_,_,v⟩ := cheap_joint hu p a m n
  obtain ⟨X,_,_,b,A,r,_,s⟩ := v i
  exact (g _ b _ r).not_ge s

theorem one (hu : ∀ i, StrictMono (u i)) (p : 0 < k) (i : I) (g : Gap (u i) k)
    (m : Nat.card G ≤ Nat.card I + 2 * k) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X :=
  separated hu p le_rfl i g (by omega)

end FairMany.Ceiling
