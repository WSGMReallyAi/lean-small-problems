module

public import LeanSmallProblems.FairCeilingBench

/-! When a proper group cannot attain their thresholds by singletons,
a counterexample would let this entire group be paid with k+1 goods
still free. All other people retain one good each. -/

@[expose] public section
namespace FairMany.Ceiling
open Set Growing Front

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X H : I → Set G} {D : Set I} {i j : I} {k : ℕ} {p : I → ℕ}

def Room (u : I → Set G → R) (k : ℕ) (D : Set I) :=
  ∃ W, Feasible W ∧ (∀ i, (W i).Nonempty) ∧ Single D W ∧
    (∀ i ∈ D, Pays (u i) k (W i)) ∧ k + 1 ≤ (Free W).ncard

lemma single_trim (x : Feasible X) (v : ∀ i, (X i).Nonempty) (D : Set I) :
    ∃ T, Feasible T ∧ Single D T ∧ (∀ i ∈ D, T i = X i) ∧
      ∀ i ∉ D, ∃ z ∈ X i, X i \ {z} ⊆ Free T := by
  classical
  choose z hz using v
  let T i := if i ∈ D then X i else {z i}
  have sub (i) : T i ⊆ X i := by
    unfold T; split
    · exact Subset.rfl
    exact singleton_subset_iff.mpr (hz i)
  refine ⟨T,fun _ _ _ g h ↦ x (sub _ g) (sub _ h),fun i d ↦ by simp [T,d],
    fun i d ↦ by simp [T,d],?_⟩
  intro i d
  refine ⟨z i,hz i,?_⟩
  intro l b j t
  have eq := x (sub _ t) b.1
  exact b.2 (by simpa [T,eq,d] using t)

variable [Finite G]

lemma Binding.prepare (b : Binding u k F)
    (hu : ∀ i, StrictMono (u i))
    (r : ∀ i ∈ D, ∀ z, ∀ A : Set G, A.ncard = k + 1 → u i {z} < u i A) :
    ∃ H, Group u H k D ∧ (∀ i ∈ D, (H i).ncard = k + 1) ∧
      (∃ Z, Feasible Z ∧ Meets u H Z ∧ Single D Z) := by
  classical
  obtain ⟨X,x,m⟩ := b.att
  have ne (i) : (X i).Nonempty := by
    by_contra! h
    exact (b.pos i).not_ge (h ▸ m i : u i (F i) ≤ u i ∅)
  obtain ⟨T,t,s,g,_⟩ := single_trim x ne D
  have low (i : I) : ∃ A : Set G, A.ncard = k + 1 ∧ ∀ B : Set G,
      B.ncard = k + 1 → u i A ≤ u i B := by
    obtain ⟨A,c,_,_⟩ := b.active i
    have z := ncard_le_ncard (subset_univ A)
    rw [ncard_univ] at z
    exact worst u i (c.symm.le.trans z)
  choose B size least using low
  let H i := if i ∈ D then B i else T i
  have eq (i) (d : i ∈ D) : H i = B i := by simp [H,d]
  have v : Meets u H T := by
    intro i
    by_cases d : i ∈ D
    · rw [eq _ d,g _ d]
      obtain ⟨A,c,e⟩ := b.pay m i
      exact (least i A c).trans e
    simp [H,d]
  refine ⟨H,⟨⟨T,t,v⟩,?_,?_,?_⟩,fun i d ↦ by rw [eq i d,size],T,t,v,s⟩
  · intro i
    by_cases d : i ∈ D
    · rw [eq _ d]
      exact hu i (empty_ssubset.mpr ((ncard_pos (by toFinite_tac)).mp (by rw [size]; omega)))
    obtain ⟨z,a⟩ := ncard_eq_one.mp (s i d)
    rw [show H i = T i by simp [H,d],a]
    exact hu i empty_ssubset_singleton
  · intro i d A z _
    rw [eq _ d]
    exact least i A z
  intro i d _ _ _ z
  rw [eq _ d]
  exact (r i d z (B i) (size i)).le

variable [Finite I]

theorem reserve [Nonempty I] (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (o : Dᶜ.Nonempty)
    (r : ∀ i ∈ D, ∀ z, ∀ A : Set G, A.ncard = k + 1 → u i {z} < u i A)
    (n : ¬ Solution u k) : Room u k D := by
  obtain ⟨F,b⟩ := obstruction hu h n
  obtain ⟨H,g,d,a⟩ := b.prepare hu r
  obtain ⟨L,l,y,z⟩ := g.bench a
  obtain ⟨X,x⟩ := Front.panel hu l.att Dᶜ
  obtain ⟨j,e,bad⟩ := l.outside hu x o n
  have large := fail_large hu bad
  have mute (i) (p : i ∈ D) (w) : u i {w} < u i (L i) :=
    (r i p w (H i) (d _ p)).trans_le (z i)
  have two (i) (p : i ∈ D) : 2 ≤ (X i).ncard := by
    have := (ncard_pos (by toFinite_tac)).mpr (l.ne x.base i)
    by_contra! sm
    obtain ⟨w,eq⟩ := ncard_eq_one.mp (show (X i).ncard = 1 by omega)
    exact (mute i p w).not_ge (by rw [← eq]; exact x.base i)
  obtain ⟨W,w,s,t,f⟩ := single_trim x.part.1 (l.ne x.base) D
  refine ⟨W,w,?_,s,?_,?_⟩
  · intro i
    by_cases p : i ∈ D
    · rw [t _ p]; exact l.ne x.base i
    exact (ncard_pos (by toFinite_tac)).mp (by rw [s _ p]; omega)
  · intro i p
    rw [t _ p]
    exact ⟨H i,d _ p,(z i).trans (x.base i)⟩
  obtain ⟨q,uQ,v⟩ := f j e
  have c := ncard_le_ncard v
  rw [ncard_sdiff_singleton_of_mem uQ] at c
  by_contra! sm
  have eq : (X j).ncard = k + 1 := by omega
  apply y.guard l hu h x.part x.base two (fun i p q ↦ (mute i p q).le) e eq _ bad
  intro i p a
  obtain ⟨v',t',h'⟩ := f i p
  have dis : Disjoint (X i \ {v'}) (X j \ {q}) :=
    disjoint_left.mpr fun _ a' b' ↦ a (x.part.1 a'.1 b'.1)
  have c' := ncard_le_ncard (union_subset h' v)
  rw [ncard_union_eq dis,ncard_sdiff_singleton_of_mem t',ncard_sdiff_singleton_of_mem uQ] at c'
  have := (ncard_pos (by toFinite_tac)).mpr (l.ne x.base i)
  omega

/-- In particular only the charges of a proper subset matter. -/
theorem inclusive [Nonempty I] (hu : ∀ i, StrictMono (u i)) (h : 0 < k)
    (S : Finset I) (o : ∃ j, j ∉ S) (r : ∀ i ∈ S, 0 < p i)
    (price : ∀ i ∈ S, ∀ B, B.ncard ≤ p i → ∀ A : Set G, A.ncard = k + 1 → u i B < u i A)
    (m : Nat.card G ≤ Nat.card I + k + ∑ i ∈ S, p i) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  let := Fintype.ofFinite I
  by_contra n
  obtain ⟨j,g⟩ := o
  have v : (S : Set I)ᶜ.Nonempty := ⟨j,g⟩
  obtain ⟨W,w,e,_,paid,c⟩ := reserve hu h v
    (fun i d z ↦ price i d {z} (by rw [ncard_singleton]; exact r i d)) n
  let a i := 1 + if i ∈ S then p i else 0
  have cost (i) : a i ≤ (W i).ncard := by
    by_cases d : i ∈ S
    · obtain ⟨A,y,t⟩ := paid i d
      have u' : p i < (W i).ncard := lt_of_not_ge fun r ↦ (price i d _ r A y).not_ge t
      simp only [a,ite_eq_left d]; omega
    simp only [a,ite_eq_right d]; exact (ncard_pos (by toFinite_tac)).mpr (e i)
  have z := charge (w := Set.ncard) (fun _ _ d ↦ (ncard_union_eq d).ge) w cost
    Finset.univ (Free W)ᶜ (fun i _ _ g t ↦ t i g)
  have eq : ∑ i, (if i ∈ S then p i else 0) = ∑ i ∈ S, p i := by
    rw [← Finset.sum_filter]; simp
  have q : Nat.card I + ∑ i ∈ S, p i ≤ (Free W)ᶜ.ncard := by
    simpa [a,Finset.sum_add_distrib,eq,Nat.card_eq_fintype_card] using z
  have := ncard_add_ncard_compl (Free W)
  omega

end FairMany.Ceiling
