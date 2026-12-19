module

public import LeanSmallProblems.FairReserve

/-! Combine a strict Hall obstruction with a valuation obstruction involving
several goods. The tests can use the same candidate singleton set throughout. -/
@[expose] public section
namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {Z : I → Set G} {k d r : ℕ}

/-- A beats a disjoint one- or two-good benchmark. The benchmark dominates
all pairs in F and strictly dominates individual goods in F. For a two-good
benchmark even some one-item extension must be beaten. -/
def Demand (v : Set G → R) (F A : Set G) : Prop :=
  ∃ C, C.Nonempty ∧ C.ncard ≤ 2 ∧ Disjoint C F ∧
    (∀ x ∈ F, v {x} < v C) ∧ (∀ P ⊆ F, P.ncard ≤ 2 → v P ≤ v C) ∧
    v C < v A ∧ (C.ncard = 2 → ∃ x ∉ C, v (insert x C) < v A)

omit [Finite I] [Finite G] [Nonempty I] in
lemma Demand.restrict {v : Set G → R} {F A E : Set G} (h : Demand v F A) (sub : E ⊆ F) :
    Demand v E A := by
  obtain ⟨C,ne,c,dis,one,two,g,a⟩ := h
  exact ⟨C,ne,c,dis.mono_right sub,fun x b ↦ one x (sub b),
    fun P p ↦ two P (p.trans sub),g,a⟩

theorem Growing.Limited.stock_demands (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (hk : 0 < k) (hd : 0 < d) (dk : d ≤ k)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) (q : I) :
    ∃ s, 3 ≤ s ∧ s + (Big Z).ncard ≤ d + 2 ∧
      ∃ T ⊆ Free Z, k + 2*s ≤ d + 3 + T.ncard ∧
        ∀ A ⊆ T, A.ncard = s → ∃ i, i ≠ q ∧ Demand (u i) (Free Z) A := by
  obtain ⟨_,_,low⟩ := hz.few_roots hu m hk hd dk no
  obtain ⟨s,B,t,h,_,a,w⟩ := hz.demands hu m hk hd dk no q
  refine ⟨s,t,by omega,B ∩ Free Z,inter_subset_right,a,?_⟩
  intro A sub e
  obtain ⟨i,ne,g,b⟩ := w A (sub.trans (inter_subset_inter_right _ subset_union_left)) e
  refine ⟨i,ne,Z i,hz.ne i,hz.cap i,disjoint_left.mpr (fun _ z f ↦ f i z),
    fun x f ↦ free_low low x f i,fun P p c ↦
      hz.localBest.free_safe hu hz.toGood (free_low low) p c i,g,fun two ↦ b ?_⟩
  change (Z i).ncard ≠ 1
  omega

/-- In particular, at h=d-1 two distinct observers must exhibit the
three-good comparison on the *same* free stock, possibly on different triples. -/
theorem Growing.Limited.two_triples (hz : Limited u Z 2)
    (hu : ∀ i, StrictMono (u i)) (m : Nat.card G = Nat.card I + k + d)
    (dk : d ≤ k) (edge : (Big Z).ncard + 1 = d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ i l, i ≠ l ∧
      (∃ A ⊆ Free Z, A.ncard = 3 ∧ Demand (u i) (Free Z) A) ∧
      (∃ A ⊆ Free Z, A.ncard = 3 ∧ Demand (u l) (Free Z) A) := by
  have other (q : I) : ∃ i, i ≠ q ∧ ∃ A ⊆ Free Z, A.ncard = 3 ∧ Demand (u i) (Free Z) A := by
    obtain ⟨s,b,c,T,t,a,w⟩ := hz.stock_demands hu m (by omega) (by omega) dk no q
    obtain ⟨A,sub,_,e⟩ := exists_subset_ncard_eq (show s ≤ T.ncard by omega)
    obtain ⟨i,ne,g⟩ := w A sub e
    exact ⟨i,ne,A,sub.trans t,by omega,g⟩
  obtain ⟨q⟩ := (inferInstance : Nonempty I)
  obtain ⟨i,_,a⟩ := other q
  obtain ⟨l,ne,b⟩ := other i
  exact ⟨i,l,ne.symm,a,b⟩

/-- The Hall set and the free stock are shared by the obstructions
for every possible protected agent. b is the actual excess above n+k. -/
theorem necessary_demands (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ b h : ℕ, Nat.card G = Nat.card I + k + b ∧ b ≤ d ∧ 0 < h ∧ h < b ∧
      ∃ H F : Set G, H.ncard + h = Nat.card I ∧ F.ncard + h = k + b ∧
        Disjoint H F ∧ (∀ t, H ⊆ survivors u t) ∧
        (∀ A ⊆ H, A.Nonempty → A.ncard < (admirers u H A).ncard) ∧
        ∀ q, ∃ s, 3 ≤ s ∧ s + h ≤ b + 2 ∧
          ∃ T ⊆ F, k + 2*s ≤ b + 3 + T.ncard ∧
            ∀ A ⊆ T, A.ncard = s → ∃ i, i ≠ q ∧ Demand (u i) F A := by
  obtain ⟨b,W,e,hb,bd,w,ne,few,ac,low,eq⟩ := crowded_optimum hu hk dk m no
  have dis : Disjoint (Rigid W ∅) (Free W) :=
    disjoint_left.mpr (by rintro _ ⟨i,_,z⟩ a; exact a i z)
  have := w.two_stock e
  exact ⟨b,(Big W).ncard,e,by omega,by omega,few,Rigid W ∅,Free W,
    by omega,by omega,dis,ac.survive low,fun _ a c ↦ ac.strict_hall low a c,
    w.stock_demands hu e hk (by omega) (by omega) no⟩

/-- Trade tests on larger bundles for fewer singleton sets to check.
At r=2 this recovers the singleton-only test. At r=d+1 no Hall test remains. -/
theorem demand_hall (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (r : ℕ) (q : I)
    (test : ∀ i, i ≠ q → ∀ A, 3 ≤ A.ncard → A.ncard ≤ r → ¬ Demand (u i) A A)
    (cut : ∀ H ⊆ survivors u (Nat.card G), Nat.card I + r < H.ncard + d + 2 →
      H.ncard < Nat.card I → ∃ A ⊆ H, A.Nonempty ∧ (admirers u H A).ncard ≤ A.ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_contra no
  obtain ⟨b,h,_,_,_,_,H,F,_,_,_,survive,hall,challenge⟩ := necessary_demands hu hk dk m no
  obtain ⟨s,three,sum,T,t,num,w⟩ := challenge q
  by_cases c : s ≤ r
  · obtain ⟨A,a,_,e⟩ := exists_subset_ncard_eq (show s ≤ T.ncard by omega)
    obtain ⟨i,ne,g⟩ := w A a e
    exact test i ne A (by omega) (by omega) (g.restrict (a.trans t))
  obtain ⟨A,a,ne,z⟩ := cut H (survive _) (by omega) (by omega)
  exact z.not_gt (hall A a ne)

/-- Only small-bundle comparisons, with a completely unrestricted
exceptional agent. No conditions on the singleton rankings. -/
theorem demand_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) (dk : d ≤ k)
    (m : Nat.card G ≤ Nat.card I + k + d) (q : I)
    (test : ∀ i, i ≠ q → ∀ A, 3 ≤ A.ncard → A.ncard ≤ d + 1 → ¬ Demand (u i) A A) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  demand_hall hu hk dk m (d + 1) q test (fun _ _ _ _ ↦ by omega)

/-- A three-good test removes the entire |H|=n-4 layer of ten_hall. -/
theorem ten_triples (hu : ∀ i, StrictMono (u i)) (m : Nat.card G ≤ Nat.card I + 10)
    (q : I) (test : ∀ i, i ≠ q → ∀ A, A.ncard = 3 → ¬ Demand (u i) A A)
    (cut : ∀ H ⊆ survivors u (Nat.card G), Nat.card I < H.ncard + 4 →
      H.ncard < Nat.card I → ∃ A ⊆ H, A.Nonempty ∧ (admirers u H A).ncard ≤ A.ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y :=
  demand_hall hu (by decide) le_rfl (by omega) 3 q
    (fun i n A _ _ ↦ test i n A (by omega)) (fun H s _ ↦ cut H s (by omega))

end FairMany
