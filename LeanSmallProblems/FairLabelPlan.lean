module

public import LeanSmallProblems.FairLabelPrice

/-! Choose one representative for each label with at least three
interested groups. All remaining slots form a single shared reserve. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G}
  {X : I × Bool → Set G} [Finite G] [Finite I]

omit [Finite G] in
lemma representatives (s : Supply D C) :
    ∃ R ⊆ activeRows D, InjOn (labelOf D) R ∧ labelOf D '' R = activeLabels D := by
  classical
  have sub : activeLabels D ⊆ range (labelOf D) := (s.active_sub).trans inter_subset_right
  choose f h using fun x : activeLabels D ↦ sub x.property
  refine ⟨range f,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact show labelOf D (f x) ∈ activeLabels D from (h x).symm ▸ x.property
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
    exact congrArg f (Subtype.ext ((h x).symm.trans (e.trans (h y))))
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact (h y).symm ▸ y.property
  exact fun t ↦ ⟨_,mem_range_self (⟨x,t⟩ : activeLabels D),h _⟩

omit [Finite I] in
lemma single_stock_size (P : PairBlock G k) : (P.SingleStock P.z).ncard + 2*k = 4*k+3 := by
  have h := ncard_sdiff_add_ncard_of_subset (show P.center ⊆ P.M from sdiff_subset)
  rw [P.size,P.center_size] at h
  rw [SingleStock,union_singleton,
    ncard_insert_of_notMem (fun t : P.z ∈ P.M \ P.center ↦ P.outside t.1)]
  omega

theorem Supply.label_plan (s : Supply D C) (room : C.ncard ≤ 2 * k * surplus D) :
    ∃ U, Partitioned U ∧ ∀ i, (D i).LabelShape (activeLabels D) (U i) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨R,sub,inj,cover⟩ := representatives s
  let B i := if i ∈ R then (D i).SingleStock (D i).z else (D i).M
  have holds (i) (m : i ∈ R) : B i = (D i).SingleStock (D i).z := ite_eq_left m
  have fixed (i) (m : i ∉ R) : B i = (D i).M := ite_eq_right m
  have mem {x i} (t : x ∈ B i) : x ∈ (D i).M ∨ (i ∈ R ∧ x = labelOf D i) := by
    by_cases m : i ∈ R
    · rw [holds i m] at t
      exact t.elim (fun h ↦ .inl h.1) (fun h ↦ .inr ⟨m,h⟩)
    rw [fixed i m] at t; exact .inl t
  have f : Feasible B := by
    intro i j x a b
    rcases mem a with u|⟨m,rfl⟩ <;> rcases mem b with v|⟨n,e⟩
    · exact by_contra fun ne ↦ disjoint_left.mp (s.apart ne) u v
    · exact False.elim (disjoint_left.mp (s.sep i) u (e.symm ▸ s.mark j))
    · exact False.elim (disjoint_left.mp (s.sep j) v (s.mark i))
    exact inj m n e
  let F := (⋃ i, B i)ᶜ
  have count : F.ncard = C.ncard + R.ncard * (2*k) := by
    have eq := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (show ∀ i ∈ Finset.univ, (B i).ncard + (if i ∈ R then 2*k else 0) = 4*k+3 from by
        intro i _
        by_cases m : i ∈ R
        · rw [holds i m,ite_eq_left m]; exact single_stock_size _
        rw [fixed i m,ite_eq_right m,(D i).size,add_zero])
    have t : Finset.univ.filter (fun i ↦ i ∈ R) = R.toFinset := by ext; simp
    rw [Finset.sum_add_distrib,f.sum_sizes,← Finset.sum_filter,t,Finset.sum_const,
      smul_eq_mul,← ncard_eq_toFinset_card',Finset.sum_const,smul_eq_mul,
      Finset.card_univ,← Nat.card_eq_fintype_card] at eq
    have c : F.ncard + (⋃ i, B i).ncard = Nat.card G := ncard_compl_add_ncard _
    rw [s.goods] at c
    omega
  have cap : F.ncard ≤ (activeRows D \ R).ncard * (2*k) := by
    have t := ncard_sdiff_add_ncard_of_subset sub
    have l : (activeLabels D).ncard = R.ncard := by rw [← cover,inj.ncard_image]
    have h := surplus_eq D
    rw [l] at h
    rw [count,show (activeRows D \ R).ncard = surplus D + R.ncard by omega,
      Nat.add_mul,Nat.mul_comm (surplus D)]
    exact Nat.add_le_add_right room _
  obtain ⟨E,e,inside,all,limit,none,_⟩ := seats cap
  have out (i) : Disjoint (B i) F :=
    disjoint_left.mpr (fun _ t v ↦ v (mem_iUnion.mpr ⟨i,t⟩))
  have avoid : Disjoint F (activeLabels D) := by
    apply disjoint_left.mpr
    intro x t m
    obtain ⟨i,u,rfl⟩ := cover.symm.subset m
    exact t (mem_iUnion.mpr ⟨i,by rw [holds i u]; exact .inr rfl⟩)
  refine ⟨fun i ↦ E i ∪ B i,⟨join_seats e f inside out,?_⟩,?_⟩
  · intro x
    by_cases m : x ∈ F
    · obtain ⟨i,v⟩ := all x m
      exact ⟨i,.inl v⟩
    obtain ⟨i,v⟩ := mem_iUnion.mp (show x ∈ ⋃ i, B i from by_contra m)
    exact ⟨i,.inr v⟩
  intro i
  change (D i).LabelShape (activeLabels D) (E i ∪ B i)
  by_cases m : i ∈ R
  · rw [none i (fun v ↦ v.2 m),empty_union,holds i m]
    exact .inl ⟨sub m,rfl⟩
  rw [fixed i m]
  refine .inr ⟨subset_union_right,disjoint_union_left.mpr
    ⟨avoid.mono_left (inside i),(s.sep i).mono_right (s.active_sub.trans inter_subset_left)⟩,?_,?_⟩
  · apply (ncard_union_le _ _).trans
    rw [(D i).size]; have := limit i; omega
  intro n
  rw [none i (fun v ↦ n v.1),empty_union]

end FairMany.PairBlock
