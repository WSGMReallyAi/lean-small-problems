module

public import LeanSmallProblems.FairShareRange

/-! Prescribing all receiving quantities at once. Each coordinate counts
actual goods inside a single common allocation. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {I G : Type*} {k : ℕ} {D : I → PairBlock G k} {a : I}
  {R : Set G} {v : I → ℕ}

def QuotasOn (R : Set G) (D : I → PairBlock G k) (a : I) (v : I → ℕ)
    (X : I × Bool → Set G) : Prop :=
  R ⊆ (D a).center ∧ ∃ f : R → I, (∀ x, f x ≠ a) ∧
    (∀ i, Nat.card {x // f x = i} = v i) ∧ Pattern D a R f X

def Quotas (D : I → PairBlock G k) (a : I) (v : I → ℕ)
    (X : I × Bool → Set G) : Prop :=
  ∃ R, QuotasOn R D a v X

def Admissible [Fintype I] (k : ℕ) (a : I) (v : I → ℕ) : Prop :=
  v a = 0 ∧ (∑ i, v i) ≤ 2 * k + 1 ∧ ∃ i j, i ≠ j ∧ 0 < v i ∧ 0 < v j

/-- Verify the multiplicities of the destinations obtained by labelling
each available good with one of the prescribed slots. -/
lemma slot_counts (e : (Σ i, Fin (v i)) ≃ R) (g : I) :
    Nat.card {x : R // (e.symm x).1 = g} = v g := by
  let f (i : Fin (v g)) : {x : R // (e.symm x).1 = g} :=
    ⟨e ⟨g,i⟩,by simp⟩
  have bij : Bijective f := by
    constructor
    · intro x y h
      have u : e ⟨g,x⟩ = e ⟨g,y⟩ := congrArg Subtype.val h
      simpa using e.injective u
    rintro ⟨x,h⟩
    obtain ⟨⟨j,i⟩,rfl⟩ := e.surjective x
    simp at h
    subst j
    exact ⟨i,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm.trans (Nat.card_fin _)

section Quantities
variable [Fintype I] [Finite G]

theorem Family.quotas_necessary (d : Family D) {X : I × Bool → Set G}
    (w : Weak D X) (q : Quotas D a v X) : Admissible k a v := by
  obtain ⟨R,sub,f,away,count,pat⟩ := q
  have separate := d.need_two w.1 w.2.1 w.2.2 pat
  refine ⟨?_,?_,?_⟩
  · rw [← count]
    have : IsEmpty {x // f x = a} := ⟨fun x ↦ away x.val x.property⟩
    simp
  · have eq := Nat.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Nat.card_sigma,Nat.card_coe_set_eq] at eq
    simp_rw [count] at eq
    exact eq.le.trans ((ncard_le_ncard sub).trans_eq (D a).center_size)
  have diff : ∃ x y, f x ≠ f y := by
    by_contra! same
    apply separate
    by_cases ne : Nonempty R
    · obtain ⟨x⟩ := ne
      exact ⟨f x,fun y ↦ same y x⟩
    exact ⟨a,fun y ↦ False.elim (ne ⟨y⟩)⟩
  have pos (x : R) : 0 < v (f x) := by
    rw [← count]
    have : Nonempty {y // f y = f x} := ⟨x,rfl⟩
    exact Nat.card_pos
  obtain ⟨x,y,h⟩ := diff
  exact ⟨_,_,h,pos x,pos y⟩

/-- The central goods can be freely chosen at the prescribed total. -/
theorem Family.quotas_on (d : Family D) (hk : 0 < k) (ok : Admissible k a v)
    (sub : R ⊆ (D a).center) (size : R.ncard = ∑ i, v i) :
    ∃ X, Exact D X ∧ QuotasOn R D a v X := by
  classical
  let := Fintype.ofFinite R
  let e : (Σ i, Fin (v i)) ≃ R := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_sigma,
      Nat.card_coe_set_eq,size]
    simp)
  let f : R → I := fun x ↦ (e.symm x).1
  have away (x : R) : f x ≠ a := by
    intro h
    have c : 0 < v (f x) := Nat.zero_lt_of_lt (e.symm x).2.isLt
    rw [h,ok.1] at c
    omega
  obtain ⟨i,j,ne,u,w⟩ := ok.2.2
  have diff : ∃ x y, f x ≠ f y :=
    ⟨e ⟨i,⟨0,u⟩⟩,e ⟨j,⟨0,w⟩⟩,by simpa [f] using ne⟩
  obtain ⟨X,h,p⟩ := (d.exact_pattern_iff hk sub away).mpr diff
  exact ⟨X,h,sub,f,away,slot_counts e,p⟩

theorem Family.quotas_iff (d : Family D) (hk : 0 < k) :
    (∃ X, Exact D X ∧ Quotas D a v X) ↔ Admissible k a v := by
  refine ⟨fun ⟨_,e,q⟩ ↦ d.quotas_necessary e.weak q,fun h ↦ ?_⟩
  obtain ⟨R,sub,size⟩ := exists_subset_card_eq (s := (D a).center)
    (h.2.1.trans_eq (D a).center_size.symm)
  obtain ⟨X,e,q⟩ := d.quotas_on hk h sub size
  exact ⟨X,e,R,q⟩

theorem Family.weak_quotas_iff (d : Family D) (hk : 0 < k) :
    (∃ X, Weak D X ∧ Quotas D a v X) ↔ Admissible k a v := by
  refine ⟨fun ⟨_,e,q⟩ ↦ d.quotas_necessary e q,fun h ↦ ?_⟩
  obtain ⟨X,e,q⟩ := (d.quotas_iff hk).mpr h
  exact ⟨X,e.weak,q⟩


omit [Fintype I] [Finite G] in
lemma Exact.all_budgets {X : I × Bool → Set G} (h : Exact D X) (l b : ℕ) :
    Observers b l X (contours (market D) X) :=
  fun j _ _ ↦ ⟨∅,empty_subset _,by simp,fun i _ ↦ by
    change market D i (X j \ ∅) ≤ market D i (X i)
    simpa using h.2.2 i j⟩

theorem Family.observers_iff (d : Family D) (hk : 0 < k) {l b : ℕ}
    (hl : l ≤ k) (hb : 0 < b) :
    (∃ X, Partitioned X ∧ Efficient (market D) X ∧ Quotas D a v X ∧
      Observers b l X (contours (market D) X)) ↔ Admissible k a v := by
  constructor
  · rintro ⟨X,p,po,q,h⟩
    refine d.quotas_necessary (X := X) ⟨p,po,?_⟩ q
    intro i j
    obtain ⟨E,e,m,w⟩ := Observers.ef hb h i j
    exact ⟨E,e,m.trans hl,w⟩
  intro ok
  obtain ⟨X,p,q⟩ := (d.quotas_iff hk).mpr ok
  exact ⟨X,p.1,p.2.1,q,p.all_budgets l b⟩

end Quantities

theorem Family.goods [Finite G] [Finite I] [Nonempty I] (d : Family D) :
    Nat.card G = Nat.card I * (4*k+3) + 1 := by
  let := Fintype.ofFinite I
  obtain ⟨g⟩ := ‹Nonempty I›
  let M := fun i ↦ (D i).M
  have all : (univ : Set G) = insert (D g).z (⋃ i, M i) := by
    symm
    apply eq_univ_of_forall
    intro x
    exact (d.cover g x).imp_right mem_iUnion.mpr
  have no : (D g).z ∉ ⋃ i, M i := by
    intro h
    obtain ⟨i,t⟩ := mem_iUnion.mp h
    rw [d.common g i] at t
    exact (D i).outside t
  rw [← ncard_univ,all,ncard_insert_of_notMem no,
    ncard_iUnion_of_finite (fun _ ↦ toFinite _) (fun _ _ e ↦ d.apart e),
    finsum_eq_sum_of_fintype]
  simp [size,Nat.card_eq_fintype_card]

/-- An instance for every finite index type, using the same private
supply as the original four-person obstruction. -/
abbrev Stock (J : Type*) (k : ℕ) := Option (J × Private k)

def copies (J : Type*) (k : ℕ) (g : J) : PairBlock (Stock J k) k where
  M := range (fun x ↦ some (g,x))
  W i := range (fun x : Fin (k+1) ↦ some (g,Sum.inl (i,x)))
  z := none
  outside := by simp
  size := by
    rw [ncard_range_of_injective (by intro x y e; simpa using e),private_size]
  small i := by
    rw [ncard_range_of_injective (by intro x y e; simpa using e),Nat.card_fin]
  sub i := by rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
  apart i := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    simp at e

theorem copies_family (J : Type*) (k : ℕ) : Family (copies J k) where
  common _ _ := rfl
  apart := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact ne (congrArg Prod.fst (Option.some.inj e).symm)
  cover := by
    rintro _ (_|⟨g,x⟩)
    · exact .inl rfl
    exact .inr ⟨g,x,rfl⟩

end FairMany.PairBlock
