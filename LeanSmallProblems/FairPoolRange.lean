module

public import LeanSmallProblems.FairPoolKept

/-! With no restrictions on the final allocation, the obstruction
for positive budgets occurs precisely at one common unit and at most two groups. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {C : Set G} {X : I × Bool → Set G}
variable [Finite G] [Finite I] [Nonempty I]

omit [Finite G] [Finite I] [Nonempty I] in
lemma Supply.one (s : Supply D C) (one : C.ncard = 1) :
    Family D ∧ exchangeable D C = market D := by
  obtain ⟨x,h⟩ := ncard_eq_one.mp one
  have eq (g) : (D g).z = x := mem_singleton_iff.mp (h ▸ s.mark g)
  have family : Family D := by
    refine ⟨fun g i ↦ (eq g).trans (eq i).symm,s.apart,fun g y ↦ ?_⟩
    rw [eq]
    simpa [h] using s.cover y
  refine ⟨family,?_⟩
  funext p A
  have same : (D p.1).view C A = A := by
    unfold view
    split
    · rename_i t
      obtain ⟨y,a,b⟩ := t
      rw [h,mem_singleton_iff] at b
      exact insert_eq_of_mem ((by rw [eq,b] : y = (D p.1).z) ▸ a)
    rfl
  unfold exchangeable market pooled rank
  rw [same]
  rfl

omit [Finite I] [Nonempty I] in
lemma shares_pair (a : I) (big : 2 ≤ C.ncard) :
    ∃ E : I × Bool → Set G, Shares C E ∧ Together E := by
  classical
  obtain ⟨x,h,y,t,ne⟩ := (one_lt_ncard (toFinite C)).mp big
  let send (w : G) : I × Bool := (a,decide (w = x))
  let E (i : I × Bool) := {w | w ∈ C ∧ send w = i}
  refine ⟨E,⟨fun _ _ _ l r ↦ l.2.symm.trans r.2,fun _ _ e ↦ e.1,
    fun w m ↦ ⟨send w,m,rfl⟩⟩,?_⟩
  intro g
  by_cases e : g = a
  · subst g
    exact iff_of_true ⟨x,h,by simp [send]⟩ ⟨y,t,by simp [send,ne.symm]⟩
  have none (i : Bool) : ¬ (E (g,i)).Nonempty := by
    rintro ⟨w,_,u⟩
    exact e (congrArg Prod.fst u.symm)
  exact iff_of_false (none _) (none _)

theorem Supply.positive_iff (s : Supply D C) (hk : 0 < k) {l b : ℕ}
    (lo : 0 < l) (hi : l ≤ k) (hb : 0 < b) :
    (∃ X, Partitioned X ∧ Efficient (exchangeable D C) X ∧
      Observers b l X (contours (exchangeable D C) X)) ↔
      2 ≤ C.ncard ∨ 3 ≤ Nat.card I := by
  obtain ⟨a⟩ := ‹Nonempty I›
  by_cases big : 2 ≤ C.ncard
  · refine iff_of_true ?_ (.inl big)
    obtain ⟨E,e,t⟩ := shares_pair a big
    obtain ⟨X,p,po,_,f⟩ := s.realize e t hk
    exact ⟨X,p,po,common_observers f lo⟩
  have pos := (ncard_pos (toFinite C)).mpr ⟨_,s.mark a⟩
  obtain ⟨d,e⟩ := s.one (by omega)
  rw [e,or_iff_right big]
  constructor
  · rintro ⟨X,p,po,f⟩
    refine d.three (X := X) ⟨p,po,?_⟩
    intro i j
    obtain ⟨R,r,n,t⟩ := Observers.ef hb f i j
    exact ⟨R,r,n.trans hi,t⟩
  intro n
  obtain ⟨X,h⟩ := (d.exact_iff hk).mpr n
  exact ⟨X,h.1,h.2.1,h.all_budgets _ _⟩

omit [Nonempty I] in
theorem Supply.goods (s : Supply D C) :
    Nat.card G = Nat.card I * (4 * k + 3) + C.ncard := by
  let := Fintype.ofFinite I
  have eq : (univ : Set G) = (⋃ i, (D i).M) ∪ C := by
    symm
    exact eq_univ_of_forall fun x ↦ (s.cover x).symm.imp_left mem_iUnion.mpr
  have dis : Disjoint (⋃ i, (D i).M) C := disjoint_iUnion_left.mpr s.sep
  rw [← ncard_univ,eq,ncard_union_eq dis,ncard_iUnion_of_finite
    (fun i ↦ toFinite (D i).M) (fun _ _ ne ↦ s.apart ne),finsum_eq_sum_of_fintype]
  simp [size,Nat.card_eq_fintype_card]

abbrev PoolStock (I J : Type*) (k : ℕ) := J ⊕ (I × Private k)

def poolCopies (I : Type*) {J : Type*} (z : J) (k : ℕ) (g : I) :
    PairBlock (PoolStock I J k) k where
  M := range (fun x ↦ Sum.inr (g,x))
  W i := range (fun x : Fin (k + 1) ↦ Sum.inr (g,Sum.inl (i,x)))
  z := Sum.inl z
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

theorem poolCopies_supply (I : Type*) {J : Type*} (z : J) (k : ℕ) :
    Supply (poolCopies I z k) (range Sum.inl) where
  mark _ := ⟨z,rfl⟩
  sep _ := disjoint_left.mpr (by rintro _ ⟨x,rfl⟩ ⟨y,h⟩; cases h)
  apart := by
    intro i j ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    exact ne (congrArg Prod.fst (Sum.inr.inj e).symm)
  cover := by
    rintro (x|⟨g,x⟩)
    · exact .inl ⟨x,rfl⟩
    exact .inr ⟨g,x,rfl⟩

end FairMany.PairBlock
