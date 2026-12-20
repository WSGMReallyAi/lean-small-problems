module

public import LeanSmallProblems.FairReserveFair
public import LeanSmallProblems.FairObservers

/-! One fixed profile, all budgets. A single target over k suffices
provided each pair has at least one positive coordinate. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {I G : Type*} [Finite G] [Finite I] {k : ℕ} {D : I → Pair G}
  {F : I → Bool → Set G} {K : I × Bool → ℕ}

def AtLeastOne (K : I × Bool → ℕ) := ∀ j, ∃ i, 0 < K (j,i)

theorem Profile.construct (d : Profile D F k) (hk : 0 < k)
    (pos : AtLeastOne K) (big : ∃ i, k < K i) :
    Solves (Common fun i E ↦ E.ncard ≤ K i) (value (grades D F)) := by
  classical
  obtain ⟨⟨a,i⟩,m⟩ := big
  choose f u using pos
  let h j := if j = a then i else f j
  obtain ⟨X,p⟩ := d.plan a h
  refine ⟨X,p.full,p.efficient d hk,p.fair d hk ?_ ?_⟩
  · simpa [h] using m
  intro j ne
  simpa [h,ne] using u j

omit [Finite I] [Finite G] in
lemma common_paired {R : Type*} [LinearOrder R] {u : I × Bool → Set G → R}
    (s : Solves (Common fun i E ↦ E.ncard ≤ K i) u) :
    Solves (Partners fun j i E ↦ E.ncard ≤ K (j,i)) u := by
  obtain ⟨X,p,po,f⟩ := s
  refine ⟨X,p,po,fun j i ↦ ?_⟩
  obtain ⟨E,_,n,t⟩ := f (j,i)
  exact ⟨E,n,t _⟩

theorem Profile.paired [Nonempty I] (d : Profile D F k)
    (s : Solves (Partners fun j i E ↦ E.ncard ≤ K (j, i)) (value (grades D F))) :
    ∃ i, k < K i := by
  by_contra! le
  obtain ⟨X,p,po,f⟩ := s
  apply d.toFamily.reserve_fails d.marks p po
  intro j i
  obtain ⟨E,c,t⟩ := f j i
  exact ⟨E,((d.normal j).rule i E).mpr (c.trans (le _)),t⟩

theorem Profile.budget_iff [Nonempty I] (d : Profile D F k) (hk : 0 < k)
    (pos : AtLeastOne K) :
    Solves (Common fun i E ↦ E.ncard ≤ K i) (value (grades D F)) ↔ ∃ i, k < K i :=
  ⟨fun p ↦ d.paired (common_paired p),d.construct hk pos⟩

theorem Profile.uniform_iff [Nonempty I] (d : Profile D F k) (hk : 0 < k)
    {b l : ℕ} (hb : 0 < b) :
    Solves (Observers b l) (value (grades D F)) ↔ k < l := by
  constructor
  · rintro ⟨X,p,po,f⟩
    have t := Observers.ef hb f
    suffices ∃ _i : I × Bool, k < l by exact this.choose_spec
    apply d.paired (K := fun _ ↦ l)
    refine ⟨X,p,po,fun j i ↦ ?_⟩
    obtain ⟨E,_,n,h⟩ := t (j,!i) (j,i)
    exact ⟨E,n,h⟩
  intro hi
  obtain ⟨a⟩ := ‹Nonempty I›
  obtain ⟨X,p,po,f⟩ := d.construct (K := fun _ ↦ l) hk
    (fun _ ↦ ⟨true,hk.trans hi⟩) ⟨(a,true),hi⟩
  exact ⟨X,p,po,fun j _ _ ↦ by
    obtain ⟨E,e,c,t⟩ := f j
    exact ⟨E,e,c,fun i _ ↦ t i⟩⟩

/-- The private pieces fill all but one position at minimum size. -/
theorem profile_exists [Nonempty I] (size : Nat.card G = Nat.card I * (4 * k + 3) + 1) :
    ∃ (D : I → Pair G) (F : I → Bool → Set G), Profile D F k := by
  let := Fintype.ofFinite I
  let B (_ : I) (_ : Bool) := k
  let w (_ : I) (_ : Bool) := k+1
  let c (_ : I) := 2*k+1
  have fit : Fits B w c (Nat.card G) := by
    refine ⟨fun _ _ ↦ Nat.lt_succ_self _,fun j ↦ by unfold B c; omega,?_⟩
    have eq (j) : cost (w j) (c j) = 4*k+3 := by unfold cost w c; omega
    simp_rw [eq]
    rw [size,Nat.card_eq_fintype_card,Finset.sum_const,Finset.card_univ,smul_eq_mul]
    omega
  obtain ⟨P,d⟩ := fit.realize
  have n (j) : (P j).M.ncard = 4*k+3 := by
    rw [← (P j).center_size,d.sizes,d.sizes,d.middle]
    unfold w c; omega
  let F j i := (P j).W (!i)
  refine ⟨P,F,d.toFamily,fun j ↦ ⟨d.safe j,d.rule j,d.sizes j,n j⟩,?_,?_⟩
  · intro j i
    exact ⟨(ncard_pos (toFinite _)).mp (by unfold F; rw [d.sizes]; exact Nat.succ_pos k),
      Subset.rfl⟩
  intro a x
  let M j := (P j).M
  have f : Feasible M := fun _ _ _ u v ↦ by_contra fun e ↦ disjoint_left.mp (d.apart e) u v
  have out : (P a).z ∉ ⋃ j, M j := by
    intro h
    obtain ⟨j,t⟩ := mem_iUnion.mp h
    rw [d.common a j] at t; exact (P j).outside t
  have eq : insert (P a).z (⋃ j, M j) = univ := by
    apply eq_of_subset_of_ncard_le (subset_univ _)
    rw [ncard_univ,ncard_insert_of_notMem out,← f.sum_sizes,size]
    simp [M,n,Nat.card_eq_fintype_card]
  have h : x ∈ insert (P a).z (⋃ j, M j) := eq.symm ▸ mem_univ x
  exact h.imp_right mem_iUnion.mp

end FairMany.Reserve
