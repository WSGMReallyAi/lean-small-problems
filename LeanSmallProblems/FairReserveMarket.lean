module

public import LeanSmallProblems.FairReservePair

/-! All pairs use one and the same reserve good, regardless of
the number of pairs. -/
@[expose] public section
namespace FairMany.Reserve
open Set

variable {G I : Type*} {D : I → Pair G}
  {F : I → Bool → Set G} {X : I × Bool → Set G}

noncomputable def grades (D : I → Pair G) (F : I → Bool → Set G)
    (p : I × Bool) := (D p.1).grade (F p.1) p.2

open Classical in
noncomputable def row (a : I) (L : Bool → Set G) (p : I × Bool) :=
  if p.1 = a then L p.2 else ∅

lemma row_feasible {L : Bool → Set G} (a : I) (l : Feasible L) : Feasible (row a L) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ x h t
  by_cases e : i = a
  · by_cases f : j = a
    · subst i; subst j
      simp only [row,ite_true] at h t
      rw [l h t]
    simp [row,f] at t
  simp [row,e] at h

structure Family (D : I → Pair G) : Prop where
  common : ∀ i j, (D i).z = (D j).z
  apart : ∀ ⦃i j⦄, i ≠ j → Disjoint (D i).M (D j).M
  safe : ∀ i, (D i).Safe

def Partners (K : I → Bool → Set G → Prop) : Rule (I × Bool) G :=
  fun X C ↦ ∀ g i, ∃ E, K g i E ∧ X (g,i) \ E ∈ C (g,!i)

theorem Family.ready [Finite G] (d : Family D) (m : ∀ g, (D g).Marks (F g)) (p : Feasible X)
    (fair : Partners (fun i ↦ (D i).allow) X (contours (value (grades D F)) X)) (a g : I) :
    Ready (grades D F) X Prod.fst (fun i ↦ (D i).M) {(D a).z} g := by
  classical
  let Y i := X (g,i)
  have y : Feasible Y := fun _ _ _ h t ↦ congrArg Prod.snd (p h t)
  have low (i) : ¬ (D g).T (!i) ⊆ Y i := by
    apply (D g).exclude (F g) i (d.safe g) _ (fair g i)
    exact disjoint_left.mpr fun _ u v ↦ (Bool.not_eq_self i).mp (y v u)
  obtain ⟨⟨L,l,b⟩,⟨R,r,c⟩⟩ := Pair.local_plan (d.safe g) (m g) y low
  constructor
  · refine ⟨row g L,row_feasible g l,?_⟩
    rintro ⟨j,i⟩ (e : j = g)
    subst j
    simpa [row,grades,Y] using b i
  refine ⟨row g R,row_feasible g r,?_⟩
  rintro ⟨j,i⟩ (e : j = g)
  subst j
  simpa [row,grades,Y,union_singleton,d.common a g] using c i

theorem Family.contradiction [Finite G] [Finite I] [Nonempty I] (d : Family D)
    {v : I × Bool → Set G → ℕ} (mono : ∀ i, Monotone (v i))
    (p : Partitioned X) (po : Efficient (value v) X)
    (plans : ∀ a g, Ready v X Prod.fst (fun i ↦ (D i).M) {(D a).z} g) : False := by
  let := Fintype.ofFinite I
  obtain ⟨a⟩ := ‹Nonempty I›
  have sep (g) : Disjoint (D g).M {(D a).z} := by
    rw [disjoint_singleton_right,d.common a g]
    exact (D g).outside
  have t := bound (g := Prod.fst) mono
    (M := fun g ↦ (D g).M) d.apart sep p po (plans a)
    (fun i ↦ ⟨(i,true),rfl⟩)
  let M i := (D i).M
  have size (g) : ((D g).M ∪ {(D a).z}).ncard = (M g).ncard + 1 := by
    rw [ncard_union_eq (sep g),ncard_singleton]
  simp_rw [size] at t
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at t
  have priv : Feasible M := fun i j _ h u ↦
    by_contra fun e ↦ disjoint_left.mp (d.apart e) h u
  rw [priv.sum_sizes] at t
  have lt := ncard_lt_ncard (show (⋃ i, M i) ⊂ univ from
    ⟨subset_univ _,fun h ↦ by
      obtain ⟨i,w⟩ := mem_iUnion.mp (h (mem_univ (D a).z))
      exact disjoint_left.mp (sep i) w rfl⟩)
  rw [ncard_univ] at lt
  omega

theorem Family.reserve_fails [Finite G] [Finite I] [Nonempty I] (d : Family D)
    (m : ∀ g, (D g).Marks (F g)) (p : Partitioned X)
    (po : Efficient (value (grades D F)) X)
    (fair : Partners (fun i ↦ (D i).allow) X (contours (value (grades D F)) X)) : False := by
  exact d.contradiction (fun i ↦ (D i.1).grade_mono (F i.1) i.2) p po (d.ready m p.1 fair)

end FairMany.Reserve
