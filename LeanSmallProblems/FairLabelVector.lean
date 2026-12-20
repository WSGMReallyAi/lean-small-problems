module

public import LeanSmallProblems.FairAccessRange

/-! The joint image of the label counts, including unused goods. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k l b : ℕ} {D : I → PairBlock G k} {C : Set G}

def sameList (f : I → G) (i : I × Bool) := ({f i.1} : Set G)

noncomputable def counts (f : I → G) (x : G) := {i | f i = x}.ncard

variable [Fintype G] [Finite I]

def Possible (C : Set G) (g : ℕ) (c : G → ℕ) :=
  (∀ x, x ∉ C → c x = 0) ∧ ∑ x, c x = g

theorem counts_iff {c : G → ℕ} :
    (∃ f : I → G, (∀ i, f i ∈ C) ∧ counts f = c) ↔ Possible C (Nat.card I) c := by
  classical
  constructor
  · rintro ⟨f,h,rfl⟩
    constructor
    · intro x n
      have e : {i | f i = x} = ∅ := eq_empty_of_forall_notMem fun i a ↦ n (a ▸ h i)
      simp [counts,e]
    have t := Nat.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Nat.card_sigma] at t
    exact t
  intro p
  let := Fintype.ofFinite I
  let e : (Σ x, Fin (c x)) ≃ I := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_sigma]
    simpa using p.2)
  let f (i : I) := (e.symm i).1
  refine ⟨f,fun i ↦ ?_,?_⟩
  · by_contra n
    have z : 0 < c (f i) := Nat.zero_lt_of_lt (e.symm i).2.isLt
    rw [p.1 _ n] at z
    omega
  funext x
  let u (j : Fin (c x)) : {i // f i = x} := ⟨e ⟨x,j⟩,by simp [f]⟩
  have bij : Bijective u := by
    constructor
    · intro a b h
      have t : e ⟨x,a⟩ = e ⟨x,b⟩ := congrArg Subtype.val h
      simpa using e.injective t
    rintro ⟨i,h⟩
    obtain ⟨⟨y,j⟩,rfl⟩ := e.surjective i
    simp [f] at h
    subst y
    exact ⟨j,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective u bij)).symm.trans (Nat.card_fin _)

variable [Nonempty I]

theorem Supply.same_iff (s : Supply D C) (hk : 0 < k) (hb : 0 < b)
    (pos : 0 < l) {f : I → G} (m : ∀ i, f i ∈ C) :
    Solves D (sameList f) b l ↔ k < l ∨ C.ncard ≤ 2 * k * ∑ x, (counts f x - 2) := by
  rw [s.personal_iff (E := sameList f) hk (fun i ↦ singleton_subset_iff.mpr (m i.1)) hb pos]
  simp [personalSurplus,finsum_eq_sum_of_fintype,sameList,counts,CanPair]

theorem Supply.vector_iff (s : Supply D C) (hk : 0 < k) (hb : 0 < b)
    (pos : 0 < l) {c : G → ℕ} :
    (∃ f : I → G, (∀ i, f i ∈ C) ∧ counts f = c ∧ Solves D (sameList f) b l) ↔
      Possible C (Nat.card I) c ∧ (k < l ∨ C.ncard ≤ 2 * k * ∑ x, (c x - 2)) := by
  constructor
  · rintro ⟨f,h,rfl,t⟩
    exact ⟨counts_iff.mp ⟨f,h,rfl⟩,(s.same_iff hk hb pos h).mp t⟩
  rintro ⟨p,t⟩
  obtain ⟨f,h,rfl⟩ := (counts_iff (I := I)).mpr p
  exact ⟨f,h,rfl,(s.same_iff hk hb pos h).mpr t⟩

end FairMany.PairBlock
