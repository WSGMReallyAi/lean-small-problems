module

public import LeanSmallProblems.FairFlowMatrix

/-! Realization of all entries of the transfer matrix in a single allocation. -/
@[expose] public section
namespace FairMany.PairBlock
open Set Function

variable {G I : Type*} {k : ℕ} {D : I → PairBlock G k} {X : I × Bool → Set G}
  {a b : I} {U : I → Set G}

variable [Fintype I] [Finite G] {q : I → I → ℕ}

/-- Every row is a labelling of the corresponding central stock.
There is no compatibility constraint on these labellings. -/
theorem Family.pools (d : Family D) (a : I) (rows : ∀ i, ∑ j, q i j = 2 * k + 1) :
    ∃ U, Network D a U ∧ Counts D U q := by
  classical
  have slots (i : I) : ∃ f : (D i).center → I,
      ∀ j, Nat.card {x // f x = j} = q i j := by
    let := Fintype.ofFinite (D i).center
    let e : (Σ j, Fin (q i j)) ≃ (D i).center := Fintype.equivOfCardEq (by
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_sigma,
        Nat.card_coe_set_eq,center_size]
      simpa using rows i)
    exact ⟨fun x ↦ (e.symm x).1,slot_counts e⟩
  choose f num using slots
  let send (i : I) (x : G) := if h : x ∈ (D i).center then f i ⟨x,h⟩ else i
  let U (j : I) : Set G := {x | (x = (D a).z ∧ j = a) ∨
    ∃ i, x ∈ (D i).M ∧ send i x = j}
  have no (i : I) : (D a).z ∉ (D i).M := by rw [d.common a i]; exact (D i).outside
  have member {i j : I} {x : G} (m : x ∈ (D i).M) : x ∈ U j ↔ send i x = j := by
    refine ⟨fun t ↦ ?_,fun t ↦ .inr ⟨i,m,t⟩⟩
    rcases t with ⟨rfl,_⟩|⟨l,b,e⟩
    · exact False.elim (no i m)
    have h : i = l := by
      by_contra n
      exact disjoint_left.mp (d.apart n) m b
    rwa [h]
  have tok : (D a).z ∈ U a := .inl ⟨rfl,rfl⟩
  have full : Partitioned U := by
    constructor
    · intro i j x t v
      rcases d.cover a x with rfl|⟨l,m⟩
      · have unique {s} (p : (D a).z ∈ U s) : s = a :=
          (p.resolve_right (by rintro ⟨b,h,_⟩; exact no b h)).2
        exact (unique t).trans (unique v).symm
      exact ((member m).mp t).symm.trans ((member m).mp v)
    intro x
    rcases d.cover a x with rfl|⟨l,m⟩
    · exact ⟨a,tok⟩
    exact ⟨send l x,(member m).mpr rfl⟩
  refine ⟨U,⟨full,tok,?_⟩,?_⟩
  · intro i x h
    by_contra n
    exact h.2 ((member h.1).mpr (by simp [send,n]))
  intro i j
  let v : {x // f i x = j} → G := fun t ↦ t.val.val
  have inj : Injective v :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext h)
  have eq : (D i).center ∩ U j = range v := by
    ext x
    constructor
    · intro h
      have m := (member h.1.1).mp h.2
      refine ⟨⟨⟨x,h.1⟩,?_⟩,rfl⟩
      simpa [send,h.1] using m
    rintro ⟨⟨⟨x,t⟩,e⟩,rfl⟩
    exact ⟨t,(member t.1).mpr (by simpa [v,send,t] using e)⟩
  rw [eq,ncard_range_of_injective inj,num]

theorem Network.counts_iff (u : Network D a U) (d : Family D) (hk : 0 < k)
    (c : Counts D U q) :
    (∃ X, Exact D X ∧ Matches D a U X) ↔ Allowed k a q :=
  (u.exact_iff d hk).trans (u.translate d c hk)

theorem Family.matrix_iff (d : Family D) (hk : 0 < k) :
    (∃ U X, Network D a U ∧ Counts D U q ∧ Matches D a U X ∧ Exact D X) ↔
      Allowed k a q := by
  constructor
  · rintro ⟨U,X,u,c,m,e⟩
    exact (u.counts_iff d hk c).mp ⟨X,e,m⟩
  intro h
  obtain ⟨U,u,c⟩ := d.pools a h.1
  obtain ⟨X,e,m⟩ := (u.counts_iff d hk c).mpr h
  exact ⟨U,X,u,c,m,e⟩

end FairMany.PairBlock
