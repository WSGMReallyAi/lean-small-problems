module

public import LeanSmallProblems.FairJointScale

/-! A single test and the two-person reduction of arbitrary families. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R T : Type*} [LinearOrder R] {u : I → Set G → R}
  [Finite I] [Finite G] {k q : ℕ} {X : T → I → Set G} {j : T → I} {O : T → Set I}

omit [Finite I] [Finite G] in
lemma outside {Y : I → Set G} {l : I} {S : Set I}
    (bad : ¬ Pass u Y l S k) : ∃ i ∈ S, i ≠ l ∧ u i (Y i) < u i (Y l) := by
  by_contra! h
  apply bad
  refine ⟨∅,empty_subset _,by simp,fun i a ↦ ?_⟩
  rw [sdiff_empty]
  by_cases b : i = l
  · rw [b]
  exact h i a b

lemma room [Nonempty T] (x : ∀ t, Feasible (X t)) (l : ∀ t, live (X t) = univ) :
    Nat.card I ≤ Nat.card G := by
  obtain ⟨t⟩ := ‹Nonempty T›
  have h := spent (J := ∅) (x t)
  rw [l,sdiff_empty,ncard_univ] at h
  omega

theorem single [Nonempty T] [Subsingleton T] (m : ∀ i, StrictMono (u i))
    (x : ∀ t, Feasible (X t)) (l : ∀ t, live (X t) = univ)
    (fail : ∀ t, ¬ Pass u (X t) (j t) (O t) k) :
    raised univ O u (fun t i ↦ u i (X t i)) := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨i,a,_,b⟩ := outside (fail t)
  obtain ⟨Y,y,e,v,z⟩ := peak m (mem_univ i) (by rw [ncard_univ]; exact room x l)
  have c := capacity (x t) (i := j t) (by rw [l]; trivial)
  rw [l] at c
  refine ⟨Y,y,e,v,fun s ↦ ?_⟩
  rw [Subsingleton.elim s t]
  exact ⟨i,a,b.trans_le (z _ c)⟩

theorem small_population [Nonempty T] [Finite T] (m : ∀ i, StrictMono (u i))
    (n : Nat.card I ≤ 2) (size : Nat.card G = Nat.card I + q) (hk : 0 < k)
    (cap : q ≤ 4 * k + 1)
    (x : ∀ t, Feasible (X t)) (l : ∀ t, live (X t) = univ)
    (fail : ∀ t, ¬ Pass u (X t) (j t) (O t) k) :
    raised univ O u (fun t i ↦ u i (X t i)) := by
  classical
  choose a b ne gain using fun t ↦ outside (fail t)
  let t₀ := Classical.arbitrary T
  have lo := ncard_le_card ({a t₀,j t₀} : Set I)
  rw [ncard_pair (ne t₀)] at lo
  have direct (t) : ¬ Pass u (X t) (j t) {a t} k := by
    rintro ⟨D,d,c,y⟩
    apply fail t
    refine ⟨D,d,c,fun i _ ↦ ?_⟩
    by_cases h : i = j t
    · rw [h]; exact (m _).monotone sdiff_subset
    have eq : i = a t := by
      apply (ncard_le_one_iff_subsingleton (s := (univ : Set I) \ {j t})).mp
      · rw [ncard_sdiff (subset_univ _),ncard_univ,ncard_singleton]; omega
      · exact ⟨trivial,h⟩
      exact ⟨trivial,ne t⟩
    rw [eq]; exact y _ rfl
  have pick (i : I) : ∃ t, ∀ s, a s = i → a t = i ∧ u i (X s i) ≤ u i (X t i) := by
    by_cases z : ∃ t, a t = i
    · obtain ⟨t,h,w⟩ := Set.Finite.exists_maximalFor (fun s ↦ u i (X s i)) {s | a s = i}
        (toFinite _) z
      exact ⟨t,fun s e ↦ ⟨h,le_of_not_gt fun v ↦ v.not_ge (w (j := s) e v.le)⟩⟩
    exact ⟨t₀,fun s e ↦ False.elim (z ⟨s,e⟩)⟩
  choose f g using pick
  let := Fintype.ofFinite I
  let E : Bool ≃ I := Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card (α := I),Fintype.card_bool]; omega)
  obtain ⟨Y,y,e,v,z⟩ := double m lo size (fun _ ↦ k) (fun _ ↦ hk) (by omega)
    (fun t ↦ X (f (E t))) (fun _ ↦ x _) (fun _ ↦ l _) (fun t ↦ j (f (E t)))
    (fun t ↦ {a (f (E t))}) (fun _ ↦ direct _)
  refine ⟨Y,y,e,v,fun t ↦ ⟨a t,b t,?_⟩⟩
  obtain ⟨w,r⟩ := E.surjective (a t)
  have h := g (a t) t rfl
  obtain ⟨i,s,p⟩ := z w
  simp only [mem_singleton_iff,r,h.1] at s
  subst i
  dsimp only at p
  rw [r] at p
  exact h.2.trans_lt p

end FairMany.Atlas.Joint
