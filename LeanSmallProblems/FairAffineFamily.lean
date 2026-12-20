module

public import LeanSmallProblems.FairShieldPhase
public import LeanSmallProblems.FairCloneDensity

/-! An arbitrary index type. Repetitions are harmless. For an infinite
family one may test a single finite list indexed by candidate outcomes. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion Function
variable {I G T S : Type*} {k q : ℕ}

theorem pull [Nonempty S] (e : S ↪ T) (g : guarantee I G T k) : guarantee I G S k := by
  classical
  intro u m X x l j O bad
  let a := invFun e
  obtain ⟨Y,y,p,v,z⟩ := g u m (X ∘ a) (fun t ↦ x (a t)) (fun t ↦ l (a t))
    (j ∘ a) (O ∘ a) (fun t ↦ bad (a t))
  refine ⟨Y,y,p,v,fun i ↦ ?_⟩
  simpa only [comp_apply,a,leftInverse_invFun e.injective i] using z (e i)

theorem finite_pull [Finite S] [Nonempty S] [Infinite T] (g : guarantee I G T k) :
    guarantee I G S k := by
  let := Fintype.ofFinite S
  exact pull ((Fintype.equivFin S).toEmbedding.trans
    (⟨fun i ↦ Infinite.natEmbedding T i.val,
      fun _ _ e ↦ Fin.ext ((Infinite.natEmbedding T).injective e)⟩)) g

lemma attainable.gives (h : attainable I G k) : guarantee I G T k := by
  intro u m X x l j O bad
  obtain ⟨Y,y,p,v,_,z⟩ := h u m
  exact ⟨Y,y,p,v,fun t ↦ z _ (x t) (l t) _ _ (bad t)⟩

variable [Finite I] [Finite G]

theorem candidates [Nonempty I] (size : Nat.card I ≤ Nat.card G)
    (g : guarantee I G (I → Set G) k) : attainable I G k := by
  classical
  intro u m
  have ex : ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨Y,y,e,l,_⟩ := peak m (mem_univ i) (by rwa [ncard_univ])
    exact ⟨Y,y,e,l⟩
  by_contra no
  have miss (Y) (y : Partitioned Y ∧ Efficient u Y ∧ live Y = univ) :
      ∃ X, Feasible X ∧ live X = univ ∧ ∃ j O, ¬ Pass u X j O k ∧
        ∀ i ∈ O, u i (Y i) ≤ u i (X i) := by
    by_contra! h
    have z : universal k u Y := fun X x l j O b ↦ h X x l j O b
    exact no ⟨Y,y.1,y.2.1,y.2.2,z.fair y.1.1 y.2.2,z⟩
  obtain ⟨Y₀,y₀⟩ := ex
  let W (Y : I → Set G) :=
    if Partitioned Y ∧ Efficient u Y ∧ live Y = univ then Y else Y₀
  have ok (Y) : Partitioned (W Y) ∧ Efficient u (W Y) ∧ live (W Y) = univ := by
    unfold W; split <;> assumption
  choose X x l j O bad h using fun Y ↦ miss (W Y) (ok Y)
  obtain ⟨Y,y,e,v,z⟩ := g u m X x l j O bad
  obtain ⟨i,p,f⟩ := z Y
  have eq : W Y = Y := ite_eq_left ⟨y,e,v⟩
  exact f.not_ge (by simpa only [eq] using h Y i p)

theorem infinite_iff [Nonempty I] [Infinite T] (size : Nat.card I ≤ Nat.card G) :
    guarantee I G T k ↔ attainable I G k :=
  ⟨fun h ↦ candidates size (finite_pull h),fun h ↦ h.gives⟩

theorem pair_population [Infinite T] (n : Nat.card I = 2)
    (size : Nat.card G = Nat.card I + q) (hk : 0 < k) :
    guarantee I G T k ↔ q ≤ 4 * k + 1 := by
  have : Nonempty I := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card I)).1
  refine ⟨fun h ↦ (two_iff n.ge size hk).mp (finite_pull h),fun b ↦ ?_⟩
  apply (candidates (k := k) (by omega : Nat.card I ≤ Nat.card G) ?_).gives
  intro u m X x l j O f
  exact small_population m n.le size hk b x l f

end FairMany.Atlas.Joint
