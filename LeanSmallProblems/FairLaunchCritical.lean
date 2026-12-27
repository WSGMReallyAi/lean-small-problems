module

public import LeanSmallProblems.FairLaunchPivot

/-! Each inclusion-minimal set of strict requests that costs the
last unit of reserve has a full family of one-person relaxations.
No submodularity hypothesis is used. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

variable {D E : Set I} {Q U : I → Set G}
open Retain
open Swap
variable {f : I → I} {s : ℕ}

variable {M J : Set I} {r₀ : I → ℕ}

variable {U₀ U₁ : ℕ → I → Set G} {c : ℕ → ℝ} {a₀ b₀ : ℝ}
variable [Fintype I]

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

structure Critical (u : I → Set G → R) (F : I → Set G) (T : Set I) (r : ℕ) :
    Prop where
  nonempty : T.Nonempty
  full : Domain.L u F univ T ∅ r
  deletion : ∀ j ∈ T, Domain.L u F univ (T \ {j}) ∅ (r + 1)

omit [Fintype I] in
theorem critical_list [Finite I] [Finite G] (hu : ∀ i, StrictMono (u i))
    (a : Domain.Can u F univ ∅ ∅ (r + 1))
    (b : ¬ Domain.Can u F univ S ∅ (r + 1)) :
    ∃ T ⊆ S, Critical u F T r := by
  let C := {T : Set I | T ⊆ S ∧ ¬ Domain.Can u F univ T ∅ (r + 1)}
  obtain ⟨T,⟨s,d⟩,q⟩ := Set.Finite.exists_minimalFor id C (toFinite _)
    ⟨S,Subset.rfl,b⟩
  have e : T.Nonempty := Set.ne_empty_iff_nonempty.mp fun z ↦ d (z.symm ▸ a)
  have l (j) (h : j ∈ T) : Domain.L u F univ (T \ {j}) ∅ (r + 1) := by
    have k : insert j (T \ {j}) = T := by ext; simp; grind
    constructor
    · by_contra v
      have t : T ⊆ T \ {j} := q (j := T \ {j}) ⟨sdiff_subset.trans s,v⟩ sdiff_subset
      exact (t h).2 rfl
    intro t w
    by_contra! f
    apply d
    have z := (w.mono Subset.rfl Subset.rfl (by omega : r + 1 + 1 ≤ t)).add hu
      (mem_univ j) (by simp)
    rwa [k] at z
  refine ⟨T,s,e,⟨?_,fun t w ↦ ?_⟩,l⟩
  · obtain ⟨j,h⟩ := e
    have k : insert j (T \ {j}) = T := by ext; simp; grind
    have v := (l _ h).att.add hu (mem_univ j) (by simp)
    rwa [k] at v
  by_contra! v
  exact d (w.mono Subset.rfl Subset.rfl v)

theorem Launch.critical [Finite G] (l : Launch u p K P₀ (r + 1) W X j i)
    (g : Gauge u p L) (hu : ∀ i, StrictMono (u i)) (e : Shelf u p (r + 1) F) :
    ∃ T, Critical u F T r ∧ j ∈ T ∧ T ⊆ insert j (Strong u F W) ∧ T ⊆ Strong u F X := by
  obtain ⟨x,b⟩ := l.lead.values g hu l.before e
  obtain ⟨T,s,t⟩ := critical_list hu
    (x.att.mono (empty_subset _) Subset.rfl le_rfl)
    (show ¬ Domain.Can u F univ (insert j (Strong u F W)) ∅ (r + 1)
      from fun z ↦ (Nat.not_succ_le_self _) (b.top _ z))
  refine ⟨T,t,?_,s,s.trans (l.arms e)⟩
  by_contra d
  have h : T ⊆ Strong u F W :=
    fun i a ↦ (s a).elim (fun e ↦ False.elim (d (e ▸ a))) id
  exact (Nat.not_succ_le_self _) (t.full.top _ (x.att.mono h Subset.rfl le_rfl))

end FairMany.Tariff
