module

public import LeanSmallProblems.FairStockRatio

/-! A single distribution for a given trial allocation works against
all supported optima at every earlier level. It is chosen before any
tests, mixtures, or repetitions of those optima. -/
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


def Witnesses (u : I → Set G → R) (p : I → Set G → ℝ) (Y : I → Set G) (e : ℝ) :=
  {v : I → ℝ | (∀ i, v i ∈ Icc 0 1) ∧ ∑ i, v i = 1 ∧
    (∀ t X, Level u p t X → t ≤ (Free Y).ncard →
        ∀ i, u i (X i) < u i (Y i) → v i ≤ e) ∧
    (∀ t X, Level u p t X → ∀ S : Set I, S.ncard + t ≤ (Free Y).ncard →
        weight v S ≤ weight v (Fell u X Y) + e)}

lemma witnesses_mono (u : I → Set G → R) (p : I → Set G → ℝ) (Y : I → Set G) :
    Monotone (Witnesses u p Y) :=
  fun _ _ d _ h ↦ ⟨h.1,h.2.1,fun t X x f i a ↦ (h.2.2.1 t X x f i a).trans d,
    fun t X x S f ↦ (h.2.2.2 t X x S f).trans (add_le_add le_rfl d)⟩

lemma witnesses_compact (u : I → Set G → R) (p : I → Set G → ℝ)
    (Y : I → Set G) (e : ℝ) : IsCompact (Witnesses u p Y e) := by
  have c : IsCompact (univ.pi fun _ : I ↦ Icc (0:ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine c.of_isClosed_subset ?_ (fun _ h i _ ↦ h.1 i)
  unfold Witnesses
  simp only [ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact every_closed fun i ↦ isClosed_Icc.preimage (continuous_apply i)
  · exact isClosed_eq (continuous_finsetSum _ (fun i _ ↦ continuous_apply i)) continuous_const
  · refine every_closed fun _ ↦ every_closed fun _ ↦ ?_
    apply when_closed
    apply when_closed
    refine every_closed fun i ↦ ?_
    apply when_closed
    exact isClosed_le (continuous_apply i) continuous_const
  refine every_closed fun _ ↦ every_closed fun _ ↦ ?_
  apply when_closed
  refine every_closed fun _ ↦ ?_
  apply when_closed
  exact isClosed_le (continuous_weight _) ((continuous_weight _).add_const _)

structure Law (u : I → Set G → R) (p : I → Set G → ℝ) (Y : I → Set G) (v : I → ℝ) :
    Prop where
  nonneg : ∀ i, 0 ≤ v i
  one : ∑ i, v i = 1
  zero : ∀ ⦃t X⦄, Level u p t X → t ≤ (Free Y).ncard →
    ∀ ⦃i⦄, u i (X i) < u i (Y i) → v i = 0
  bound : ∀ ⦃t X⦄, Level u p t X → ∀ S : Set I, S.ncard + t ≤ (Free Y).ncard →
    weight v S ≤ weight v (Fell u X Y)

variable [Finite G] [Nonempty I]

theorem Coherent.law (c : Coherent u p) (hu : ∀ j, StrictMono (u j))
    (y : Feasible Y) (l : Live u Y) : ∃ v, Law u p Y v := by
  have h (e : ℝ) (d : 0 < e) : (Witnesses u p Y e).Nonempty := by
    obtain ⟨q,L,g,b,k⟩ := c e d
    exact ⟨ratio q Y,g.ratio_range Y,g.ratio_one Y,
      fun t X x f _ a ↦ (k t X x).cheap g b y l f a,
      fun t X x _ f ↦ (k t X x).outweigh hu g b y l f⟩
  obtain ⟨v,r⟩ := zero_limit _ (witnesses_mono _ _ _) (fun e _ ↦ witnesses_compact _ _ _ e) h
  have o (i) := ((r 1 one_pos).1 i).1
  refine ⟨v,o,(r 1 one_pos).2.1,fun {t X} x f {i} a ↦ ?_,
    fun {t X} x S f ↦ eps fun e d ↦ (r e d).2.2.2 t X x S f⟩
  exact le_antisymm (eps fun e d ↦ by rw [zero_add]; exact (r e d).2.2.1 t X x f i a) (o i)

end FairMany.Tariff
