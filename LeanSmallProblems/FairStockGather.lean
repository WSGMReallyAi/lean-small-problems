module

public import LeanSmallProblems.FairStockIncidence

/-! Every finite list of failures, with arbitrary repetitions, has
to pay its total lower bound out of the same stock. This holds for
all supported reference rows. -/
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


noncomputable def share (u : I → Set G → R) (F W X : I → Set G)
    (r k : ℕ) (i : I) : ℕ :=
  k - min (max r (Lost u F X W (Path W X i ∅)).ncard)
    ((r + max r (min (Nat.card I - 1) (Changes u F X W).ncard)) / 2)

noncomputable def due (I : Type*) (r k : ℕ) :=
  k - (r + max r (Nat.card I - 1)) / 2

omit [Fintype I] in
theorem due_le (u : I → Set G → R) (F W X : I → Set G) (r k : ℕ) (i : I) :
    due I r k ≤ share u F W X r k i := by
  unfold due share
  refine Nat.sub_le_sub_left ?_ _
  exact (min_le_right _ _).trans (Nat.div_le_div_right (Nat.add_le_add_left
    (max_le_max le_rfl (min_le_left _ _)) _))

variable [Nonempty I] [Finite G]

theorem Coherent.share_le (c : Coherent u p) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (x : Level u p 0 X) (w : Level u p r W) (e : Shelf u p r F)
    (m : Fails u X k (X i)) :
    share u F W X r k i ≤ Excess W (Path W X i ∅) := by
  obtain ⟨h,b⟩ := c.reach hu g x w e m
  unfold share
  generalize (Lost u F X W (Path W X i ∅)).ncard = t at *
  generalize (Changes u F X W).ncard = s at *
  omega

variable {Z₀ : Type*} [Fintype Z₀]

theorem Spine.gather (a : Spine u (Bad u K) H V v p L) (c : Coherent u p)
    (hu : ∀ j, StrictMono (u j)) (w : Level u p r W) (e : Shelf u p r F)
    (z : Z₀ → I) (b : ∀ j, 1 < (W j).ncard →
      {l | j ∈ Path W (V (z l)) (z l) ∅}.ncard ≤ d) :
    ∑ l, share u F W (V (z l)) r (K (z l)) (z l) ≤
      d * (Nat.card G - Nat.card I - r) := by
  have h := w.stage hu a.gauge
  have q := stock_upper w.feasible h.nonempty (D₀ := fun l ↦ Path W (V (z l)) (z l) ∅) b
  rw [h.left] at q
  refine le_trans (Finset.sum_le_sum fun l _ ↦ ?_) q
  exact c.share_le hu a.gauge (a.bottom (z l)) w e (a.table.family.rows (z l)).2.2.2.1

theorem Spine.overlap (a : Spine u (Bad u (fun _ ↦ k)) H V v p L) (c : Coherent u p)
    (hu : ∀ j, StrictMono (u j)) (w : Level u p r W)
    (b : ∀ j, 1 < (W j).ncard → {i | j ∈ Path W (V i) i ∅}.ncard ≤ d) :
    Nat.card I * due I r k ≤ d * (Nat.card G - Nat.card I - r) := by
  have l := stock_add w.feasible (w.stage hu a.gauge).nonempty ∅
  obtain ⟨F,e⟩ := shelf hu p (by omega) r
  refine le_trans ?_ (a.gather c hu w e id b)
  rw [Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ ↦ due_le u F W (V i) r k i

end FairMany.Tariff
