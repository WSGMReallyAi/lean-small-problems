module

public import LeanSmallProblems.FairStockGather

/-! A common sequence of reserve levels for a putative counterexample.
The numerical obstruction only involves bundles, failures, and
paths in exchange graphs. The sufficient condition uses no prices. -/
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


def Congestion (V : I → I → Set G) (W : I → Set G) (d : ℕ) :=
  ∀ j, 1 < (W j).ncard → {i | j ∈ Path W (V i) i ∅}.ncard ≤ d

variable [Nonempty I] [Finite G]

omit [Fintype I] in
theorem stock_obstruction [Finite I] (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I ≤ Nat.card G) (l : 0 < k) (bad : ¬ Ceiling.Solution u k) :
    ∃ V, (∀ i, Row u (Bad u (fun _ ↦ k)) (V i) i) ∧
    ∀ r, Nat.card I + r ≤ Nat.card G → ∃ W, Stage u r W ∧
      (r < k → Nat.card I + r ≤ 2 * k →
        ∀ i, ∃ j ∈ Path W (V i) i ∅, 1 < (W j).ncard) ∧
      ∀ d, Congestion V W d → Nat.card I * due I r k ≤ d * (Nat.card G - Nat.card I - r) := by
  let := Fintype.ofFinite I
  obtain ⟨F,V,v,p,L,a,c⟩ :=
    coherent_spine hu n (bad_policy (K := fun _ ↦ k) hu (fun _ ↦ l) bad)
  refine ⟨V,a.table.family.rows,fun r s ↦ ?_⟩
  obtain ⟨W,w⟩ := level hu p s
  exact ⟨W,w.stage hu a.gauge,
    fun z b i ↦ c.hold hu a.gauge (a.bottom i) w (a.table.family.rows i).2.2.2.1 z b,
    fun _ h ↦ a.overlap c hu w h⟩

omit [Fintype I] in
theorem stock_threshold [Finite I] (hu : ∀ i, StrictMono (u i))
    (n : Nat.card I ≤ Nat.card G) (l : 0 < k)
    (small : ∀ V, (∀ i, Row u (Bad u (fun _ ↦ k)) (V i) i) →
      ∃ r, Nat.card I + r ≤ Nat.card G ∧ ∀ W, Stage u r W →
        ∃ d, Congestion V W d ∧ d * (Nat.card G - Nat.card I - r) < Nat.card I * due I r k) :
    Ceiling.Solution u k := by
  by_contra bad
  obtain ⟨V,h,f⟩ := stock_obstruction hu n l bad
  obtain ⟨r,t,z⟩ := small V h
  obtain ⟨W,w,_,b⟩ := f r t
  obtain ⟨d,o,q⟩ := z W w
  exact q.not_ge (b d o)

end FairMany.Tariff
