module

public import LeanSmallProblems.FairWitnessPair
public import LeanSmallProblems.FairFrontierPanel

/-! Support on a prescribed set of people, with arbitrary utility
requirements on the others. The face condition refers to original PO
allocations and can be supplied by a one-good reallocation. -/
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

def Labels (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (H : I → Set G) (S : Set I) :=
  ∀ T ⊆ S, T.Nonempty → ∀ X, Panel u H T X → ∃ i ∈ T, P X i

def Active (w : I → ℝ) := {i | 0 < w i}

variable [Fintype I]

def Opt (u : I → Set G → R) (p : I → Set G → ℝ) (H : I → Set G)
    (w : I → ℝ) (X : I → Set G) :=
  ∀ Y, Feasible Y → Meets u H Y → score p w X ≤ score p w Y

lemma Opt.closed (u : I → Set G → R) (p : I → Set G → ℝ) (H X : I → Set G) :
    IsClosed {w | Opt u p H w X} := by
  unfold Opt
  refine every_closed fun Y ↦ ?_
  apply when_closed
  apply when_closed
  exact isClosed_le (continuous_score p X) (continuous_score p Y)

lemma Opt.panel (s : ScaleDown u p) (z : ∀ i, 0 ≤ w i) (o : Opt u p H w X)
    (x : Partitioned X) (g : Efficient u X) (m : Meets u H X) :
    Panel u H (Active w) X := by
  refine ⟨x,g,m,?_⟩
  intro Y y a u' i r
  by_contra! q
  apply (o Y y a).not_gt
  refine Finset.sum_lt_sum ?_ ⟨i,Finset.mem_univ _,
    mul_lt_mul_of_pos_left (s.step _ _ _ q) (show 0 < w i from r)⟩
  intro j _
  rcases (z j).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_left (s.weak _ _ _ (u' j e)) e.le

variable [Finite G]

theorem chosen [Nonempty I] (s : ScaleDown u p) (z : ∀ i, 0 ≤ w i)
    (hu : ∀ j, StrictMono (u j)) (a : attainable u H) :
    ∃ X, Panel u H (Active w) X ∧ Opt u p H w X := by
  obtain ⟨Y,⟨y,v⟩,r⟩ := Set.Finite.exists_minimalFor (score p w)
    {Y | Feasible Y ∧ Meets u H Y} (by toFinite_tac) a
  obtain ⟨X,x,h,g,f⟩ := extend hu y
  have o : Opt u p H w X := by
    intro Z l b
    have t : score p w X ≤ score p w Y :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (s.weak _ _ _ (f i)) (z i)
    exact t.trans (le_of_not_gt fun g ↦ g.not_ge (r ⟨l,b⟩ g.le))
  exact ⟨X,o.panel s z ⟨x,h⟩ g (fun i ↦ (v i).trans (f i)),o⟩

omit [Fintype I] in
theorem labels [Finite I] (hu : ∀ i, StrictMono (u i)) (h : RecoverAt u K r₀ H)
    (pos : ∀ i, 0 < r₀ i)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) (S : Set I) :
    Labels u (Bad u K) H S := by
  intro T _ a Y y
  obtain ⟨i,b⟩ := not_forall.mp (show ¬ BudgetEF K u Y from
    fun e ↦ no ⟨Y,y.part,y.po,e⟩)
  exact ⟨i,y.individual hu a h pos b,b⟩

end FairMany.Tariff
