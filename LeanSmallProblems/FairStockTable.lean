module

public import LeanSmallProblems.FairStockLine
import Mathlib.Tactic.Linarith

/-! One weighted family on the complete frontier, with a common
choice of scores at every reserve level. These same full rows also
support the limiting charge inequalities. -/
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

structure Spine (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (F : I → Set G) (V : I → I → Set G) (v : I → ℝ)
    (p : I → Set G → ℝ) (L : ℝ) : Prop where
  table : Table u P F V v
  gauge : Gauge u p L
  bottom : ∀ i, Level u p 0 (V i)

variable [Finite G]

theorem UnitCost.gauge (c : UnitCost u P F V L w)
    (h : (Fintype.card I : ℝ) * Fintype.card I + 1 < L) :
    Gauge u (fun i A ↦ w i * power u L i A) L := by
  refine ⟨fun i _ ↦ mul_pos (c.positive i) (power_pos c.scale i _),
    fun {i _ _} t ↦ mul_le_mul_of_nonneg_left ((power_down u c.scale).weak _ _ _ t)
      (c.positive i).le,?_,h⟩
  intro i A B b
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_step c.scale b) (c.positive i).le

omit [Finite G] in
theorem UnitCost.low (c : UnitCost u P F V L w) (i : I) :
    Level u (fun j A ↦ w j * power u L j A) 0 (V i) :=
  ⟨(c.family.rows i).1.1,(c.family.rows i).2.2.1,Nat.zero_le _,
    fun Y y g _ ↦ (c.tight i).le.trans (c.lower Y y g)⟩

variable [Nonempty I]

theorem spine (hu : ∀ j, StrictMono (u j))
    (n : Nat.card I ≤ Nat.card G) (a : Policy u P) :
    ∃ F V v p L, Spine u P F V v p L := by
  let b : ℝ := (Fintype.card I : ℝ) * Fintype.card I + 1
  let Q (x : (I → Set G) × (I → I → Set G)) (e : ℝ) :=
    (∃ L w, UnitCost u P x.1 x.2 L w ∧ b < L) ∧ (Rate u x.1 x.2 e).Nonempty
  have m (x) (e f : ℝ) (h : e ≤ f) (z : Q x e) : Q x f :=
    ⟨z.1,z.2.mono (rate_mono _ _ _ h)⟩
  have y (e) (d : 0 < e) : ∃ x, Q x e := by
    obtain ⟨L,l⟩ := exists_gt (max b ((Fintype.card I : ℝ) / e))
    obtain ⟨g,r⟩ := max_lt_iff.mp l
    have t : 1 < L := by unfold b at g; linarith [mul_self_nonneg (Fintype.card I : ℝ)]
    obtain ⟨F,V,w,h⟩ := normalized t hu n a
    exact ⟨(F,V),⟨L,w,h,g⟩,_,h.rate (by rw [mul_comm]; exact ((div_lt_iff₀ d).mp r).le)⟩
  obtain ⟨⟨F,V⟩,g⟩ := finite_choice Q m y
  obtain ⟨L,w,h,t⟩ := (g 1 one_pos).1
  obtain ⟨v,e⟩ := Table.of_limit h.family (fun e d ↦ (g e d).2)
  exact ⟨F,V,v,_,L,e,h.gauge t,h.low⟩

theorem stock_all (hu : ∀ j, StrictMono (u j)) (n : Nat.card I ≤ Nat.card G)
    (k : ∀ i, 0 < K i)
    (m : ¬ ∃ X, Partitioned X ∧ Efficient u X ∧ BudgetEF K u X) :
    ∃ F V v p L, Spine u (Bad u K) F V v p L ∧
      (∀ r, ∃ H, Shelf u p r H) ∧
      ∀ r, Nat.card I + r ≤ Nat.card G → ∃ W, Level u p r W ∧ Stage u r W := by
  obtain ⟨F,V,v,p,L,c⟩ := spine hu n (bad_policy hu k m)
  refine ⟨F,V,v,p,L,c,shelf hu p n,fun r h ↦ ?_⟩
  obtain ⟨W,o⟩ := level hu p h
  exact ⟨W,o,o.stage hu c.gauge⟩

end FairMany.Tariff
