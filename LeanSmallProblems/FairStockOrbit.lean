module

public import LeanSmallProblems.FairStockGate
import Mathlib.Tactic.Linarith

/-! Freeze the entire collection of optimal partial assignments before
letting the cost gap tend to infinity. The index set is finite even
though the precision is arbitrary. -/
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

def Selected (u : I → Set G → R) (p : I → Set G → ℝ) :=
  {X | Level u p (Free X).ncard X}

def Coherent (u : I → Set G → R) (p : I → Set G → ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ q L, Gauge u q L ∧ 1 ≤ e * L ∧
    ∀ t X, Level u p t X → Level u q t X

variable [Nonempty I] [Finite G]

lemma selected_le (hu : ∀ j, StrictMono (u j)) (g : Gauge u p L)
    {q : I → Set G → ℝ} (b : Selected u p ⊆ Selected u q) (x : Level u p t X) :
    Level u q t X := by
  have s := (x.stage hu g).left
  rw [← s]
  exact b (show Level u p (Free X).ncard X by rwa [s])

theorem coherent_spine (hu : ∀ j, StrictMono (u j))
    (n : Nat.card I ≤ Nat.card G) (a : Policy u P) :
    ∃ F V v p L, Spine u P F V v p L ∧ Coherent u p := by
  let b : ℝ := (Fintype.card I : ℝ) * Fintype.card I + 1
  let Q (x : (I → Set G) × (I → I → Set G) × Set (I → Set G)) (e : ℝ) :=
    (∃ L w, UnitCost u P x.1 x.2.1 L w ∧ b < L ∧
      Selected u (fun i A ↦ w i * power u L i A) = x.2.2 ∧ 1 ≤ e * L) ∧
        (Rate u x.1 x.2.1 e).Nonempty
  have m (x) (e f : ℝ) (h : e ≤ f) (z : Q x e) : Q x f := by
    obtain ⟨⟨L,w,c,t,f',d⟩,y⟩ := z
    exact ⟨⟨L,w,c,t,f',d.trans (mul_le_mul_of_nonneg_right h
      (one_pos.trans c.scale).le)⟩,y.mono (rate_mono _ _ _ h)⟩
  have y (e) (d : 0 < e) : ∃ x, Q x e := by
    obtain ⟨L,l⟩ := exists_gt (max b (((Fintype.card I : ℝ) + 1) / e))
    obtain ⟨g,r⟩ := max_lt_iff.mp l
    have t : 1 < L := by unfold b at g; linarith [mul_self_nonneg (Fintype.card I : ℝ)]
    obtain ⟨F,V,w,h⟩ := normalized t hu n a
    have z : (Fintype.card I : ℝ) + 1 < e * L := by
      rw [mul_comm]; exact (div_lt_iff₀ d).mp r
    have o : 0 ≤ (Fintype.card I : ℝ) := Nat.cast_nonneg _
    exact ⟨(F,V,_),⟨L,w,h,g,rfl,by linarith⟩,_,h.rate (by linarith)⟩
  obtain ⟨⟨F,V,M⟩,g⟩ := finite_choice Q m y
  obtain ⟨L,w,h,t,f,_⟩ := (g 1 one_pos).1
  obtain ⟨v,e⟩ := Table.of_limit h.family (fun e d ↦ (g e d).2)
  refine ⟨F,V,v,_,L,⟨e,h.gauge t,h.low⟩,fun ε d ↦ ?_⟩
  obtain ⟨J,z,q,l,r,o⟩ := (g ε d).1
  refine ⟨_,J,q.gauge l,o,fun _ _ ↦ selected_le hu (h.gauge t) ?_⟩
  exact (f.trans r.symm).subset

end FairMany.Tariff
