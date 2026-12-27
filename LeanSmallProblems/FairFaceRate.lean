module

public import LeanSmallProblems.FairFacePower
import Mathlib.Tactic.Positivity

/-! Keep the zeros off the prescribed face when taking limits. -/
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

variable [Fintype I]

def Limited (u : I → Set G → R) (F : I → Set G) (V : I → I → Set G)
    (S : Set I) (e : ℝ) : Set (I → ℝ) :=
  Rate u F V e ∩ {v | ∀ i, i ∉ S → v i = 0}

lemma limited_mono (u : I → Set G → R) (F : I → Set G) (V : I → I → Set G)
    (S : Set I) : Monotone (Limited u F V S) :=
  fun _ _ h ↦ inter_subset_inter (rate_mono u F V h) Subset.rfl

theorem limited_compact (u : I → Set G → R) (F : I → Set G) (V : I → I → Set G)
    (S : Set I) (e : ℝ) : IsCompact (Limited u F V S e) := by
  refine (rate_compact u F V e).inter_right ?_
  refine every_closed fun i ↦ ?_
  apply when_closed
  exact isClosed_eq (continuous_apply _) continuous_const

lemma Normal.cap (c : Normal u P H S F V L w) (i : I) :
    rates u F L w i ∈ Icc 0 1 := by
  have a (j) (A : Set G) : 0 ≤ w j * power u L j A :=
    mul_nonneg (c.nonneg j) (power_pos c.scale j A).le
  refine ⟨a _ _,?_⟩
  by_cases h : i ∈ S
  · obtain ⟨j,t⟩ := c.rows.hit i h
    have k := Finset.single_le_sum (f := fun i ↦ w i * power u L i (V j i))
      (fun i _ ↦ a _ _) (Finset.mem_univ i)
    simpa only [rates,power,Plateau.rank,t] using k.trans (c.tight j).le
  simp [rates,c.off i h]

theorem Normal.rate [Finite G] (c : Normal u P H S F V L w)
    (h : (Fintype.card I : ℝ) ≤ e * L) : rates u F L w ∈ Limited u F V S e := by
  have a (i) (A : Set G) : 0 ≤ w i * power u L i A :=
    mul_nonneg (c.nonneg i) (power_pos c.scale i A).le
  refine ⟨⟨c.cap,fun i ↦ ?_,fun Y y b ↦ ?_⟩,fun i r ↦ by simp [rates,c.off i r]⟩
  · rw [← c.tight i]
    apply Finset.sum_le_sum
    intro j _
    by_cases g : u j (V i j) = u j (F j)
    · rw [charge_eq g]
      simp only [rates,power,Plateau.rank,g,le_refl]
    rw [charge,ite_eq_right g]
    exact a _ _
  have o := c.lower Y y (fun i ↦ (c.rows.up i).trans (b i))
  have q (j : I) : w j * power u L j (Y j) ≤
      charge u F (rates u F L w) j (Y j) + 1 / L := by
    have g := one_pos.trans c.scale
    rcases (b j).eq_or_lt with d|d
    · rw [charge_eq d.symm]
      simp only [rates,power,Plateau.rank,d]
      exact le_add_of_nonneg_right (by positivity)
    rw [charge_high d,zero_add,le_div_iff₀ g,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (power_step c.scale d) (c.nonneg j)).trans (c.cap j).2
  have r := o.trans (Finset.sum_le_sum fun j _ ↦ q j)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at r
  exact r.trans (add_le_add le_rfl ((div_le_iff₀ (one_pos.trans c.scale)).mpr h))

end FairMany.Tariff
