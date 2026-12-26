module

public import LeanSmallProblems.FairTariffPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Convert the common power scores to a single price per coordinate.
The error is uniform in the tested allocation. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

noncomputable def rates (u : I → Set G → R) (F : I → Set G) (L : ℝ) (w : I → ℝ) (i : I) :=
  w i * power u L i (F i)

variable [Fintype I]

theorem UnitCost.cap (c : UnitCost u P F V L w) (i : I) :
    rates u F L w i ∈ Icc 0 1 := by
  have a (i) (A : Set G) : 0 ≤ w i * power u L i A :=
    (mul_pos (c.positive i) (power_pos c.scale i A)).le
  obtain ⟨j,h⟩ := c.family.hit i
  refine ⟨a _ _,?_⟩
  have t := Finset.single_le_sum (f := fun i ↦ w i * power u L i (V j i))
    (fun i _ ↦ a _ _) (Finset.mem_univ i)
  have y := t.trans (c.tight j).le
  unfold rates power Plateau.rank
  simpa only [power,Plateau.rank,h] using y

lemma UnitCost.paid (c : UnitCost u P F V L w) (i : I) (A : Set G) :
    charge u F (rates u F L w) i A ≤ w i * power u L i A := by
  by_cases d : u i A = u i (F i)
  · rw [charge_eq d]
    simp only [rates,power,Plateau.rank,d,le_refl]
  simp only [charge,ite_eq_right d]
  exact (mul_pos (c.positive i) (power_pos c.scale _ _)).le

variable [Finite G]

lemma UnitCost.error (c : UnitCost u P F V L w) (h : u i (F i) ≤ u i A) :
    w i * power u L i A ≤ charge u F (rates u F L w) i A + 1 / L := by
  have g := one_pos.trans c.scale
  rcases h.eq_or_lt with d|d
  · rw [charge_eq d.symm]
    simp only [rates,power,Plateau.rank,d]
    exact le_add_of_nonneg_right (by positivity)
  rw [charge_high d,zero_add,le_div_iff₀ g,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (power_step c.scale d) (c.positive i).le).trans
    (c.cap i).2

theorem UnitCost.rate (c : UnitCost u P F V L w)
    (h : (Fintype.card I : ℝ) ≤ e * L) : rates u F L w ∈ Rate u F V e := by
  refine ⟨c.cap,fun i ↦ ?_,?_⟩
  · exact (Finset.sum_le_sum fun j _ ↦ c.paid j (V i j)).trans (c.tight _).le
  intro Y y b
  have o := c.lower Y y (fun i ↦ (c.family.live i).trans_le (b i))
  have r := o.trans (Finset.sum_le_sum fun j _ ↦ c.error (b j))
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_div_assoc,mul_one] at r
  exact r.trans (add_le_add le_rfl ((div_le_iff₀ (one_pos.trans c.scale)).mpr h))

theorem approximate [Nonempty I] (hu : ∀ j, StrictMono (u j))
    (n : Nat.card I ≤ Nat.card G) (a : Policy u P) (t : 0 < e) :
    ∃ F V, Pattern u P F V ∧ (Rate u F V e).Nonempty := by
  obtain ⟨L,l⟩ := exists_gt (max 1 ((Fintype.card I : ℝ) / e))
  obtain ⟨h,r⟩ := max_lt_iff.mp l
  obtain ⟨F,V,w,c⟩ := normalized h hu n a
  have b := (div_lt_iff₀ t).mp r
  exact ⟨F,V,c.family,_,c.rate (by rw [mul_comm]; exact b.le)⟩

end FairMany.Tariff
