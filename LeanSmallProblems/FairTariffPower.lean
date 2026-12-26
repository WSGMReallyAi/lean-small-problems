module

public import LeanSmallProblems.FairTariffMass
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A strict preference change shrinks each individual cost by
an arbitrary factor. Normalize the common optimum to one. -/
@[expose] public section
namespace FairMany.Tariff
open Set Growing Front Scarf Plateau
variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F H W X Y Z : I → Set G} {i j l q : I} {S T : Set I} {A B : Set G}
  {p : I → Set G → ℝ} {w v : I → ℝ} {L : ℝ} {P : (I → Set G) → I → Prop}
  {K : I → ℕ} {k b d r t : ℕ}
variable {V : I → I → Set G} {a : I → I} {e : ℝ}

noncomputable def power (u : I → Set G → R) (L : ℝ) (i : I) (A : Set G) :=
  L ^ Plateau.rank u i A

lemma power_pos (h : 1 < L) (i : I) (A : Set G) : 0 < power u L i A :=
  pow_pos (one_pos.trans h) _

variable [Finite G]

lemma power_down (u : I → Set G → R) (h : 1 < L) : ScaleDown u (power u L) :=
  ⟨fun _ _ _ s ↦ pow_le_pow_right₀ h.le (rank_weak s),
    fun _ _ _ s ↦ pow_lt_pow_right₀ h (rank_strict s)⟩

lemma power_step (h : 1 < L) (s : u i A < u i B) :
    power u L i B * L ≤ power u L i A := by
  unfold power
  rw [← pow_succ]
  exact pow_le_pow_right₀ h.le (rank_strict s)

variable [Fintype I]

structure UnitCost (u : I → Set G → R) (P : (I → Set G) → I → Prop)
    (F : I → Set G) (V : I → I → Set G) (L : ℝ) (w : I → ℝ) : Prop where
  family : Pattern u P F V
  scale : 1 < L
  positive : ∀ i, 0 < w i
  tight : ∀ i, score (power u L) w (V i) = 1
  lower : ∀ Y, Feasible Y → Live u Y → 1 ≤ score (power u L) w Y

omit [Finite G] in
lemma norm (p : I → Set G → ℝ) (w : I → ℝ) (a : ℝ) (Y : I → Set G) :
    score p (fun i ↦ a * w i) Y = a * score p w Y := by
  simp only [score,Finset.mul_sum,mul_assoc]

theorem normalized [Nonempty I] (h : 1 < L) (hu : ∀ j, StrictMono (u j))
    (n : Nat.card I ≤ Nat.card G) (a : Policy u P) :
    ∃ F V w, UnitCost u P F V L w := by
  obtain ⟨w,V,b,_,v⟩ := support (power_down u h) hu n a
  obtain ⟨F,f⟩ := patterns (fun i ↦ (v i).1)
  obtain ⟨j⟩ := (inferInstance : Nonempty I)
  let M := score (power u L) w (V j)
  have z : 0 < M := Finset.sum_pos (fun i _ ↦ mul_pos (b i) (power_pos h i _))
    Finset.univ_nonempty
  have q (i r) : score (power u L) w (V i) ≤ score (power u L) w (V r) :=
    (v i).2 _ (v r).1.1.1 (v r).1.2.2.1
  refine ⟨F,V,fun i ↦ M⁻¹ * w i,f,h,fun i ↦ mul_pos (inv_pos.mpr z) (b i),?_,?_⟩
  · intro i
    rw [norm,le_antisymm (q i j) (q j i)]
    exact inv_mul_cancel₀ z.ne'
  intro Y y s
  rw [norm,le_inv_mul_iff₀ z,mul_one]
  exact (v j).2 Y y s

end FairMany.Tariff
