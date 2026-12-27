module

public import LeanSmallProblems.FairStockCount

/-! All finite samples, with repetitions, of one or more reserve levels.
The same support works for every sample. -/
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


variable {Z₀ : Type*} [Fintype Z₀] {s₀ : Z₀ → ℕ} {B₀ : Z₀ → I → Set G}

open Classical in
lemma count_rows (D : Z₀ → Set I) (S : Set I) :
    ∑ z, (S ∩ D z).ncard = ∑ i ∈ S.toFinset, {z | i ∈ D z}.ncard := by
  classical
  have a (z) : (S ∩ D z).ncard = ∑ i ∈ S.toFinset, if i ∈ D z then 1 else 0 := by
    have e : S.toFinset.filter (· ∈ D z) = (S ∩ D z).toFinset := by ext; simp
    simp only [← Finset.sum_filter,e,Finset.sum_const,smul_eq_mul,mul_one,
      ncard_eq_toFinset_card']
  simp only [a]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e : Finset.univ.filter (fun z ↦ i ∈ D z) = {z | i ∈ D z}.toFinset := by ext; simp
  simp only [← Finset.sum_filter,e,Finset.sum_const,smul_eq_mul,mul_one,
    ncard_eq_toFinset_card']

open Classical in
theorem Law.family (h : Law u p Y v) (a : ∀ z, Level u p (s₀ z) (B₀ z)) :
    ∑ z, min (Active v).ncard ((Free Y).ncard - s₀ z) ≤
      ∑ i ∈ (Active v).toFinset, {z | u i (Y i) < u i (B₀ z i)}.ncard := by
  classical
  exact (Finset.sum_le_sum fun z _ ↦ h.lower (a z)).trans_eq
    (count_rows (fun z ↦ Fell u (B₀ z) Y) _)

theorem Law.cap (h : Law u p Y v) (a : ∀ z, Level u p (s₀ z) (B₀ z))
    (c : ∀ i ∈ Active v, {z | u i (Y i) < u i (B₀ z i)}.ncard ≤ d) :
    ∑ z, min (Active v).ncard ((Free Y).ncard - s₀ z) ≤ (Active v).ncard * d := by
  classical
  apply (h.family a).trans
  simpa only [Finset.sum_const,smul_eq_mul,← ncard_eq_toFinset_card'] using
    Finset.sum_le_sum (s := (Active v).toFinset)
      (fun i e ↦ c i (mem_toFinset.mp e))

omit [Fintype Z₀] in
theorem Law.samples [Finite Z₀] (h : Law u p Y v) (a : ∀ z, Level u p (s₀ z) (B₀ z))
    (b : ∀ z, s₀ z ≤ r) (lt : d < Nat.card Z₀)
    (c : ∀ i ∈ Active v, {z | u i (Y i) < u i (B₀ z i)}.ncard ≤ d) :
    Nat.card Z₀ * ((Free Y).ncard - r) ≤ (Active v).ncard * d := by
  let := Fintype.ofFinite Z₀
  have n : Nat.card Z₀ * min (Active v).ncard ((Free Y).ncard - r) ≤
      (Active v).ncard * d := by
    refine le_trans ?_ (h.cap a c)
    rw [Nat.card_eq_fintype_card,← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
    exact Finset.sum_le_sum fun z _ ↦ min_le_min le_rfl (Nat.sub_le_sub_left (b z) _)
  rcases le_total (Active v).ncard ((Free Y).ncard - r) with o|o
  · rw [min_eq_left o,Nat.mul_comm] at n
    exact False.elim ((Nat.mul_lt_mul_of_pos_left lt
      ((ncard_pos (toFinite _)).mpr h.nonempty)).not_ge n)
  rwa [min_eq_right o] at n

end FairMany.Tariff
