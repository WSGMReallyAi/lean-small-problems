module

public import LeanSmallProblems.FairLaunchSelect

/-! The coordinatewise minima of the selected partial assignments
are simultaneous lower bounds. An allocation strictly above each
of them in the designated group must use up some reserve. -/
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

variable {P₀ : (I → Set G) → I → (I → Set G) → Prop}
  {V₀ V₁ : I → I → Set G} {j₀ : I → I}

structure Shadow (u : I → Set G → R) (H F : I → Set G) (S : Set I)
    (r : ℕ) (K : I → ℕ) : Prop where
  up : Meets u H F
  off : ∀ i ∉ S, F i = H i
  row : ∀ i ∈ S, ∃ W X, Rise u H K S r W X i ∧ Meets u F W
  limit : ∀ Y, Feasible Y → Meets u H Y → Improves u F Y S → (Free Y).ncard < r

lemma group_cap (c : 1 < L) (h : (Fintype.card I : ℝ) < L) (z : ∀ i, 0 ≤ w i)
    (a : Active w = S) (b : S.Nonempty)
    (d : ∀ i ∈ S, ∃ W, BestWith u H (power u L) w r W ∧ u i (W i) = u i (F i))
    [Finite G] (y : Feasible Y) (m : Meets u H Y) (o : Improves u F Y S) :
    (Free Y).ncard < r := by
  by_contra! t
  let p := power u L
  have q (i : I) : 0 ≤ w i * p i (Y i) := mul_nonneg (z i) (power_pos c i _).le
  have v : 0 < score p w Y := by
    obtain ⟨i,e⟩ := b
    have q' : i ∈ Active w := by rwa [a]
    exact (mul_pos (show 0 < w i from q') (power_pos c i (Y i))).trans_le
      (Finset.single_le_sum (fun i _ ↦ q i) (Finset.mem_univ i))
  have f (i) : w i * p i (Y i) * L ≤ score p w Y := by
    by_cases e : i ∈ S
    · obtain ⟨W,k,n⟩ := d i e
      have j := (mul_le_mul_of_nonneg_left (power_step c (n.trans_lt (o i e))) (z i))
      rw [← mul_assoc] at j
      exact j.trans ((Finset.single_le_sum (f := fun l ↦ w l * p l (W l))
        (fun l _ ↦ mul_nonneg (z l) (power_pos c _ _).le) (Finset.mem_univ i)).trans (k _ y m t))
    have g : w i = 0 := le_antisymm (le_of_not_gt fun l ↦ e
      (show i ∈ S from a ▸ (show i ∈ Active w from l))) (z _)
    rw [g,zero_mul,zero_mul]
    exact v.le
  have u' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ f i
  rw [← Finset.sum_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at u'
  exact (mul_lt_mul_of_pos_left h v).not_ge (u'.trans_eq (mul_comm _ _))

omit [Fintype I] in
lemma Shadow.high (x : Shadow u H F S r K) (a : i ∈ S) :
    ∃ X, Partitioned X ∧ Efficient u X ∧ Meets u F X ∧ Improves u F X S ∧
      Fails u X (K i) (X i) := by
  obtain ⟨W,X,v,m⟩ := x.row i a
  exact ⟨X,v.part,v.po,fun j ↦ (m j).trans (v.meet j),
    fun j h ↦ (m j).trans_lt (v.up _ h),v.fail⟩

end FairMany.Tariff
