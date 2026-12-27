module

public import LeanSmallProblems.FairLaunchChoose
import Mathlib.Tactic.Linarith

/-! An exact one-unit change in maximum reserve after asking a
specific additional person to improve strictly. The statement concerns
a common floor, even when different optima attain different coordinates. -/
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

lemma Lead.tie (h : Lead p W j) (g : Gauge u p L)
    (w : Level u p r W) (e : Shelf u p r F) :
    u j (W j) = u j (F j) := by
  apply le_antisymm _ (e.base w le_rfl _)
  by_contra! a
  have b := (g.step a).trans ((e.quoted j).le g w.feasible w.live w.room)
  have d : (Fintype.card I : ℝ) < L := by
    have t : (Fintype.card I : ℝ) ≤ (Fintype.card I : ℝ) * Fintype.card I := by
      exact_mod_cast (Nat.le_mul_self (Fintype.card I))
    linarith [g.high]
  exact (mul_lt_mul_of_pos_left d (g.positive j (W j))).not_ge
    ((b.trans h.total_le).trans_eq (mul_comm _ _))

theorem Lead.pivot (h : Lead p W j) (g : Gauge u p L)
    (w : Level u p r W) (e : Shelf u p r F)
    (y : Feasible Y) (m : Meets u F Y)
    (t : insert j (Strong u F W) ⊆ Strong u F Y) : (Free Y).ncard < r := by
  classical
  let X (i) := if i = j then Y j else W i
  have a : u j (W j) < u j (Y j) := by
    rw [h.tie g w e]
    exact t (Or.inl rfl)
  have l : Meets u W X := by
    intro i; by_cases d : i = j
    · subst i; simpa [X] using a.le
    simp [X,d]
  apply h.stop g l (by simpa [X] using a) w e y
  intro i
  by_cases d : i = j
  · subst i; exact Or.inr (t (Or.inl rfl))
  rcases (e.base w le_rfl i).eq_or_lt with q|q
  · left; simpa only [X,ite_eq_right d,← q] using (m i)
  exact Or.inr (t (Or.inr q))

omit [Fintype I] in
lemma list_can (y : Feasible Y) (m : Meets u F Y) (h : T ⊆ Strong u F Y)
    (b : t ≤ (Free Y).ncard) : Domain.Can u F univ T ∅ t :=
  Domain.can_iff.mpr ⟨Y,Domain.all_pay.mpr ⟨y,m⟩,fun _ e ↦ ⟨mem_univ _,h e⟩,b⟩

omit [Fintype I] in
lemma list_upper (h : ∀ Y, Feasible Y → Meets u F Y → T ⊆ Strong u F Y →
    (Free Y).ncard < r) : ¬ Domain.Can u F univ T ∅ r := by
  intro d
  obtain ⟨Y,y,t,b⟩ := Domain.can_iff.mp d
  obtain ⟨v,m⟩ := Domain.all_pay.mp y
  exact (h Y v m (fun _ e ↦ (t e).2)).not_ge b

variable [Finite G]

theorem Lead.values (h : Lead p W j) (g : Gauge u p L) (hu : ∀ i, StrictMono (u i))
    (w : Level u p (r + 1) W) (e : Shelf u p (r + 1) F) :
    Domain.L u F univ (Strong u F W) ∅ (r + 1) ∧
    Domain.L u F univ (insert j (Strong u F W)) ∅ r := by
  have c := list_can w.feasible (e.base w le_rfl) Subset.rfl w.room
  have d := list_upper (fun _ y m t ↦ h.pivot g w e y m t)
  refine ⟨⟨c,fun t a ↦ ?_⟩,⟨c.add hu (mem_univ _) (by simp),fun t a ↦ ?_⟩⟩
  · by_contra! z
    exact d ((a.mono Subset.rfl Subset.rfl (by omega : r + 1 + 1 ≤ t)).add hu
      (mem_univ _) (by simp))
  by_contra! z
  exact d (a.mono Subset.rfl Subset.rfl z)

end FairMany.Tariff
