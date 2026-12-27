module

public import LeanSmallProblems.FairStockLevel

/-! Each person may use a different reference allocation and even
a different reserve level. Weak offers are paid by releasing one unit
of the common reserve per person who needs it. -/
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

def Quote (u : I → Set G → R) (p : I → Set G → ℝ) (b : ℕ)
    (i : I) (A : Set G) :=
  ∃ t ≤ b, ∃ W, Level u p t W ∧ u i (W i) ≤ u i A

lemma Quote.live (a : Quote u p b i A) : u i ∅ < u i A := by
  obtain ⟨_,_,_,h,n⟩ := a
  exact (h.live i).trans_le n

lemma Quote.le (a : Quote u p b i A) (g : Gauge u p L) (y : Feasible Y)
    (l : Live u Y) (f : b ≤ (Free Y).ncard) : p i A ≤ total p Y := by
  obtain ⟨_,d,W,h,n⟩ := a
  exact ((g.weak n).trans (g.at_most W _)).trans (h.best _ y l (d.trans f))

variable [Nonempty I] [Finite G]

theorem Level.strict (x : Level u p t X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (y : Feasible Y) (f : b ≤ (Free Y).ncard)
    (a : ∀ i, u i (X i) ≤ u i (Y i) ∨
      ∃ A, Quote u p b i A ∧ u i A < u i (Y i)) : (Free Y).ncard ≤ t := by
  have h (i) : ∃ A, u i ∅ < u i A ∧
      (u i (X i) ≤ u i (Y i) ∨ u i A < u i (Y i)) ∧
      (A = Y i ∨ Quote u p b i A) := by
    rcases a i with q|⟨A,c,q⟩
    · exact ⟨_,(x.live i).trans_le q,Or.inl q,Or.inl rfl⟩
    exact ⟨_,c.live,Or.inr q,Or.inr c⟩
  choose F d l r using h
  have e : Live u Y := fun i ↦ (l i).elim ((x.live i).trans_le) ((d i).trans)
  refine x.stop hu g le_rfl x.live (fun i ↦ ?_) d y l
  rcases r i with k|k
  · rw [k]; exact g.at_most Y i
  exact k.le g y e f

theorem Level.group (x : Level u p t X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (y : Feasible Y)
    (a : ∀ i, u i (X i) ≤ u i (Y i) ∨
      ∃ A, Quote u p b i A ∧ u i A ≤ u i (Y i) ∧ (i ∈ S ∨ u i A < u i (Y i))) :
    (Free Y).ncard ≤ t + S.ncard ∨ (Free Y).ncard < b + S.ncard := by
  by_contra! f
  obtain ⟨Z,z,m,h,r⟩ := boost_reserve (b := max (t + 1) b) hu y (S := S) (by omega)
  have k (i) : u i (X i) ≤ u i (Z i) ∨ ∃ A, Quote u p b i A ∧ u i A < u i (Z i) := by
    rcases a i with n|⟨A,d,n,q⟩
    · exact Or.inl (n.trans (m i))
    exact Or.inr ⟨A,d,q.elim (fun v ↦ n.trans_lt (h i v)) (fun v ↦ v.trans_le (m i))⟩
  have := x.strict hu g z (by omega : b ≤ (Free Z).ncard) k
  omega

theorem Level.loss (x : Level u p t X) (hu : ∀ j, StrictMono (u j))
    (g : Gauge u p L) (y : Feasible Y)
    (q : ∀ i, Quote u p b i (F i)) (m : Meets u F Y) :
    (Free Y).ncard ≤ max (t+1) b - 1 +
      {i | u i (Y i) < u i (X i) ∧ u i (Y i) = u i (F i)}.ncard := by
  let S := {i | u i (Y i) < u i (X i) ∧ u i (Y i) = u i (F i)}
  have a (i) : u i (X i) ≤ u i (Y i) ∨
      ∃ A, Quote u p b i A ∧ u i A ≤ u i (Y i) ∧ (i ∈ S ∨ u i A < u i (Y i)) := by
    rcases lt_or_ge (u i (Y i)) (u i (X i)) with n|n
    · exact Or.inr ⟨F i,q i,m i,(m i).eq_or_lt.imp (fun e ↦ ⟨n,e.symm⟩) id⟩
    exact Or.inl n
  have := x.group hu g y a
  unfold S at *
  omega

end FairMany.Tariff
