module

public import LeanSmallProblems.FairLaunchBill

/-! Item sets where only very large bundles can meet a given person's raised request. -/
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

def Held (u : I → Set G → R) (F : I → Set G) (i : I) (A : Set G) (s : ℕ) :=
  ∀ B ⊆ A, u i (F i) < u i B → A.ncard ≤ s + B.ncard

variable [Finite G]

omit [Fintype I] in
lemma Jump.lock (g : Jump u H F S K r₀ r s)
    (v : Leaves u F S {i} A A.ncard) : Held u F i A s :=
  fun _ b d ↦ g.restricted v b (Funds.strict S d)

omit [Fintype I] in
theorem Jump.block (g : Jump u H F S K r₀ r s)
    (h : PaidRow u F S (K i) X i) : Held u F i (X i) s := by
  have q := h.available {i}
  rw [single_items] at q
  exact g.lock q

omit [Fintype I] in
theorem Jump.claim (g : Jump u H F S K r₀ r s) (hu : ∀ i, StrictMono (u i))
    (h : PaidRow u F S (K i) X i) (e : Scale.Claim u X (K i) q i A) :
    Held u F i ((X q ∪ X i) \ A) s := by
  apply g.lock
  rw [(claim_pool hu h.part.1 e).2]
  exact h.release hu e

omit [Fintype I] in
theorem Jump.reserve (g : Jump u H F S K r₀ r s) (e : i ∈ S) :
    ∃ X Y, PaidRow u F S (K i) X i ∧ Feasible Y ∧ Meets u H Y ∧
      r₀ i ≤ (Free Y).ncard ∧ (∀ j, j ≠ i → u j (X j) ≤ u j (Y j)) ∧
      Held u F i (Y i ∪ Free Y) s := by
  obtain ⟨X,x,y⟩ := g.rows i e
  obtain ⟨Y,a,b,c,d⟩ := (show Projects _ _ _ _ _ from y)
  refine ⟨X,Y,x,a,b,c,d,fun B z t ↦ ?_⟩
  have l : ∀ j, j ≠ i → u j (F j) ≤ u j (Y j) :=
    fun j h ↦ (x.funds j).1.trans (d j h)
  obtain ⟨Z,z',m,q,v,_,f⟩ := Space.put a z l t.le
  have k := g.max z' (fun j ↦ (g.low.up j).trans (m j))
    (fun j h ↦ by
      by_cases o : j = i
      · subst j; rwa [q]
      rw [v j o]
      exact ((x.funds j).2 h).trans_le (d j o))
  rw [ncard_union_eq (Space.vacant Y i)]
  omega

end FairMany.Tariff
