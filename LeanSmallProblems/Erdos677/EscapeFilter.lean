module

public import Mathlib

/-!
# 自适应有限询问及其适用边界

固定一份回答记录。若每个有限片段都能由任意高的点实现，任何沿这份记录
继续询问、仅在该片段无实现时停止的过程都不能有良基严格递降量。
-/

@[expose] public section
namespace Erdos677.EscapeFilter
open Finset

variable {I X : Type*} {P : I → X → Prop} {H : X → ℕ}

def live (P : I → X → Prop) (H : X → ℕ) (s : Finset I) : Prop :=
  ∀ N, ∃ x, N ≤ H x ∧ ∀ i ∈ s, P i x

theorem no_rank {S V : Type*} {r : V → V → Prop}
    (wf : WellFounded r) (hs : ∀ s, live P H s)
    (queries : S → Finset I) (rank : S → V) (start : S)
    (step : ∀ a, live P H (queries a) →
      ∃ b, queries a ⊆ queries b ∧ r (rank b) (rank a)) : False := by
  have h (v : V) : ∀ a, rank a = v → False := by
    induction v using wf.induction with
    | h v ih =>
      intro a he
      obtain ⟨b,_,hb⟩ := step a (hs _)
      exact ih _ (he ▸ hb : r (rank b) v) b rfl
  exact h _ start rfl

theorem bounded_finite {s : Finset X} (hn : ∀ t : Finset I, ∃ x ∈ s, ∀ i ∈ t, P i x) :
    ∃ x ∈ s, ∀ i, P i x := by
  classical
  by_contra! h
  obtain ⟨u,hu,_⟩ := hn ∅
  have : Nonempty I := (h u hu).nonempty
  choose! f hf using h
  obtain ⟨x,hx,he⟩ := hn (s.image f)
  exact hf x hx (he (f x) (mem_image_of_mem _ hx))

end Erdos677.EscapeFilter
