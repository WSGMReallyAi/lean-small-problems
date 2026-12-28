module

public import Mathlib

/-!
# 左右代价与二分图的对偶

P i j 表示左右预算 i、j 足够。失败格组成向下封闭的二分图。
即使有无限长的行或列，任何有限大小的匹配都能换成反对角匹配。
-/

@[expose] public section
namespace Erdos677.SpectrumDual
open Finset

def Increasing (P : ℕ → ℕ → Prop) :=
  ∀ ⦃i j a b⦄, i ≤ a → j ≤ b → P i j → P a b

def Matching (P : ℕ → ℕ → Prop) (n : ℕ) :=
  ∃ u v : ℕ → ℕ, Set.InjOn u ↑(range n) ∧ Set.InjOn v ↑(range n) ∧
    ∀ t < n, ¬P (u t) (v t)

def Covers (P : ℕ → ℕ → Prop) (s t : Finset ℕ) :=
  ∀ i j, ¬P i j → i ∈ s ∨ j ∈ t

variable {P : ℕ → ℕ → Prop} {n i j : ℕ} {s t : Finset ℕ}

theorem weak (hm : Matching P n) (hc : Covers P s t) : n ≤ s.card + t.card := by
  obtain ⟨u,v,hu,hv,he⟩ := hm
  have h₁ : #((range n).filter fun x => u x ∈ s) ≤ #s :=
    card_le_card_of_injOn u (fun _ h => (mem_filter.mp h).2)
      (hu.mono (fun _ h => (mem_filter.mp h).1))
  have h₂ : #((range n).filter fun x => u x ∉ s) ≤ #t := by
    refine card_le_card_of_injOn v ?_ (hv.mono (fun _ h => (mem_filter.mp h).1))
    intro x hx
    obtain ⟨hl,hr⟩ := mem_filter.mp hx
    exact (hc _ _ (he x (mem_range.mp hl))).resolve_left hr
  have h := Nat.add_le_add h₁ h₂
  rwa [card_filter_add_card_filter_not (fun x => u x ∈ s),card_range] at h

theorem cover (hp : Increasing P) (h : P i j) : Covers P (range i) (range j) := by
  intro a b hn
  simp only [mem_range]
  by_contra! he
  exact hn (hp he.1 he.2 h)

theorem anti (he : ∀ i < n, ¬P i (n - 1 - i)) : Matching P n := by
  refine ⟨id,fun i => n - 1 - i,Set.injOn_id _,?_,he⟩
  intro i hi j hj hij
  have := mem_range.mp hi
  have := mem_range.mp hj
  dsimp at hij
  omega

theorem lower (hp : Increasing P) :
    Matching P n ↔ ∀ i j, P i j → n ≤ i + j := by
  constructor
  · intro h i j hij
    simpa only [card_range] using weak h (cover hp hij)
  · intro h
    apply anti
    intro i hi he
    have := h _ _ he
    omega

theorem canonical (hp : Increasing P) :
    Matching P n ↔ ∀ i < n, ¬P i (n - 1 - i) := by
  refine ⟨fun h i hi he => ?_,anti⟩
  have := (lower hp).mp h _ _ he
  omega

theorem duality (hp : Increasing P) :
    Matching P n ↔ ∀ s t, Covers P s t → n ≤ s.card + t.card := by
  refine ⟨fun h _ _ => weak h,fun h => (lower hp).mpr ?_⟩
  intro a b hab
  simpa only [card_range] using h _ _ (cover hp hab)

theorem sharp (hp : Increasing P) (h : P i j) (hm : Matching P (i + j)) :
    (∀ r, Matching P r → r ≤ i + j) ∧
    Covers P (range i) (range j) ∧ ∀ s t, Covers P s t → i + j ≤ s.card + t.card :=
  ⟨fun _ hr => (lower hp).mp hr _ _ h,cover hp h,fun _ _ => weak hm⟩

end Erdos677.SpectrumDual
