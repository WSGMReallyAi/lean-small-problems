module

public import LeanSmallProblems.Erdos677.SpectrumParent

/-!
# 不同位置的同标冲突给出严格更小的碰撞

下降前两个端点之差为 q。下降后长度 q - 1 已经达到新公共值允许的最大长度。
-/

@[expose] public section
namespace Erdos677.SpectrumDescent
open SpectrumBlock SpectrumAtom SpectrumCorner SpectrumParent

variable {a b c d g q : ℕ}

def collision (g : ℕ) := ∃ m n k : ℕ, 0 < k ∧ n + k ≤ m ∧
  lcmInterval m k = g ∧ lcmInterval n k = g

def simple (g : ℕ) := ∀ a b c d, Corner g a b → Corner g c d → b - a = d - c → a = c

theorem spaced (hx : Corner g a b) (hy : Corner g c d)
    (h : a < c) (he : b - a = d - c) : b ≤ c := by
  have hd : b - a ∣ c := he.symm ▸ (label hy).2
  have := Nat.le_of_dvd (show 0 < c - a by omega) (Nat.dvd_sub hd (label hx).2)
  have := hx.lt
  omega

theorem common (hx : Corner g a b) (hy : Corner g c d)
    (he : b - a = d - c) : middle a b = middle c d := by
  obtain ⟨p,e,hp,he',hq,_,_,_⟩ := pullback hx
  have h₁ := descent hx hp he' hq
  have h₂ := descent hy hp he' (he.symm.trans hq)
  exact Nat.eq_of_mul_eq_mul_right hp.pos (h₁.symm.trans h₂)

theorem decrease (hx : Corner g a b) (hy : Corner g c d)
    (h : a < c) (he : b - a = d - c) :
    collision (middle a b) ∧ middle a b < g ∧
    ∀ n k, lcmInterval n k ∣ middle a b → k ≤ b - a - 1 := by
  have hl := (label hx).1.one_lt
  have hh := spaced hx hy h he
  have hg := common hx hy he
  obtain ⟨_,_,_,_,_,_,_,hlt⟩ := pullback hx
  refine ⟨⟨c,a,b - a - 1,by omega,by omega,?_,(interior hx).symm⟩,hlt,?_⟩
  · rw [he,← interior hy,hg]
  · intro n k hd
    have := limit (first_gap hx) hd
    omega

theorem smaller (hn : ¬simple g) : ∃ h < g, collision h := by
  unfold simple at hn
  push Not at hn
  obtain ⟨a,b,c,d,hx,hy,he,h⟩ := hn
  rcases h.lt_or_gt with h|h
  · have hs := decrease hx hy h he
    exact ⟨_,hs.2.1,hs.1⟩
  · have hs := decrease hy hx h he.symm
    exact ⟨_,hs.2.1,hs.1⟩

theorem minimal (h : ∀ z < g, ¬collision z) : simple g := by
  by_contra hn
  obtain ⟨z,hz,hc⟩ := smaller hn
  exact h z hz hc

theorem statement : StatementFC ↔ ∀ g, simple g → ¬collision g := by
  constructor
  · rintro hc g _ ⟨m,n,k,hk,hm,h₁,h₂⟩
    exact hc m n k hk hm (h₁.trans h₂.symm)
  · intro hs
    have no (g : ℕ) : ¬collision g := by
      induction g using Nat.strong_induction_on with
      | ind g ih => exact hs g (minimal ih)
    intro m n k hk hm he
    exact no _ ⟨m,n,k,hk,hm,he,rfl⟩

end Erdos677.SpectrumDescent
