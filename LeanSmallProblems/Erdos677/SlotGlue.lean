module

public import LeanSmallProblems.Erdos677.SlotSpan

/-!
# 两个位置定参数，固定两个位置的三点检验足以拼接

只对每个位置各自量化一个还原因子，最后给出同一整列。
-/

@[expose] public section
namespace Erdos677.SlotGlue
open SlotSpan

variable {n i j X Y d e : ℕ} {r c : ℕ → ℕ}

def row (r c : ℕ → ℕ) (i X d : ℕ) :=
  ∃ u, X + i = r i * u ∧ d = c i * u

lemma cross (h : row r c i X d) (h' : row r c i Y e) :
    (X + i) * e = (Y + i) * d := by
  obtain ⟨u,hu,hd⟩ := h
  obtain ⟨v,hv,he⟩ := h'
  rw [hu,hv,hd,he]
  ring

lemma pair (hij : i < j) (hd : 0 < d) (hi : row r c i X d) (hj : row r c j X d)
    (hi' : row r c i Y e) (hj' : row r c j Y e) :
    X = Y ∧ d = e := by
  have hu := cross hi hi'
  have hv := cross hj hj'
  have hs : (j - i) * e = (j - i) * d := by
    rw [show j - i = X + j - (X + i) by omega,Nat.sub_mul,hv,hu,
      ← Nat.sub_mul,show Y + j - (Y + i) = X + j - (X + i) by omega]
  have he := Nat.mul_left_cancel (Nat.sub_pos_of_lt hij) hs
  subst e
  exact ⟨Nat.add_right_cancel (Nat.mul_right_cancel hd hu),rfl⟩

theorem triples (hn : 0 < n) (hc : ∀ i ≤ n, 0 < c i) :
    (∃ X d t, 0 < d ∧ fit n X d r c t) ↔
      ∀ i ≤ n, ∃ X d, 0 < d ∧ row r c 0 X d ∧ row r c 1 X d ∧ row r c i X d := by
  constructor
  · rintro ⟨X,d,t,hd,h⟩
    have hr (i) (hi : i ≤ n) : row r c i X d := ⟨t i,(h i hi).1,(scaled h hi).symm⟩
    exact fun i hi => ⟨X,d,hd,hr 0 (Nat.zero_le _),hr 1 hn,hr i hi⟩
  · intro h
    obtain ⟨X,d,hd,h₀,h₁,_⟩ := h 0 (Nat.zero_le _)
    refine ⟨X,d,fun i => d / c i,hd,?_⟩
    intro i hi
    obtain ⟨Y,e,_,h₀',h₁',he⟩ := h i hi
    obtain ⟨rfl,rfl⟩ := pair Nat.zero_lt_one hd h₀ h₁ h₀' h₁'
    obtain ⟨u,hu,hv⟩ := he
    dsimp
    rw [hv,Nat.mul_div_cancel_left _ (hc i hi)]
    exact ⟨hu, by rw [add_right_comm,hu,add_mul]⟩

end Erdos677.SlotGlue
