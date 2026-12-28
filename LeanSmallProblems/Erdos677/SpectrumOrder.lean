module

public import LeanSmallProblems.Erdos677.SpectrumJoin

/-!
# 任意互异排列的广义 677

若不保留序列顺序，任意两个不交等势非空有限集都必须有不同的并。
这恰好由长度二的测试刻画。存在最小元时，此性质等价于全序。
-/

@[expose] public section
namespace Erdos677.SpectrumOrder

variable {α : Type*} [SemilatticeSup α]

def unique (α : Type*) [SemilatticeSup α] :=
  ∀ (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty), Disjoint s t →
    s.card = t.card → s.sup' hs id ≠ t.sup' ht id

def small (α : Type*) [SemilatticeSup α] :=
  ∀ a b : α, ¬a ≤ b → ¬b ≤ a → ∀ c ≤ a ⊔ b, c = a ∨ c = b ∨ c = a ⊔ b

theorem pair (hu : unique α) : small α := by
  classical
  intro a b hab hba c hc
  by_contra! hn
  have hx : a ≠ a ⊔ b := fun h => hba (h.symm ▸ (le_sup_right : b ≤ a ⊔ b))
  have hy : b ≠ a ⊔ b := fun h => hab (h.symm ▸ (le_sup_left : a ≤ a ⊔ b))
  have hn' : a ≠ b := fun h => hab h.le
  have hs : ({a,b} : Finset α).Nonempty := by simp
  have ht : ({c,a ⊔ b} : Finset α).Nonempty := by simp
  have hd : Disjoint ({a,b} : Finset α) {c,a ⊔ b} := by
    simp [Finset.disjoint_left,hx,hy,hn.1.symm,hn.2.1.symm]
  exact hu _ _ hs ht hd (by simp [hn',hn.2.2]) (by simp [sup_eq_right.mpr hc])

theorem proper (s : Finset α) (hs : s.Nonempty) (hn : s.sup' hs id ∉ s) :
    ∃ a b : α, ¬a ≤ b ∧ ¬b ≤ a ∧ s.sup' hs id = a ⊔ b := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simp at hn
  | cons a s ha hs ih =>
    rw [Finset.sup'_cons hs,id_eq] at hn ⊢
    rw [Finset.mem_cons] at hn
    by_cases h : a ≤ s.sup' hs id
    · rw [sup_eq_right.mpr h] at hn ⊢
      exact ih fun hm => hn (.inr hm)
    have h' : ¬s.sup' hs id ≤ a := fun hx => hn (.inl (sup_eq_left.mpr hx))
    exact ⟨a,_,h,h',rfl⟩

theorem max_two (h : small α) {s t : Finset α} (hs : s.Nonempty) (ht : t.Nonempty)
    (hd : Disjoint s t) (he : s.sup' hs id = t.sup' ht id) (hn : s.sup' hs id ∉ s) :
    s.card + t.card ≤ 3 := by
  classical
  obtain ⟨a,b,hab,hba,hg⟩ := proper s hs hn
  have sub : s ∪ t ⊆ ({a,b,a ⊔ b} : Finset α) := by
    intro c hc
    have hl : c ≤ a ⊔ b := by
      rw [← hg]
      rcases Finset.mem_union.mp hc with hm|hm
      · exact Finset.le_sup' id hm
      · rw [he]
        exact Finset.le_sup' id hm
    simpa using h a b hab hba c hl
  rw [← Finset.card_union_of_disjoint hd]
  exact (Finset.card_le_card sub).trans (by
    have h₁ := Finset.card_insert_le a ({b,a ⊔ b} : Finset α)
    have h₂ := Finset.card_insert_le b ({a ⊔ b} : Finset α)
    rw [Finset.card_singleton] at h₂
    omega)

theorem classify : unique α ↔ small α := by
  classical
  refine ⟨pair,?_⟩
  intro h s t hs ht hd hc he
  have hn : s.sup' hs id ∉ s ∨ t.sup' ht id ∉ t := by
    by_contra! hf
    exact Finset.disjoint_left.mp hd hf.1 (he.symm ▸ hf.2)
  have hl : s.card + t.card ≤ 3 := by
    rcases hn with hx|hx
    · exact max_two h hs ht hd he hx
    · rw [add_comm]
      exact max_two h ht hs hd.symm he.symm hx
  have := Finset.card_pos.mpr hs
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
  simp at he
  simp [he] at hd

theorem bottom [OrderBot α] : unique α ↔ ∀ a b : α, a ≤ b ∨ b ≤ a := by
  rw [classify]
  constructor
  · intro h a b
    by_contra! hn
    rcases h a b hn.1 hn.2 ⊥ bot_le with ha|hb|hc
    · exact hn.1 (ha ▸ (bot_le : (⊥ : α) ≤ b))
    · exact hn.2 (hb ▸ (bot_le : (⊥ : α) ≤ a))
    · exact hn.1 (le_sup_left.trans (hc ▸ (bot_le : (⊥ : α) ≤ b)))
  · intro h a b ha hb
    exact (hb ((h a b).resolve_left ha)).elim

end Erdos677.SpectrumOrder
