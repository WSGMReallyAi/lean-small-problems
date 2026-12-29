module

public import LeanSmallProblems.Erdos677.BandCore

/-!
# 任一不可省的中间条件都要占用两侧的起点间距
-/

@[expose] public section
namespace Erdos677.BandCost
open Finset BandCore EscapeClock

variable {k a b q H : ℕ} {S D T : Finset ℕ} {f : ℕ → ℕ}

def cost (k q : ℕ) := q - k + 1

lemma left (hw : witness k S D f) (hT : T ⊆ D) (hq : q ∈ T)
    (hmin : ∀ r ∈ T, f q ≤ f r)
    (ha : ∀ r ∈ T, a < f r ∧ first a r ≤ k)
    (hb : ∀ r ∈ T, f r < b ∧ first b r ≤ k) :
    (∑ r ∈ T, cost k r) + a + f q + 1 ≤ 2 * b := by
  induction T using Finset.strongInductionOn generalizing a q with
  | _ T ih =>
    have hq' := hT hq
    have hs := large hw hq'
    have hm := (hw q hq').2.1
    obtain ⟨hal,hac⟩ := ha q hq
    obtain ⟨hbl,hbc⟩ := hb q hq
    rw [← sum_erase_add _ _ hq]
    by_cases he : (T.erase q).Nonempty
    · obtain ⟨u,hu,humin⟩ := exists_min_image (T.erase q) f he
      have hh (r) (hr : r ∈ T.erase q) : f q < f r ∧ first (f q) r ≤ k := by
        obtain ⟨hne,h₁⟩ := mem_erase.mp hr
        exact ⟨lt_of_le_of_ne (hmin r h₁) (fun h =>
          hne (injective hw (hT h₁) hq' h.symm)),(hw q hq').2.2 r (hT h₁) hne⟩
      have hrec := ih _ (erase_ssubset hq) ((erase_subset _ _).trans hT)
        hu humin hh (fun r hr => hb r (mem_of_mem_erase hr))
      have hn := (hw u (hT (mem_of_mem_erase hu))).2.2 q hq' (mem_erase.mp hu).1.symm
      have hd := middle hal (hh u hu).1 hac hm hn
      unfold cost at *
      omega
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    have hd := middle hal hbl hac hm hbc
    unfold cost
    omega

theorem budget (hw : witness k S D f) (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ a + H) :
    ∃ T ⊆ D, D.card ≤ T.card + 2 ∧
      (∀ q ∈ T, k < q ∧ q < k + H) ∧
      ((∑ q ∈ T, cost k q) + 2 ≤ 2 * H ∨ T = ∅) := by
  by_cases hd : D.Nonempty
  · obtain ⟨u,hu,hmin⟩ := exists_min_image D f hd
    obtain ⟨v,hv,hmax⟩ := exists_max_image D f hd
    let T := (D.erase u).erase v
    have ht : T ⊆ D := (erase_subset _ _).trans (erase_subset _ _)
    have hl (q) (hq : q ∈ T) : f u < f q ∧ first (f u) q ≤ k := by
      have hn := (mem_erase.mp (mem_of_mem_erase hq)).1
      exact ⟨lt_of_le_of_ne (hmin q (ht hq)) (fun h =>
        hn (injective hw (ht hq) hu h.symm)),(hw u hu).2.2 q (ht hq) hn⟩
    have hr (q) (hq : q ∈ T) : f q < f v ∧ first (f v) q ≤ k := by
      have hn := (mem_erase.mp hq).1
      exact ⟨lt_of_le_of_ne (hmax q (ht hq)) (fun h =>
        hn (injective hw (ht hq) hv h)),(hw v hv).2.2 q (ht hq) hn⟩
    have ha := (hS _ (hw u hu).1).1
    have hb := (hS _ (hw v hv).1).2
    refine ⟨T,ht,?_,?_,?_⟩
    · have h₁ := card_le_card (show D ⊆ insert u (insert v T) by
        intro w h
        simp only [T,mem_insert,mem_erase]
        by_cases h₁ : w = u <;> by_cases h₂ : w = v <;> tauto)
      have h₂ := card_insert_le u (insert v T)
      have h₃ := card_insert_le v T
      omega
    · intro q hq
      obtain ⟨hl₁,hl₂⟩ := hl q hq
      obtain ⟨hr₁,hr₂⟩ := hr q hq
      have := middle hl₁ hr₁ hl₂ (hw q (ht hq)).2.1 hr₂
      exact ⟨large hw (ht hq),by omega⟩
    by_cases hn : T.Nonempty
    · obtain ⟨q,hq,hq'⟩ := exists_min_image T f hn
      have := left hw ht hq hq' hl hr
      have := (hl q hq).1
      left
      omega
    exact Or.inr (not_nonempty_iff_eq_empty.mp hn)
  rw [not_nonempty_iff_eq_empty.mp hd]
  exact ⟨∅,Subset.rfl,by simp,by simp,Or.inr rfl⟩

end Erdos677.BandCost
