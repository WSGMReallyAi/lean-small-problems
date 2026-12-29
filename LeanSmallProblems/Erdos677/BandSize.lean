module

public import LeanSmallProblems.Erdos677.BandCost

/-!
# 对所有候选同时有效的检验数上界
-/

@[expose] public section
namespace Erdos677.BandSize
open Finset BandCore BandCost EscapeClock

variable {k a H : ℕ} {S D T Q : Finset ℕ}

lemma distinct_cost (hT : ∀ q ∈ T, k < q) :
    T.card * (T.card + 3) ≤ 2 * ∑ q ∈ T, cost k q := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hn : T.Nonempty
    · let q := T.max' hn
      have hq : q ∈ T := max'_mem T hn
      have hb : T ⊆ Ioc k q :=
        fun r hr => mem_Ioc.mpr ⟨hT r hr,le_max' _ _ hr⟩
      have hx := card_le_card hb
      rw [Nat.card_Ioc] at hx
      have hp := card_pos.mpr hn
      have hc := ih _ (erase_ssubset hq) (fun r hr => hT r (mem_of_mem_erase hr))
      have he : (T.erase q).card + 1 = T.card := by rw [card_erase_of_mem hq]; omega
      rw [← sum_erase_add _ _ hq,← he]
      have ht : (T.erase q).card + 1 ≤ q - k := he.trans_le hx
      unfold cost
      unfold cost at hc
      nlinarith
    simp [not_nonempty_iff_eq_empty.mp hn]

theorem limit {f : ℕ → ℕ} (hw : witness k S D f) (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ a + H) :
    D.card ≤ 2 ∨ (D.card - 2) * (D.card + 1) + 4 ≤ 4 * H := by
  obtain ⟨T,ht,hc,hr,hs⟩ := budget hw hS
  rcases hs with hb|rfl
  · right
    have h₁ := distinct_cost (fun q hq => (hr q hq).1)
    have h₂ := Nat.mul_le_mul (by omega : D.card - 2 ≤ T.card)
      (by omega : D.card + 1 ≤ T.card + 3)
    omega
  exact Or.inl (by simpa only [card_empty,zero_add] using hc)

theorem compress (k : ℕ) (Q : Finset ℕ) (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ a + H) :
    ∃ D ⊆ Q, keeps k S Q D ∧
      (D.card ≤ 2 ∨ (D.card - 2) * (D.card + 1) + 4 ≤ 4 * H) := by
  obtain ⟨D,hd,he,f,hw⟩ := minimal k S Q
  exact ⟨D,hd,he,limit hw hS⟩

theorem two (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ a + H)
    (hQ : ∀ q ∈ Q, k + H ≤ q ∨ ∀ y ∈ S, first y q ≤ k) :
    ∃ D ⊆ Q, keeps k S Q D ∧ D.card ≤ 2 := by
  obtain ⟨D,hd,he,f,hw⟩ := minimal k S Q
  refine ⟨D,hd,he,?_⟩
  obtain ⟨T,ht,hc,hr,_⟩ := budget hw hS
  have hn : T = ∅ := by
    apply eq_empty_of_forall_notMem
    intro q hq
    have hs := ht hq
    have ha := (hQ q (hd hs)).resolve_left (hr q hq).2.not_ge
    exact (hw q hs).2.1.not_ge (ha _ (hw q hs).1)
  simpa [hn] using hc

theorem interval (k x : ℕ) (hS : ∀ y ∈ S, a ≤ y ∧ y ≤ a + H) :
    ∃ D ⊆ visible x k, (D.card ≤ 2 ∨ (D.card - 2) * (D.card + 1) + 4 ≤ 4 * H) ∧
      ∀ y ∈ S, (∀ q ∈ D, q ∣ lcmInterval y k) ↔ lcmInterval x k ∣ lcmInterval y k := by
  obtain ⟨D,hd,he,hn⟩ := compress k (visible x k) hS
  refine ⟨D,hd,hn,?_⟩
  intro y hy
  rw [← coverage,← he y hy]
  exact forall_congr' fun q => forall_congr' fun hq =>
    (arrival (mem_visible.mp (hd hq)).1).symm

end Erdos677.BandSize
