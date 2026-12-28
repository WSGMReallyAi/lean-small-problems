module

public import Mathlib

/-!
# 一般并半格的区分见证

不用最小元或分配律。先以“不在给定的下集内”实现任意并半格。
再允许更精简的标签系统。若同一标签在一组出现两次就会命中另一组，
则不同的并恰由两组总共只出现一次的标签见证。
-/

@[expose] public section
namespace Erdos677.SpectrumJoin

variable {ι α γ : Type*} {I J : Finset ι}

def seen (E : ι → γ → Prop) (s : Finset ι) (q : γ) := ∃ i ∈ s, E i q

def same (E : ι → γ → Prop) (s t : Finset ι) := ∀ q, seen E s q ↔ seen E t q

def repeats (E : ι → γ → Prop) (s t : Finset ι) :=
  ∀ q i j, i ∈ s → j ∈ s → i ≠ j → E i q → E j q → seen E t q

def single (E : ι → γ → Prop) (s : Finset ι) :=
  ∃ q, ∃ i ∈ s, E i q ∧ ∀ j ∈ s, E j q → j = i

section Join
variable [SemilatticeSup α] {f : ι → α}

def outside (f : ι → α) (i : ι) (z : α) := ¬f i ≤ z

theorem realize (f : ι → α) (hi : I.Nonempty) (z : α) :
    seen (outside f) I z ↔ ¬I.sup' hi f ≤ z := by
  simp only [Finset.sup'_le_iff,seen,outside]
  push Not
  rfl

theorem represent (f : ι → α) (hi : I.Nonempty) (hj : J.Nonempty) :
    I.sup' hi f = J.sup' hj f ↔ same (outside f) I J := by
  simp only [same,realize f hi,realize f hj,not_iff_not]
  exact ⟨fun h z => by rw [h],fun h => le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)⟩

theorem separate (f : ι → α) (hi : I.Nonempty) (hj : J.Nonempty)
    (test : α → γ → Prop) (faithful : ∀ a b, (∀ q, test a q ↔ test b q) → a = b)
    (join : ∀ a b q, test (a ⊔ b) q ↔ test a q ∨ test b q) :
    I.sup' hi f = J.sup' hj f ↔ same (fun i => test (f i)) I J := by
  have aux (s : Finset ι) (hs : s.Nonempty) (q : γ) :
      test (s.sup' hs f) q ↔ seen (fun i => test (f i)) s q := by
    classical
    induction hs using Finset.Nonempty.cons_induction with
    | singleton i => simp [seen]
    | cons i s hn hs ih =>
      rw [Finset.sup'_cons hs,join,ih]
      simp [seen]
  unfold same
  simp only [← aux I hi,← aux J hj]
  exact ⟨fun h q => by rw [h],faithful _ _⟩

end Join

section Support
variable {E : ι → γ → Prop}

theorem solitary [DecidableEq ι] (h : repeats E I J) {q : γ}
    (hi : seen E I q) (hj : ¬seen E J q) : single E (I ∪ J) := by
  obtain ⟨i,hi,he⟩ := hi
  refine ⟨q,i,Finset.mem_union_left _ hi,he,?_⟩
  intro j hm hf
  rcases Finset.mem_union.mp hm with hm|hm
  · exact by_contra fun hn => hj (h q j i hm hi hn hf he)
  · exact (hj ⟨j,hm,hf⟩).elim

theorem distinguish [DecidableEq ι] (hd : Disjoint I J) (h : repeats E I J)
    (h' : repeats E J I) : ¬same E I J ↔ single E (I ∪ J) := by
  constructor
  · intro hn
    by_contra hf
    exact hn fun q => ⟨fun hi => by_contra fun hj => hf (solitary h hi hj),
      fun hj => by_contra fun hi => hf (Finset.union_comm J I ▸ solitary h' hj hi)⟩
  · rintro ⟨q,i,hi,he,hu⟩ hs
    rcases Finset.mem_union.mp hi with hi|hi
    · obtain ⟨j,hj,hf⟩ := (hs q).mp ⟨i,hi,he⟩
      exact Finset.disjoint_left.mp hd hi ((hu j (Finset.mem_union_right _ hj) hf) ▸ hj)
    · obtain ⟨j,hj,hf⟩ := (hs q).mpr ⟨i,hi,he⟩
      exact Finset.disjoint_left.mp hd ((hu j (Finset.mem_union_left _ hj) hf) ▸ hj) hi

end Support
end Erdos677.SpectrumJoin
