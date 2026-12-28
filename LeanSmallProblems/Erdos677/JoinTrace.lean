module

public import LeanSmallProblems.Erdos677.JoinMoments

/-!
# 任意索引和形状的标签读数

只计算一个有限标签集上的次数，其余标签允许无限，但要求在两边同时出现或同时缺席。
公共标签可以全部略去。比较的两个系统不必有相同的索引、标签或形状。
-/

@[expose] public section
namespace Erdos677.JoinTrace
open Finset SpectrumJoin JoinMoments

variable {ι κ α β : Type*}

noncomputable def hits (E : ι → α → Prop) (I : Finset ι) (q : α) : ℕ := by
  classical
  exact (I.filter fun i => E i q).card

structure Frame (E : ι → α → Prop) (I J : Finset ι) (s : Finset α) (r : ℕ) : Prop where
  away : ∀ q ∉ s, seen E I q ↔ seen E J q
  cap : bounded s (hits E I) (hits E J) r

noncomputable def read (E : ι → α → Prop) (I J : Finset ι) (s : Finset α) (j : ℕ) :=
  moment s (hits E I) (hits E J) j

variable {E : ι → α → Prop} {F : κ → β → Prop}
  {I J : Finset ι} {U V : Finset κ} {s : Finset α} {t : Finset β} {r : ℕ}

theorem positive {q : α} : hits E I q ≠ 0 ↔ seen E I q := by
  classical
  rw [← Nat.pos_iff_ne_zero,hits,Finset.card_pos]
  simp only [Finset.Nonempty,mem_filter,seen]

theorem compare (h : Frame E I J s r) :
    same E I J ↔ agrees s (hits E I) (hits E J) := by
  constructor
  · intro hs q _
    apply not_iff_not.mp
    exact positive.trans ((hs q).trans positive.symm)
  · intro ha q
    by_cases hq : q ∈ s
    · exact positive.symm.trans ((not_congr (ha q hq)).trans positive)
    exact h.away q hq

theorem transfer (hi : Frame E I J s r) (hu : Frame F U V t r)
    (h : ∀ j ≤ r, read E I J s j = read F U V t j) :
    same E I J ↔ same F U V := by
  rw [compare hi,compare hu]
  exact sufficient hi.cap hu.cap h

theorem simple (hi : Frame E I J s 1) :
    same E I J ↔ read E I J s 0 = read E I J s 1 := by
  rw [compare hi,← missing_iff,first_order hi.cap,sub_eq_zero]
  rfl

theorem preserve {σ : Type*} {L : σ → Finset ι} {R : σ → Finset ι}
    {L' : σ → Finset κ} {R' : σ → Finset κ} {S : σ → Finset α} {T : σ → Finset β}
    {order : σ → ℕ}
    (h₁ : ∀ z, Frame E (L z) (R z) (S z) (order z))
    (h₂ : ∀ z, Frame F (L' z) (R' z) (T z) (order z))
    (h₃ : ∀ z j, j ≤ order z → read E (L z) (R z) (S z) j = read F (L' z) (R' z) (T z) j) :
    (∀ z, ¬same E (L z) (R z)) ↔ ∀ z, ¬same F (L' z) (R' z) :=
  forall_congr' fun z => not_congr (transfer (h₁ z) (h₂ z) (h₃ z))

end Erdos677.JoinTrace
