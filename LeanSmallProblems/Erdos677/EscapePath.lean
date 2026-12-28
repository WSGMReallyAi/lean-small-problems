module

public import LeanSmallProblems.Erdos677.EscapePair

/-!
# 只用一条素数幂链证明所有长度都分离

一步只挑一个已见的素数幂，推进到它在另一侧的首次命中位置。
允许停留以表达「至多 r 步」。贪心的终点最大，因此贪心首次越界也给出最短证书。
-/

@[expose] public section
namespace Erdos677.EscapePath
open EscapeClock Function Finset
variable {m n a b t s r : ℕ}

def jump (m n x y : ℕ) : Prop :=
  ∃ q, IsPrimePow q ∧ first m q ≤ x ∧ first n q = y

theorem jump_le (h : jump m n t b) : b ≤ waitFor m n t := by
  obtain ⟨q,hq,hi,rfl⟩ := h
  exact Finset.le_sup (f := first n) (mem_visible.mpr ⟨hq,(arrival hq).mp hi⟩)

theorem attain (h : t < waitFor m n t) : jump m n t (waitFor m n t) := by
  have hn : (visible m t).Nonempty := by
    by_contra hh
    simp [waitFor,not_nonempty_iff_eq_empty.mp hh] at h
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup _ hn (first n)
  obtain ⟨hp,hd⟩ := mem_visible.mp hq
  exact ⟨q,hp,(arrival hp).mpr hd,he.symm⟩

theorem rightmost (h : t < advance m n t) :
    jump m n t (advance m n t) ∨ jump n m t (advance m n t) := by
  have he : advance m n t = max (waitFor m n t) (waitFor n m t) := by
    unfold advance at *
    omega
  rw [he] at h ⊢
  rcases le_total (waitFor n m t) (waitFor m n t) with h₁|h₁
  · rw [max_eq_left h₁] at h ⊢
    exact .inl (attain h)
  · rw [max_eq_right h₁] at h ⊢
    exact .inr (attain h)

inductive Reaches (m n a : ℕ) : ℕ → ℕ → Prop
  | nil : Reaches m n a 0 a
  | hold {r x} : Reaches m n a r x → Reaches m n a (r+1) x
  | step {r x y} : Reaches m n a r x → x < y → (jump m n x y ∨ jump n m x y) →
      Reaches m n a (r+1) y

theorem optimal (h : Reaches m n a r b) : b ≤ (advance m n)^[r] a := by
  induction h with
  | nil => exact le_rfl
  | hold _ ih => rw [iterate_succ_apply']; exact ih.trans (extensive _ _ _)
  | @step r x y _ _ hj ih =>
    rw [iterate_succ_apply']
    apply le_trans _ (mono m n ih)
    rcases hj with hj|hj
    · exact (jump_le hj).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (jump_le hj).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem greedy (m n a r : ℕ) : Reaches m n a r ((advance m n)^[r] a) := by
  induction r with
  | zero => exact .nil
  | succ r ih =>
    rw [iterate_succ_apply']
    rcases (extensive m n ((advance m n)^[r] a)).eq_or_lt with h|h
    · rw [← h]; exact .hold ih
    · exact .step ih h (rightmost h)

theorem witness : s < (advance m n)^[r] a ↔ ∃ b, s < b ∧ Reaches m n a r b :=
  ⟨fun h => ⟨_,h,greedy _ _ _ _⟩,fun ⟨_,h,hr⟩ => h.trans_le (optimal hr)⟩

theorem separation (m n d : ℕ) :
    (∀ i, 0 < i → i ≤ d → lcmInterval m i ≠ lcmInterval n i) ↔
    ∃ b, d < b ∧ Reaches m n 1 d b := by
  rw [← EscapePair.criterion,witness]

theorem statement :
    StatementFC ↔ ∀ m n, n < m → ∃ b, m - n < b ∧ Reaches m n 1 (m - n) b := by
  simp only [EscapePair.statement,witness]

end Erdos677.EscapePath
