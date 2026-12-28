module

public import LeanSmallProblems.Erdos677.ContactDense

/-!
# 删点后成为森林的混合差分会遗漏四环

只考察差分观测本身。不假设整数表给出算术上同调数据，
也不把任意函数都当成可实现的欧拉示性数。
-/

@[expose] public section
namespace Erdos677.ForestRead
open Finset Packets

abbrev Vertex := ℕ ⊕ ℕ
abbrev Widths := Vertex → ℤ
abbrev Value := Widths → ℤ

def move (x : Widths) (v : Vertex) (t : ℤ) : Widths :=
  fun w => if w = v then x w + t else x w

def diff (t : Widths) : List Vertex → Value → Value
  | [], F => F
  | v :: S, F => fun x => diff t S F (move x v (t v)) - diff t S F x

def mono (A : Finset Vertex) (x : Widths) : ℤ := ∏ w ∈ A, x w

lemma move_comm (x : Widths) (u v : Vertex) (h t : ℤ) :
    move (move x u h) v t = move (move x v t) u h := by
  funext w
  unfold move
  split_ifs <;> omega

lemma skip {A : Finset Vertex} {v : Vertex} (hv : v ∉ A)
    (t : Widths) (S : List Vertex) (x : Widths) (h : ℤ) :
    diff t S (mono A) (move x v h) = diff t S (mono A) x := by
  induction S generalizing x with
  | nil =>
    exact prod_congr rfl fun w hw => ite_eq_right (show w ≠ v by
      intro he
      exact hv (he ▸ hw))
  | cons u S ih =>
    simp only [diff]
    rw [move_comm, ih, ih]

lemma invisible {S : List Vertex} {A : Finset Vertex} {v : Vertex}
    (hs : v ∈ S) (hv : v ∉ A) (t : Widths) (x : Widths) : diff t S (mono A) x = 0 := by
  induction S generalizing x with
  | nil => simp at hs
  | cons u S ih =>
    rcases List.mem_cons.mp hs with rfl|h
    · simp only [diff]
      rw [skip hv, sub_self]
    simp only [diff, ih h, sub_self]

lemma add (t : Widths) (S : List Vertex) (F G : Value) (x : Widths) :
    diff t S (F + G) x = diff t S F x + diff t S G x := by
  induction S generalizing x with
  | nil => rfl
  | cons u S ih =>
    simp only [diff, ih]
    ring

def outside (k : ℕ) : Finset Vertex :=
  ((Ioc 2 k).image Sum.inl) ∪ ((Ioc 2 k).image Sum.inr)

/-- 删成森林必须满足的较弱条件。非平凡矩形至少要删去一个顶点。 -/
def Breaks (m n k : ℕ) (S : List Vertex) :=
  ∀ i ∈ Ioc 0 k, ∀ h ∈ Ioc 0 k, i ≠ h → ∀ j ∈ Ioc 0 k, ∀ l ∈ Ioc 0 k, j ≠ l →
    1 < packet m n k (i, j) → 1 < packet m n k (i, l) →
    1 < packet m n k (h, j) → 1 < packet m n k (h, l) →
    Sum.inl i ∈ S ∨ Sum.inl h ∈ S ∨ Sum.inr j ∈ S ∨ Sum.inr l ∈ S

lemma misses {m n k : ℕ} {S : List Vertex} (hk : 2 ≤ k)
    (hu : ∀ z ∈ grid k, 1 < packet m n k z) (hs : Breaks m n k S)
    (t x : Widths) : diff t S (mono (outside k)) x = 0 := by
  have hi : 1 ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
  have hj : 2 ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
  rcases hs 1 hi 2 hj (by decide) 1 hi 2 hj (by decide)
      (hu _ (mem_product.mpr ⟨hi,hi⟩)) (hu _ (mem_product.mpr ⟨hi,hj⟩))
      (hu _ (mem_product.mpr ⟨hj,hi⟩)) (hu _ (mem_product.mpr ⟨hj,hj⟩)) with h|h|h|h
  all_goals exact invisible h (by simp [outside]) t x

theorem ambiguity {m n k : ℕ} (hk : 2 ≤ k) (hu : ∀ z ∈ grid k, 1 < packet m n k z)
    (F : Value) :
    F + mono (outside k) ≠ F ∧
    ∀ S, Breaks m n k S → ∀ t x, diff t S (F + mono (outside k)) x = diff t S F x := by
  constructor
  · intro he
    have h := congrFun he (fun _ => 1)
    simp [mono] at h
  intro S hs t x
  rw [add, misses hk hu hs, add_zero]

theorem high {k : ℕ} (hk : 2 ≤ k) :
    ∃ H : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → H < m →
      ∀ F : Value, ∃ G : Value, G ≠ F ∧
        ∀ S, Breaks m n k S → ∀ t x, diff t S G x = diff t S F x := by
  obtain ⟨H,hH⟩ := ContactDense.dense (show 0 < k by omega)
  exact ⟨H,fun m n hm he hh F => ⟨_,ambiguity hk (hH m n hm he hh).1 F⟩⟩

end Erdos677.ForestRead
