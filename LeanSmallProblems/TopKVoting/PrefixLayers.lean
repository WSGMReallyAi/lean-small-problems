module

public import LeanSmallProblems.TopKVoting.CopyBound

/-! # Ordered families of overlapping subsets of the electorate

A layer name a is reported on a subset of voters. Charge it for every name s
that could come after it on any of these ballots. The charge and the measure
of that subset must fit in one unit. The resulting radius vectors use 0,1,2.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.PrefixLayers
open CopyBound ReportFraction

open scoped Classical in
structure System (A V : Type) [Fintype A] [Fintype V] (c ε : ℝ) where
  p : A → ℝ
  w : V → ℝ
  active : V → A → Prop
  charge : A → A → Prop
  rank : A → ℕ
  last : ℕ
  early : ∀ a, rank a < last
  w0 : ∀ i, 0 ≤ w i
  p0 : ∀ s, 0 ≤ p s
  w1 : ∑ i, w i = 1
  p1 : ∑ s, p s = 1
  small : ∀ s, p s ≤ ε
  self : ∀ s, charge s s
  after : ∀ i a s, active i a → active i s → rank a ≤ rank s → charge a s
  reward : ∀ i, 1 - c ≤ ∑ s, p s * (if active i s then 1 else 0)
  budget : ∀ a, (∑ i, w i * (if active i a then 1 else 0)) +
    (∑ s, p s * (if charge a s then 1 else 0)) ≤ 1

variable {A V : Type} [Fintype A] [Fintype V] {c ε y : ℝ} {N : ℕ}

namespace System

variable (G : System A V c ε) (k : ℕ)

open scoped Classical in
def priority (i : V) : A ⊕ Fin k → ℕ
  | .inl a => if G.active i a then G.rank a else G.last + 1
  | .inr _ => G.last

open scoped Classical in
def x (s : A) : A ⊕ Fin k → ℝ
  | .inl a => 2 - (if G.charge a s then 1 else 0) - (if s = a then 1 else 0)
  | .inr _ => 2

open scoped Classical in
def I (i : V) (s : A) : ℝ := 2 - (if G.active i s then 1 else 0)

lemma box (s : A) (a : A ⊕ Fin k) : 0 ≤ G.x k s a ∧ G.x k s a ≤ 2 := by
  cases a with
  | inl a => simp only [x]; split_ifs <;> norm_num
  | inr a => norm_num [x]

lemma drop (i : V) (s : A) (a b : A ⊕ Fin k)
    (ha : G.priority k i a ≤ G.last) (hb : G.priority k i a ≤ G.priority k i b) :
    G.x k s a - G.x k s b ≤ G.I i s := by
  have hx := G.box k s a
  have hy := G.box k s b
  by_cases hs : G.active i s
  · rw [I,ite_eq_left hs]
    by_cases h : b = .inl s
    · subst b
      rw [priority,ite_eq_left hs] at hb
      cases a with
      | inl a =>
        rw [priority] at hb ha
        split at ha
        next hia =>
          rw [ite_eq_left hia] at hb
          have he := G.after i a s hia hs hb
          have hx' : G.x k s (.inl a) ≤ 1 := by rw [x,ite_eq_left he]; split <;> norm_num
          linarith
        omega
      | inr _ => exact ((G.early s).not_ge hb).elim
    have ho : 1 ≤ G.x k s b := by
      cases b with
      | inl b =>
        have hne : s ≠ b := fun he => h (by rw [he])
        rw [x,ite_eq_right hne]
        split <;> norm_num
      | inr _ => norm_num [x]
    linarith
  rw [I,ite_eq_right hs]
  linarith

open scoped Classical in
def pattern : Pattern (A ⊕ Fin k) V A c ε where
  key := G.priority k
  last := G.last
  w := G.w
  p := G.p
  x := G.x k
  I := G.I
  w0 := G.w0
  p0 := G.p0
  w1 := G.w1
  p1 := G.p1
  zero := fun s => ⟨.inl s, by norm_num [x,G.self]⟩
  box := G.box k
  I1 := fun i s => by rw [I]; split <;> norm_num
  drop := G.drop k
  row := by
    intro i
    simp only [I,mul_sub,sum_sub_distrib,← sum_mul,G.p1]
    linarith [G.reward i]
  col := by
    have he : 0 ≤ ε := by
      by_contra! hn
      have hu := sum_nonpos (s := univ) fun s _ => (G.small s).trans hn.le
      linarith [G.p1]
    rintro (a|a)
    · have ht (i : V) : G.priority k i (.inl a) ≤ G.last ↔ G.active i a := by
        by_cases hi : G.active i a <;> simp [priority,hi,(G.early a).le]
      simp only [ht,x,mul_sub,sum_sub_distrib,← sum_mul,G.p1,mul_ite,mul_one,mul_zero,
        sum_ite_eq',mem_univ,ite_true]
      have hb := G.budget a
      simp only [mul_ite,mul_one,mul_zero] at hb
      linarith [G.small a]
    · simp only [priority,le_refl,ite_true,mul_one,x,← sum_mul,G.w1,G.p1]
      linarith

theorem envelope (G : System A V c ε) (hN : 1 ≤ N) (hc : 0 ≤ c) (hy : y * N < 1) :
    1 + 2 * (((N : ℝ) ^ 2 - N * ε - c) / (N * (N + c))) ≤ F (1-y) :=
  Pattern.envelope (A := A) (S := A) (V := V) hN hc hy
    fun k => ⟨G.pattern k,fun _ _ => le_rfl⟩

end System

end TopKVoting.PrefixLayers
