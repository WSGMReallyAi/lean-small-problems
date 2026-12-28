module

public import LeanSmallProblems.Erdos677.StopPath

/-!
# 所有长度共用的最小幸存间距

任一包含某个 k ≥ 4 的长度集都可以使用。每步检验都有实现。
若最小间距有界，最终它就等于最小真实碰撞间距，否则它趋于无穷。
-/

@[expose] public section
namespace Erdos677.StopGap
open StopPath EscapeTerminal

variable {I : Set ℕ} {d D k m n r s : ℕ}

def available (I : Set ℕ) := ∃ k ∈ I, 4 ≤ k

def possible (I : Set ℕ) (r d : ℕ) :=
  ∃ k ∈ I, ∃ m n, stage m n k r ∧ m - n = d

def collision (I : Set ℕ) (d : ℕ) :=
  ∃ k ∈ I, ∃ m n, 2 ≤ k ∧ n + k ≤ m ∧ lcmInterval m k = lcmInterval n k ∧ m - n = d

lemma exists_gap (hI : available I) (r : ℕ) : ∃ d, possible I r d := by
  obtain ⟨k,hi,hk⟩ := hI
  obtain ⟨m,n,_,_,_,_,h,_⟩ := strict_later hk r 0
  exact ⟨m - n,k,hi,m,n,h,rfl⟩

open Classical in
noncomputable def first (hI : available I) (r : ℕ) := Nat.find (exists_gap hI r)

lemma attained (hI : available I) (r : ℕ) : possible I r (first hI r) := by
  classical
  exact Nat.find_spec (exists_gap hI r)

lemma least (hI : available I) (h : possible I r d) : first hI r ≤ d := by
  classical
  exact Nat.find_min' (exists_gap hI r) h

theorem mono (hI : available I) : Monotone (first hI) := by
  intro r s hrs
  obtain ⟨k,hi,m,n,h,hd⟩ := attained hI s
  exact least hI ⟨k,hi,m,n,StopPath.mono hrs h,hd⟩

lemma upper (hI : available I) (h : collision I d) (r : ℕ) : first hI r ≤ d := by
  obtain ⟨k,hi,m,n,hk,hm,he,hd⟩ := h
  exact least hI ⟨k,hi,m,n,StopPath.real hk hm he r,hd⟩

theorem stable (hI : available I) (hr : cap D < r) (hd : first hI r ≤ D) :
    collision I (first hI r) ∧ (∀ d, collision I d → first hI r ≤ d) ∧
      ∀ s, r ≤ s → first hI s = first hI r := by
  obtain ⟨k,hi,m,n,h,he⟩ := attained hI r
  obtain ⟨hk,hm,hc⟩ := (exact_at (he.le.trans hd) hr).mp h
  have hx : collision I (first hI r) := ⟨k,hi,m,n,hk,hm,hc,he⟩
  exact ⟨hx,fun _ ht => upper hI ht r,
    fun s hs => le_antisymm (upper hI hx s) (mono hI hs)⟩

theorem test (hI : available I) (hr : cap D < r) :
    first hI r ≤ D ↔ ∃ d ≤ D, collision I d :=
  ⟨fun hd => ⟨_,hd,(stable hI hr hd).1⟩,fun ⟨_,hd,h⟩ => (upper hI h r).trans hd⟩

/-- 此量化不要求预先给定任何长度上限。 -/
theorem diverges (hI : available I) :
    (∀ d, ¬collision I d) ↔ ∀ D, ∃ r, ∀ s, r ≤ s → D < first hI s := by
  constructor
  · intro h D
    exact ⟨cap D + 1,fun s hs =>
      lt_of_not_ge fun hd => h _ (stable hI (show cap D < s from hs) hd).1⟩
  intro h d hx
  obtain ⟨r,hr⟩ := h d
  exact (hr r le_rfl).not_ge (upper hI hx r)

theorem alternatives (hI : available I) :
    (∃ d r, collision I d ∧ ∀ s, r ≤ s → first hI s = d) ∨
    (∀ D, ∃ r, ∀ s, r ≤ s → D < first hI s) := by
  by_cases h : ∀ d, ¬collision I d
  · exact Or.inr ((diverges hI).mp h)
  push Not at h
  obtain ⟨d,hd⟩ := h
  obtain ⟨hc,_,hs⟩ := stable hI (Nat.lt_succ_self (cap d)) (upper hI hd _)
  exact Or.inl ⟨_,_,hc,hs⟩

theorem all : available Set.univ := ⟨4,Set.mem_univ _,le_rfl⟩

theorem statement :
    StatementFC ↔ ∀ D, ∃ r, ∀ s, r ≤ s → D < first all s := by
  rw [← diverges]
  constructor
  · rintro h _ ⟨k,_,m,n,hk,hm,he,_⟩
    exact h m n k (by omega) hm he
  intro h m n k hk hm he
  by_cases hl : 2 ≤ k
  · exact h (m - n) ⟨k,Set.mem_univ _,m,n,hl,hm,he,rfl⟩
  have : k = 1 := by omega
  subst k
  exact erdos_677_k_one m n hm he

theorem four : available {4} := ⟨4,rfl,le_rfl⟩

/-- 已知无解的长度四，集合在任何有限步都非空，最小间距却趋于无穷。 -/
theorem control :
    (∀ r, ∃ m n, stage m n 4 r) ∧ (∀ m n, ¬∀ r, stage m n 4 r) ∧
    ∀ D, ∃ r, ∀ s, r ≤ s → D < first four s := by
  refine ⟨fun r => ?_,fun m n h => ?_,(diverges four).mp ?_⟩
  · obtain ⟨m,n,_,_,_,_,h,_⟩ := strict_later (le_refl 4) r 0
    exact ⟨m,n,h⟩
  · obtain ⟨_,hm,he⟩ := intersection.mp h
    exact erdos_677_k_four m n hm he
  rintro _ ⟨k,hk,m,n,_,hm,he,_⟩
  change k = 4 at hk
  subst k
  exact erdos_677_k_four m n hm he

end Erdos677.StopGap
