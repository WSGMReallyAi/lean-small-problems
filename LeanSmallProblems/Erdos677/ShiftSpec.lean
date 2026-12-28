module

public import LeanSmallProblems.Erdos677.ShiftEven
public import LeanSmallProblems.Erdos677.ShiftSharp
public import LeanSmallProblems.Erdos677.ShiftMirror

/-!
# 固定间距、全部损耗指数及任意有限批镜像检验的联合像

即使要求损耗指数在所有素数上同时指定，也只须在有限个素数处选参。
镜像条件在事先指定的有限素数集上检查全部位置及全部幂层。
-/

@[expose] public section
namespace Erdos677.ShiftSpec
open Finset ShiftRatio ShiftPeak MirrorCost

variable {k d p : ℕ} {s : Finset ℕ} {z : ℤ}

def permitted (k d p : ℕ) (z : ℤ) :=
  if p = 2 then ShiftEven.allowed k d z else |z| ≤ limit k d p

theorem local_iff (hk : 0 < k) (hp : p.Prime) :
    (∃ n, amount n k d p = z ∧ agree n k d p) ↔ permitted k d p z := by
  rw [permitted]
  split
  · subst p
    exact ShiftEven.compatible hk
  · rename_i h
    exact compatible hp (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h)) hk

theorem finite (hk : 0 < k) (hs : ∀ p ∈ s, Nat.Prime p) (w : ℕ → ℤ) (H : ℕ) :
    (∃ n, H ≤ n ∧ ∀ p ∈ s, amount n k d p = w p ∧ agree n k d p) ↔
    ∀ p ∈ s, permitted k d p (w p) := by
  refine ⟨fun ⟨n,_,h⟩ p hp => (local_iff hk (hs p hp)).mp ⟨n,h p hp⟩,fun hw => ?_⟩
  apply ShiftGlue.lift hs
  intro p hp
  obtain ⟨n,hn,he⟩ := (local_iff hk (hs p hp)).mpr (hw p hp)
  obtain ⟨a,ha⟩ := ShiftGlue.box (hs p hp) hk n he
  exact ⟨n,a,fun m hm => ⟨(ha m hm).2.trans hn,(ha m hm).1⟩⟩

theorem outside (hk : 0 < k) (hd : k ≤ d) (hp : p.Prime)
    (h : p ∉ (allowance k d).primeFactors) (n : ℕ) : amount n k d p = 0 := by
  have hv : ¬p ∣ allowance k d := fun he =>
    h (Nat.mem_primeFactors.mpr ⟨hp,he,(positive _ _).ne'⟩)
  have hh := ShiftSharp.abs_bound hp hk (hk.trans_le hd) n
  simpa [Nat.factorization_eq_zero_of_not_dvd hv] using hh

theorem all (hk : 0 < k) (hd : k ≤ d) (hs : ∀ p ∈ s, Nat.Prime p)
    (hs' : (allowance k d).primeFactors ⊆ s) (w : ℕ → ℤ) (H : ℕ) :
    (∃ n, H ≤ n ∧ (∀ p, Nat.Prime p → amount n k d p = w p) ∧
      ∀ p ∈ s, ∀ i ∈ Icc 1 k, ¬p ∣ cost (n + d) n k i) ↔
    (∀ p ∈ s, permitted k d p (w p)) ∧ (∀ p, Nat.Prime p → p ∉ s → w p = 0) := by
  constructor
  · rintro ⟨n,hn,hv,hr⟩
    exact ⟨fun p hp => (local_iff hk (hs p hp)).mp
      ⟨n,hv p (hs p hp),(ShiftMirror.rows hd (hs p hp)).mp (hr p hp)⟩,
      fun p hp ht => (hv p hp).symm.trans (outside hk hd hp (fun h => ht (hs' h)) n)⟩
  · rintro ⟨h₁,h₂⟩
    obtain ⟨n,hn,h⟩ := (finite hk hs w H).mpr h₁
    refine ⟨n,hn,?_,fun p hp => (ShiftMirror.rows hd (hs p hp)).mpr (h p hp).2⟩
    intro p hp
    by_cases ht : p ∈ s
    · exact (h p ht).1
    · exact (outside hk hd hp (fun h => ht (hs' h)) n).trans (h₂ p hp ht).symm

end Erdos677.ShiftSpec
