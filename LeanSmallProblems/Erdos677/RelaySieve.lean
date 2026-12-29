module

public import LeanSmallProblems.Erdos677.RelayFlank

/-!
# 一段短等差数列上的多项式避根

把所有可能的坏大素数压进非零整数 N。每个大素数只要能用一个
次数有界的非零多项式覆盖坏下标，便有与素数集合无关的充分条件。
-/

@[expose] public section
namespace Erdos677.RelaySieve
open Finset

variable {T R N p : ℕ}

theorem avoid (hn : 0 < N) (hs : N ^ R < (T + 1) ^ T) (bad : ℕ → Finset ℕ)
    (hb : ∀ p ∈ N.primeFactors, T < p → (bad p).card ≤ R) :
    ∃ i < T, ∀ p ∈ N.primeFactors, T < p → i ∉ bad p := by
  let S := N.primeFactors.filter (T < ·)
  have hN : (T + 1) ^ S.card ≤ N := calc
    _ = ∏ _p ∈ S, (T + 1) := by simp
    _ ≤ ∏ p ∈ S, p := prod_le_prod (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ N := Nat.le_of_dvd hn ((prod_dvd_prod_of_subset S N.primeFactors id
      (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd N))
  have hT : S.card * R < T := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (Nat.succ_pos T) h
    rw [pow_mul] at h'
    exact hs.not_ge (h'.trans (Nat.pow_le_pow_left hN _))
  have hu : (S.biUnion bad).card < (range T).card := calc
    _ ≤ ∑ p ∈ S, (bad p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ S, R := sum_le_sum fun p hp =>
      hb p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    _ = S.card * R := by simp
    _ < _ := by rwa [card_range]
  obtain ⟨i,hi,h⟩ := exists_mem_notMem_of_card_lt_card hu
  exact ⟨i,mem_range.mp hi,fun p hp ht hi => h (mem_biUnion.mpr
    ⟨p,mem_filter.mpr ⟨hp,ht⟩,hi⟩)⟩

theorem roots (hp : p.Prime) (ht : T < p) (I : Finset ℕ) (hi : I ⊆ range T)
    (g : Polynomial (ZMod p)) (hg : g ≠ 0)
    (hz : ∀ i ∈ I, g.eval (i : ZMod p) = 0) : I.card ≤ g.natDegree := by
  let : Fact p.Prime := ⟨hp⟩
  have hh (i : ℕ) (h : i ∈ I) : (i : ZMod p).val = i :=
    ZMod.val_natCast_of_lt ((mem_range.mp (hi h)).trans ht)
  have hj : Set.InjOn (fun i : ℕ => (i : ZMod p)) I := by
    intro i hi j hj he
    exact (hh i hi).symm.trans ((congrArg ZMod.val he).trans (hh j hj))
  rw [← card_image_iff.mpr hj]
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (Polynomial.mem_roots hg).mpr (hz i hi)

theorem polynomial (hn : 0 < N) (hs : N ^ R < (T + 1) ^ T) (bad : ℕ → ℕ → Prop)
    (h : ∀ p ∈ N.primeFactors, T < p → ∃ g : Polynomial (ZMod p),
      g ≠ 0 ∧ g.natDegree ≤ R ∧ ∀ i < T, bad p i → g.eval (i : ZMod p) = 0) :
    ∃ i < T, ∀ p ∈ N.primeFactors, T < p → ¬ bad p i := by
  classical
  let I (p : ℕ) := (range T).filter (bad p)
  have hb (p : ℕ) (hp : p ∈ N.primeFactors) (ht : T < p) : (I p).card ≤ R := by
    obtain ⟨g,hg,hd,hz⟩ := h p hp ht
    apply le_trans _ hd
    exact roots (Nat.prime_of_mem_primeFactors hp) ht (I p) (filter_subset _ _) g hg
      fun i hi => hz i (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2
  obtain ⟨i,hi,hy⟩ := avoid hn hs I hb
  exact ⟨i,hi,fun p hp ht hh => hy p hp ht (mem_filter.mpr ⟨mem_range.mpr hi,hh⟩)⟩

end Erdos677.RelaySieve
