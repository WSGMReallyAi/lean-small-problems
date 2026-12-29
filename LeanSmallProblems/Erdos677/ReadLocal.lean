module

public import LeanSmallProblems.Erdos677.ReadBase

/-!
# 从插值的单位向量和全部非本位系数恢复某个位置的独有因子
-/

@[expose] public section
namespace Erdos677.ReadLocal
open Finset ReadBase MirrorCost

def part (n t i : ℕ) := debt (t - i) (Nat.lcmUpto n)

variable {n t i j d : ℕ}

lemma select (hi : i ≤ n) (u : ℕ → ℤ) : read n i u = u i := by
  calc
    _ = ∑ j ∈ range (n+1), (if i = j then (1 : ℤ) else 0) * u j := by
      apply sum_congr rfl
      intro j hj
      rw [delta hi (Nat.le_of_lt_succ (mem_range.mp hj))]
    _ = u i := by simp [ite_mul,mem_range,hi]

lemma forward (hi : i ≤ n) (ht : n < t) (hd : d ∣ part n t i) (j : ℕ) :
    coeff n t j ≡ coeff n i j [ZMOD d] := by
  have hh (h) (hl : h ≤ n) : ((t.choose h : ℤ) ≡ i.choose h [ZMOD d]) := by
    have he := Packets.choose_shift i (dvd_refl (t-i)) hl
    rw [Nat.sub_add_cancel (by omega : i ≤ t)] at he
    rw [Int.modEq_iff_dvd] at he ⊢
    exact (Int.natCast_dvd_natCast.mpr hd).trans he
  unfold coeff
  apply Int.ModEq.sum
  intro h h'
  exact ((hh h (Nat.le_of_lt_succ (mem_range.mp h'))).mul_left _).mul_right _

theorem accept (hi : i ≤ n) (ht : n < t) (hd : d ∣ part n t i) (u : ℕ → ℤ) :
    read n t u ≡ u i [ZMOD d] := by
  have hh : read n t u ≡ read n i u [ZMOD d] :=
    Int.ModEq.sum fun j _ => (forward hi ht hd j).mul_right _
  rwa [select hi] at hh

theorem exact_iff (hn : 0 < n) (ht : n < t) (hi : i ≤ n) :
    (∀ u : ℕ → ℤ, read n t u ≡ u i [ZMOD d]) ↔ d ∣ part n t i := by
  refine ⟨fun h => ?_,fun hd => accept hi ht hd⟩
  apply (JetExact.shift_iff (x := i) hn).mp
  intro j _ hj
  have he := h (fun l => l.choose j)
  rw [moment t hj] at he
  rwa [Nat.sub_add_cancel (by omega : i ≤ t)]

lemma vanish (ht : n < t) (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j) :
    (part n t i : ℤ) ∣ coeff n t j := by
  have hh := forward hi ht (dvd_refl (part n t i)) j
  rw [delta hi hj,ite_eq_right hne] at hh
  exact Int.modEq_zero_iff_dvd.mp hh

theorem off_iff (hn : 0 < n) (ht : n < t) (hi : i ≤ n) :
    (∀ j ≤ n, i ≠ j → (d : ℤ) ∣ coeff n t j) ↔ d ∣ part n t i := by
  constructor
  · intro h
    apply (exact_iff hn ht hi).mp
    intro u
    apply Int.modEq_iff_dvd.mpr
    rw [show u i - read n t u =
        ∑ j ∈ range (n+1), coeff n t j * (u i - u j) by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,unit,one_mul,ReadBase.read]]
    apply dvd_sum
    intro j hj
    by_cases h' : i = j
    · simp [h']
    exact dvd_mul_of_dvd_left (h j (Nat.le_of_lt_succ (mem_range.mp hj)) h') _
  · intro h j hj he
    exact (Int.natCast_dvd_natCast.mpr h).trans (vanish ht hi hj he)

theorem recover (hn : 0 < n) (ht : n < t) (hi : i ≤ n) :
    ((range (n+1)).erase i).gcd (fun j => (coeff n t j).natAbs) = part n t i := by
  apply Nat.dvd_antisymm
  · apply (off_iff hn ht hi).mp
    intro j hj he
    exact Int.natCast_dvd.mpr (gcd_dvd (mem_erase.mpr ⟨he.symm,mem_range.mpr (by omega)⟩))
  · apply Finset.dvd_gcd
    intro j hj
    obtain ⟨he,hj'⟩ := mem_erase.mp hj
    exact Int.natCast_dvd.mp (vanish ht hi (Nat.le_of_lt_succ (mem_range.mp hj')) he.symm)

end Erdos677.ReadLocal
