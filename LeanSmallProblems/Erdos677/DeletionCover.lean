module

public import LeanSmallProblems.Erdos677.WindowCover
public import LeanSmallProblems.Erdos677.SignedDeletion

/-!
# 任意反向保留集族的整表检验

对反向中心的每个素因子，只要某个保留集的各项都避开该素因子，
该族的同阶检验就把整表归一化差限制在中心的相应幂次上。
特别地，可以选任意两个相邻位置分别作单项保留集。
-/

@[expose] public section
namespace Erdos677.DeletionCover
open Finset Period Alignment.Sieve SignedDeletion WindowCover

variable {ι : Type*} {S : ι → Finset ℕ} {m n k i j : ℕ}

abbrev probe (m n k : ℕ) (T : Finset ℕ) (j : ℕ) :=
  test (Ioc 0 k) T (fun t ↦ m + (k + 1 - t)) (fun t ↦ n + t)
    (coef n m k) (coef m n k) (m + n + k + 1) (-1) j

def covers (m n k : ℕ) (S : ι → Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m+n+k+1 → ∃ i, ∀ t ∈ S i, ¬ p ∣ n+t

theorem of_eq {T : Finset ℕ} (hs : T ⊆ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) (j : ℕ) : probe m n k T j := by
  apply valid hs _ (Or.inr rfl)
  · intro t ht
    rw [mem_Ioc] at ht
    rw [neg_one_mul]
    omega
  · rw [reverse_prod,Literature.consecutive]
    exact (exact_ratio m n k).mp he
  · intro t ht
    exact Nat.add_pos_right n (mem_Ioc.mp ht).1

theorem normalized_dvd (hs : ∀ i, S i ⊆ Ioc 0 k) (hc : covers m n k S)
    (ht : ∀ i, probe m n k (S i) j) :
    (m + n + k + 1) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k) := by
  let R := m + n + k + 1
  let X := fun t ↦ m + (k + 1 - t)
  let Y := fun t ↦ n + t
  let x := fun i ↦ ∏ t ∈ S i, X t
  let y := fun i ↦ ∏ t ∈ S i, Y t
  let a := fun i ↦ tail (Ioc 0 k) (S i) X (coef n m k)
  let b := fun i ↦ tail (Ioc 0 k) (S i) Y (coef m n k)
  have hx : ∀ i, x i * a i = weight m n k * gap m n k := by
    intro i
    unfold x a X
    rw [SignedDeletion.split (hs i),reverse_prod,weight_left]
  have hy : ∀ i, y i * b i = weight m n k * gap n m k := by
    intro i
    unfold y b Y
    rw [SignedDeletion.split (hs i),Literature.consecutive,weight_right]
  have hp : ∀ p : ℕ, p.Prime → p ∣ R → ∃ i, ¬ p ∣ x i ∧ ¬ p ∣ y i := by
    intro p hprime hd
    obtain ⟨i,hi⟩ := hc p hprime hd
    refine ⟨i,?_,?_⟩
    · apply hprime.coprime_iff_not_dvd.mp
      apply Nat.coprime_prod_right_iff.mpr
      intro t h
      apply hprime.coprime_iff_not_dvd.mpr
      intro he
      have := mem_Ioc.mp (hs i h)
      have hxy : R - X t = n+t := by unfold R X; omega
      exact hi t h (hxy ▸ Nat.dvd_sub hd he)
    · exact hprime.coprime_iff_not_dvd.mp
        (Nat.coprime_prod_right_iff.mpr (fun t h ↦ hprime.coprime_iff_not_dvd.mpr (hi t h)))
  apply (cover_iff (weight_pos m n k) (Auxiliary.gap_coprime m n k) hx hy hp).mp
  intro i
  have hq : R / R.gcd (y i) ∣ R / R.gcd ((S i).lcm Y) :=
    Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_gcd_of_dvd_right R
      (Finset.lcm_dvd_prod _ _))
  rw [← weight_left,← weight_right]
  exact (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hq _)).trans
    (reverse_strong (ht i) (hs i))

theorem family_iff (hk : 0 < k) (hs : ∀ i, S i ⊆ Ioc 0 k) (hc : covers m n k S)
    (hj : k ≤ j + 1) :
    (∀ i, probe m n k (S i) j) ↔ lcmInterval m k = lcmInterval n k :=
  ⟨fun h ↦ (large_iff hk hj).mp (normalized_dvd hs hc h),fun he i ↦ of_eq (hs i) he _⟩

theorem two_sets_iff {T U : Finset ℕ} (hk : 0 < k) (ht : T ⊆ Ioc 0 k) (hu : U ⊆ Ioc 0 k)
    (hc : ∀ p : ℕ, p.Prime → p ∣ m+n+k+1 →
      (∀ t ∈ T, ¬ p ∣ n+t) ∨ (∀ t ∈ U, ¬ p ∣ n+t))
    (hj : k ≤ j + 1) :
    probe m n k T j ∧ probe m n k U j ↔ lcmInterval m k = lcmInterval n k := by
  let S : Bool → Finset ℕ := fun i ↦ if i then U else T
  have hs : ∀ i, S i ⊆ Ioc 0 k := by
    rintro (_|_)
    · exact ht
    · exact hu
  have hp : covers m n k S := by
    intro p h₁ h₂
    rcases hc p h₁ h₂ with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  rw [← family_iff hk hs hp hj]
  refine ⟨?_,fun h ↦ ⟨h false,h true⟩⟩
  intro h i
  cases i
  · exact h.1
  · exact h.2

/-- 位置差与反向中心互素的任意两项已足够。 -/
theorem two_single_iff {i' : ℕ} (hi : 0 < i) (hlt : i < i') (hi' : i' ≤ k)
    (hc : (m + n + k + 1).Coprime (i' - i)) (hj : k ≤ j + 1) :
    probe m n k {i} j ∧ probe m n k {i'} j ↔ lcmInterval m k = lcmInterval n k := by
  refine two_sets_iff (by omega) (singleton_subset_iff.mpr (mem_Ioc.mpr (by omega)))
    (singleton_subset_iff.mpr (mem_Ioc.mpr (by omega))) ?_ hj
  intro p h₁ h₂
  simp only [mem_singleton, forall_eq]
  by_cases h : p ∣ n+i
  · right
    intro h'
    have hh : p ∣ i'-i := by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h' h
    exact (h₁.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left h₂ hc)) hh
  exact Or.inl h

theorem adjacent_iff (hi : 0 < i) (hi' : i + 1 ≤ k) (hj : k ≤ j + 1) :
    probe m n k {i} j ∧ probe m n k {i + 1} j ↔ lcmInterval m k = lcmInterval n k :=
  two_single_iff hi (Nat.lt_succ_self _) hi' (by simp) hj

end Erdos677.DeletionCover
