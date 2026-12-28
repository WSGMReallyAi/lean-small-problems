module

public import LeanSmallProblems.Erdos677.PascalPack

/-!
# 共同部分可以精确固定到所有素数

给定 G 和任意一个合法值序列。逐步避开以前各段新增的全部素因子。
所有不同段的最小公倍数两两恰以 G 为最大公因数。
-/

@[expose] public section
namespace Erdos677.PascalShare
open Finset PascalPeak PascalPack

variable {r G W h i j : ℕ} {s : Finset ℕ}

theorem factors (hg : 0 < G) (hw : 0 < W) (hd : G ∣ W)
    {n : ℕ} (hm : matchOn r G W.primeFactors n) :
    G ∣ lcmInterval n (r + 1) ∧ (lcmInterval n (r + 1)).gcd W = G := by
  have hM := (lcmInterval_pos n (r + 1)).ne'
  have hh := (Nat.factorization_prime_le_iff_dvd hg.ne' hw.ne').mpr hd
  constructor
  · rw [← Nat.factorization_prime_le_iff_dvd hg.ne' hM]
    intro p hp
    by_cases hw' : p ∣ W
    · exact (hm p (Nat.mem_primeFactors.mpr ⟨hp,hw',hw.ne'⟩)).symm.le
    · rw [Nat.factorization_eq_zero_of_not_dvd (fun h' => hw' (h'.trans hd))]
      exact Nat.zero_le _
  · apply Nat.eq_of_factorization_eq (Nat.gcd_pos_of_pos_right _ hw).ne' hg.ne'
    intro p
    rw [Nat.factorization_gcd hM hw.ne', Finsupp.inf_apply]
    by_cases hp : p ∈ W.primeFactors
    · rw [hm p hp,inf_eq_left.mpr (hh p (Nat.prime_of_mem_primeFactors hp))]
    · have hz : W.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases h' : Nat.Prime p
        · exact Or.inr (Or.inl fun h => hp (Nat.mem_primeFactors.mpr ⟨h',h,hw.ne'⟩))
        exact Or.inl h'
      have hz' : G.factorization p = 0 := by
        by_cases h' : Nat.Prime p
        · exact Nat.eq_zero_of_le_zero ((hh p h').trans hz.le)
        exact Nat.factorization_eq_zero_of_not_prime _ h'
      simp [hz,hz']

theorem attach (hg : 0 < G) (hk : Nat.lcmUpto (r + 1) ∣ G) (hh : h ∈ labels r G)
    (hs : ∀ p ∈ s, Nat.Prime p) (hw : 0 < W) (hd : G ∣ W) (H : ℕ) :
    ∃ n, H ≤ n ∧ top n r = h ∧ matchOn r G s n ∧ matchOn r G G.primeFactors n ∧
      G ∣ lcmInterval n (r + 1) ∧ (lcmInterval n (r + 1)).gcd W = G := by
  let t := (budget r).primeFactors ∪ (s ∪ W.primeFactors)
  have ht : ∀ p ∈ t, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with h₁|h₁
    · exact Nat.prime_of_mem_primeFactors h₁
    rcases mem_union.mp h₁ with h₂|h₂
    · exact hs p h₂
    exact Nat.prime_of_mem_primeFactors h₂
  obtain ⟨n,hn,_,hm,he⟩ := (exact_range hg hk ht (s := t) (fun _ hx => mem_union_left _ hx) H).mp hh
  have hW : matchOn r G W.primeFactors n :=
    fun p hp => hm p (mem_union_right _ (mem_union_right _ hp))
  exact ⟨n,hn,he,fun p hp => hm p (mem_union_right _ (mem_union_left _ hp)),
    fun p hp => hW p (Nat.primeFactors_mono hd hw.ne' hp),factors hg hw hd hW⟩

theorem between {x y : ℕ} (hx : G ∣ x) (hy : G ∣ y) (h : x.gcd W = G) (hd : y ∣ W) :
    x.gcd y = G := by
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd hx hy)
  exact (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right x y).trans hd)).trans h.dvd

/-- 下界可随序号改变。每次都在前一个窗口以外，且严格超过 G。 -/
theorem stream (hg : 0 < G) (hk : Nat.lcmUpto (r + 1) ∣ G) (hs : ∀ p ∈ s, Nat.Prime p)
    (c : ℕ → ℕ) (hc : ∀ i, c i ∈ labels r G) (H : ℕ → ℕ) :
    ∃ a : ℕ → ℕ, (∀ i, H i ≤ a i ∧ a i + (r + 1) ≤ a (i + 1) ∧
      top (a i) r = c i ∧ matchOn r G s (a i) ∧ matchOn r G G.primeFactors (a i) ∧
      G ∣ lcmInterval (a i) (r + 1) ∧ G < lcmInterval (a i) (r + 1)) ∧
      (∀ i j, i < j → (lcmInterval (a i) (r + 1)).gcd (lcmInterval (a j) (r + 1)) = G) := by
  let State := ℕ × {w : ℕ // 0 < w ∧ G ∣ w}
  have chooseNext (i : ℕ) (z : State) := attach hg hk (hc i) hs z.2.property.1
    z.2.property.2 (H i + z.1 + G)
  choose pick hp using chooseNext
  let next (i : ℕ) (z : State) : State :=
    (pick i z + (r + 1), ⟨z.2.val * lcmInterval (pick i z) (r + 1),
      Nat.mul_pos z.2.property.1 (lcmInterval_pos _ _),dvd_mul_of_dvd_left z.2.property.2 _⟩)
  let z : ℕ → State := Nat.rec (motive := fun _ => State) (0,⟨G,hg,dvd_rfl⟩) next
  let a (i : ℕ) := pick i (z i)
  let M (i : ℕ) := lcmInterval (a i) (r + 1)
  let w (i : ℕ) := (z i).2.val
  have step (i : ℕ) : w (i + 1) = w i * M i := rfl
  have div (i j : ℕ) (h : i < j) : M i ∣ w j := by
    induction j, h using Nat.le_induction with
    | base => rw [step]; exact dvd_mul_left _ _
    | succ j _ ih => rw [step]; exact dvd_mul_of_dvd_left ih _
  refine ⟨a,fun i => ?_,fun i j hij => ?_⟩
  · obtain ⟨hl,he,h₁,h₂,h₃,_⟩ := hp i (z i)
    have h₄ : a i + 1 ≤ M i :=
      Nat.le_of_dvd (lcmInterval_pos _ _) (dvd_lcmInterval (by omega) (by omega))
    have h₅ := (hp (i + 1) (z (i + 1))).1
    change H (i + 1) + (a i + (r + 1)) + G ≤ a (i + 1) at h₅
    change H i + (z i).1 + G ≤ a i at hl
    refine ⟨by omega,by omega,he,h₁,h₂,h₃,?_⟩
    change G < M i
    omega
  · rw [Nat.gcd_comm]
    exact between (hp j (z j)).2.2.2.2.1 (hp i (z i)).2.2.2.2.1
      (hp j (z j)).2.2.2.2.2 (div i j hij)

end Erdos677.PascalShare
