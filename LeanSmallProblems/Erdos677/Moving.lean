module

public import LeanSmallProblems.Erdos677.Families

/-!
# Erdős 677 允许总整数随观测变化的紧性判据
-/

@[expose] public section
namespace Erdos677.Distribution
open Finset

variable {ι τ : Type*} {c : ι → ℕ} {w : τ → ι → ℕ} {b : τ → ℕ}

/-- 为所有读数选一组有限代表，其最小公倍数就是最小总量。 -/
theorem finite_basis {B : ℕ} (hb : 0 < B) (hd : ∀ a, b a ∣ B) :
    ∃ s : Finset τ, 0 < s.lcm b ∧ ∀ a, b a ∣ s.lcm b := by
  classical
  have hf : (Set.range b).Finite := B.divisors.finite_toSet.subset (by
    rintro _ ⟨a,rfl⟩
    exact Nat.mem_divisors.mpr ⟨hd a,hb.ne'⟩)
  let R := hf.toFinset
  have h (v : ↥R) : ∃ a, b a = v.val := hf.mem_toFinset.mp v.property
  choose f h using h
  let s := univ.image f
  refine ⟨s,Nat.pos_of_dvd_of_pos (lcm_dvd fun a _ ↦ hd a) hb,fun a ↦ ?_⟩
  let i : ↥R := ⟨b a,hf.mem_toFinset.mpr ⟨a,rfl⟩⟩
  exact (h i).symm.dvd.trans (dvd_lcm (mem_image_of_mem f (mem_univ i)))

/-- 若所有指定读数都整除较小总量，原来的位置选择可以截短。 -/
theorem shrink {N M : ℕ} (hn : 0 < N) (hm : 0 < M) (h : joint M c w b)
    (hd : N ∣ M) (hb : ∀ a, b a ∣ N) : joint N c w b := by
  refine (joint_iff hn).mpr ⟨hb,fun p hp ↦ ?_⟩
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hpm := Nat.mem_primeFactors.mpr ⟨hp',(Nat.dvd_of_mem_primeFactors hp).trans hd,hm.ne'⟩
  have hv := (Nat.factorization_le_iff_dvd hn.ne' hm.ne').mpr hd p
  have ht := pow_dvd_pow p hv
  obtain ⟨i,hi,he⟩ := ((joint_iff hm).mp h).2 p hpm
  exact ⟨i,ht.trans hi,restrict he ht⟩

/-- 有限批观测可用不同总量。候选总量恰好需要读数有共同正倍数。 -/
theorem moving [TopologicalSpace ι]
    (hk : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 0 < e → IsCompact {i | p ^ e ∣ c i})
    (hc : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 0 < e → ∀ a,
      IsClosed {i | (p ^ e).gcd (b a) = (p ^ e).gcd (w a i)}) :
    (∃ N, 0 < N ∧ joint N c w b) ↔
    (∃ B, 0 < B ∧ ∀ a, b a ∣ B) ∧
    ∀ s : Finset τ, ∃ M, 0 < M ∧ joint M c (fun a : ↥s ↦ w a.val) (fun a ↦ b a.val) := by
  classical
  constructor
  · rintro ⟨N,hn,h⟩
    refine ⟨⟨N,hn,((joint_iff hn).mp h).1⟩,fun s ↦ ⟨N,hn,?_⟩⟩
    obtain ⟨u,hu,he,hw⟩ := h
    exact ⟨u,hu,he,fun a ↦ hw a.val⟩
  rintro ⟨⟨B,hb,hd⟩,h⟩
  obtain ⟨s,hn,hs⟩ := finite_basis hb hd
  have hv (p) (hp : p ∈ (s.lcm b).primeFactors) :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
      (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨s.lcm b,hn,compact hn (fun p hp ↦ hk p (Nat.prime_of_mem_primeFactors hp) _ (hv p hp))
    (fun p hp ↦ hc p (Nat.prime_of_mem_primeFactors hp) _ (hv p hp)) ?_⟩
  intro t
  obtain ⟨M,hm,hj⟩ := h (s ∪ t)
  have hdiv : s.lcm b ∣ M :=
    lcm_dvd fun a ha ↦ ((joint_iff hm).mp hj).1 ⟨a,mem_union_left t ha⟩
  obtain ⟨u,hu,he,hw⟩ := shrink hn hm hj hdiv (fun a ↦ hs a.val)
  exact ⟨u,hu,he,fun a ↦ hw ⟨a.val,mem_union_right s a.property⟩⟩

/-- 同一素数在增长的总量下必须有同一个承载位置。指数为零时不限制位置。 -/
def slots (c : ι → ℕ) (w : τ → ι → ℕ) (b : τ → ℕ) (N p : ℕ) : Set ι :=
  {i | p ^ N.factorization p ∣ c i ∧ localTest b w i (p ^ N.factorization p)}

/-- 有向族允许总整数无界。每个素数只需在它出现的某一阶段有紧的候选集。 -/
theorem coherent [TopologicalSpace ι] {T : Type*} [Preorder T] [IsDirectedOrder T]
    {N : T → ℕ} {y : T → τ → ℕ} (hn : ∀ t, 0 < N t)
    (hd : ∀ t u, t ≤ u → N t ∣ N u)
    (hy : ∀ t u, t ≤ u → ∀ a, y t a = (N t).gcd (y u a))
    (hk : ∀ p, (∃ t, p ∈ (N t).primeFactors) →
      ∃ t, IsCompact (slots c w (y t) (N t) p))
    (hc : ∀ p, (∃ t, p ∈ (N t).primeFactors) →
      ∀ t, IsClosed (slots c w (y t) (N t) p))
    (hj : ∀ t, joint (N t) c w (y t)) :
    ∀ p, (∃ t, p ∈ (N t).primeFactors) → ∃ i, ∀ t, i ∈ slots c w (y t) (N t) p := by
  classical
  intro p hp
  obtain ⟨t₀,h₀⟩ := hp
  have pp := Nat.prime_of_mem_primeFactors h₀
  obtain ⟨t₁,ht⟩ := hk p ⟨t₀,h₀⟩
  let _ : Nonempty T := ⟨t₀⟩
  have down {t u} (htu : t ≤ u) : slots c w (y u) (N u) p ⊆ slots c w (y t) (N t) p := by
    have hq := pow_dvd_pow p ((Nat.factorization_le_iff_dvd (hn t).ne'
      (hn u).ne').mpr (hd t u htu) p)
    have hd' := (pp.pow_dvd_iff_le_factorization (hn t).ne').mpr
      (le_refl ((N t).factorization p))
    rintro i ⟨hi,he⟩
    refine ⟨hq.trans hi,fun a ↦ ?_⟩
    rw [hy t u htu a,← Nat.gcd_assoc,Nat.gcd_eq_left hd']
    exact restrict he hq a
  obtain ⟨i,_,hi⟩ := ht.inter_iInter_nonempty _ (hc p ⟨t₀,h₀⟩) (by
    intro s
    obtain ⟨u,hu⟩ := (insert t₀ (insert t₁ s)).exists_le
    have hpu := Nat.mem_primeFactors.mpr ⟨pp,(Nat.dvd_of_mem_primeFactors h₀).trans
      (hd t₀ u (hu _ (by simp))),(hn u).ne'⟩
    obtain ⟨i,hi⟩ := ((joint_iff (hn u)).mp (hj u)).2 p hpu
    exact ⟨i,down (hu _ (by simp)) hi,Set.mem_iInter₂.mpr fun t h ↦
      down (hu t (by simp [h])) hi⟩)
  exact ⟨i,Set.mem_iInter.mp hi⟩

end Erdos677.Distribution
