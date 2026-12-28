module

public import LeanSmallProblems.Erdos677.PacketScales
public import LeanSmallProblems.Erdos677.DirectionSieve

/-!
# Erdős 677 平行线束的对数上界

每个素数选择一次最高幂的命中位置。任意连续一束线只需付一次二项式系数。
由上水平集传到非负权重，误差只依赖权重最大值。见 notes/erdos677-translates.md。
-/

@[expose] public section
namespace Erdos677.ProjectionCap
open Finset Packets Real
noncomputable section

variable {m n k a b B D N : ℕ}

def atom (N p : ℕ) := p ^ N.factorization p

def wt (N p : ℕ) : ℝ := log (atom N p)

def height (B k : ℕ) : ℝ := log (B / (k : ℝ)) + 2

theorem wt_nonneg (N : ℕ) {p : ℕ} (hp : p ∈ N.primeFactors) : 0 ≤ wt N p := by
  apply log_nonneg
  exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem total (hN : 0 < N) : ∑ p ∈ N.primeFactors, wt N p = log N := by
  have he : (N : ℝ) = ∏ p ∈ N.primeFactors, (atom N p : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hN.ne'
  rw [he, Real.log_prod]
  · rfl
  · intro p hp
    exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hp).pos (N.factorization p)).ne'

theorem hit (hd : N ∣ lcmInterval m k) {p : ℕ} (hp : p ∈ N.primeFactors) :
    ∃ y ∈ Ioc m (m+k), atom N p ∣ y := by
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp hp
  exact exists_pow_dvd_of_pow_dvd_lcmInterval h₁ (h₁.factorization_pos_of_dvd h₃ h₂)
    (((h₁.pow_dvd_iff_le_factorization h₃).mpr le_rfl).trans hd)

theorem height_nonneg (hk : 0 < k) (hB : k ≤ B) : 0 ≤ height B k := by
  have h := log_nonneg ((one_le_div (by positivity : (0:ℝ) < k)).mpr
    (show (k:ℝ) ≤ B by exact_mod_cast hB))
  unfold height
  linarith

theorem choose_log (hk : 0 < k) (hB : 0 < B) (ha : a ≤ b) (hb : b ≤ D * B) :
    log (b.choose a) ≤ a * log (B / (k : ℝ)) + D * (k : ℝ) := by
  have hp := Nat.choose_pos ha
  have hc : 0 < (k : ℝ) / B := by positivity
  have h : ((k : ℝ) / B)^a * b.choose a ≤ exp (D * (k : ℝ)) := by
    calc
      _ = ((k : ℝ) / B)^a * (1 : ℝ)^(b-a) * b.choose a := by simp
      _ ≤ ((k : ℝ) / B + 1)^b := by
        rw [add_pow]
        exact single_le_sum (f := fun i ↦ ((k : ℝ) / B)^i * 1^(b-i) * b.choose i)
          (fun _ _ ↦ by positivity) (mem_range.mpr (Nat.lt_succ_of_le ha))
      _ ≤ (exp ((k : ℝ) / B))^b := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
      _ ≤ _ := by
        rw [← exp_natCast_mul, exp_le_exp, ← mul_div_assoc, div_le_iff₀ (by positivity)]
        have h' : (b : ℝ) ≤ D * (B : ℝ) := by exact_mod_cast hb
        nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) k)]
  have h' := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_pow, log_div (by positivity) (by positivity),
    log_exp] at h'
  rw [log_div (by positivity) (by positivity)]
  linarith

theorem bundle (hk : 0 < k) (hB : 0 < B) (ha : a ≤ b) (hb : b ≤ D * B)
    {S : Finset ℕ} (hs : S ⊆ N.primeFactors)
    (hl : ∀ p ∈ S, ∃ y ∈ Ioc a b, atom N p ∣ y) :
    ∑ p ∈ S, wt N p ≤ (b-a : ℕ) * height B k + D * (k : ℝ) := by
  have hd : (∏ p ∈ S, atom N p) ∣ Nat.lcmUpto (b-a) * b.choose (b-a) := by
    have h := Alignment.Sieve.interval_dvd a (b-a)
    rw [Nat.add_sub_of_le ha] at h
    refine dvd_trans ?_ h
    apply prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes
        (Nat.prime_of_mem_primeFactors (hs hp))
        (Nat.prime_of_mem_primeFactors (hs hq))).mpr hne).pow _ _)
    · intro p hp
      obtain ⟨y,hy,hpy⟩ := hl p hp
      obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
      exact hpy.trans (dvd_lcmInterval hy₁ (show y ≤ a + (b-a) by omega))
  have ht : ∀ p ∈ S, 0 < (atom N p : ℝ) := fun p hp ↦ by
    exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors (hs hp)).pos (N.factorization p)
  have hl' := Nat.le_of_dvd
    (Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.choose_pos (Nat.sub_le b a))) hd
  have he : (∏ p ∈ S, (atom N p : ℝ)) ≤ (4:ℝ)^(b-a) * b.choose (b-a) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hl'.trans (Nat.mul_le_mul_right _ (lcmUpto_le_four_pow _))
  have hf := log_le_log (prod_pos ht) he
  have hp := Nat.choose_pos (Nat.sub_le b a)
  rw [Real.log_prod (fun p h ↦ (ht p h).ne'), log_mul (by positivity) (by positivity),
    log_pow, show (4:ℝ) = 2^2 by norm_num, log_pow] at hf
  unfold wt height
  push_cast at hf
  linarith [choose_log hk hB (Nat.sub_le b a) hb, mul_le_mul_of_nonneg_left
    (show log 2 ≤ 1 by linarith [log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) (b-a))]

/-- 有限层积分，允许带符号的偏差。 -/
theorem layer {ι : Type*} (s : Finset ι) (u : ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (f : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ M)
    (hl : ∀ r : ℝ, 0 < r → ∑ i ∈ s with r ≤ f i, u i ≤ C) :
    ∑ i ∈ s, f i * u i ≤ M*C := by
  classical
  induction s using Finset.strongInductionOn generalizing M f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · simpa [h] using mul_nonneg hM hc
    obtain ⟨i, hi, hm⟩ := exists_min_image s f h
    let t := s.filter (fun j ↦ f i < f j)
    have ht : t ⊂ s := ⟨filter_subset _ _, fun h' ↦ (lt_irrefl (f i)) (mem_filter.mp (h' hi)).2⟩
    have hh := ih t ht (fun j ↦ f j - f i) (sub_nonneg.mpr (hf i hi).2)
      (fun j hj ↦ ⟨sub_nonneg.mpr (mem_filter.mp hj).2.le,
        sub_le_sub (hf j (mem_filter.mp hj).1).2 le_rfl⟩)
    have h₁ : (∑ j ∈ t, (f j - f i) * u j) ≤ (M - f i) * C := by
      apply hh
      intro r hr
      have he : t.filter (fun j ↦ r ≤ f j - f i) = s.filter (fun j ↦ r + f i ≤ f j) := by
        ext j
        simp only [t, mem_filter]
        constructor
        · rintro ⟨⟨hp,_⟩,hq⟩
          exact ⟨hp,by linarith⟩
        · rintro ⟨hp,hq⟩
          exact ⟨⟨hp,by linarith⟩,by linarith⟩
      rw [he]
      exact hl _ (add_pos_of_pos_of_nonneg hr (hf i hi).1)
    have h₂ : f i * (∑ j ∈ s, u j) ≤ f i * C := by
      rcases (hf i hi).1.eq_or_lt with h₀|h₀
      · simp [← h₀]
      · have hh' := hl (f i) h₀
        rw [filter_true_of_mem hm] at hh'
        exact mul_le_mul_of_nonneg_left hh' h₀.le
    rw [sum_subset ht.1 (fun j hj hn ↦ by
      have e : f j = f i :=
        le_antisymm (le_of_not_gt (fun h' ↦ hn (mem_filter.mpr ⟨hj,h'⟩))) (hm j hj)
      simp [e])] at h₁
    simp only [sub_mul, sum_sub_distrib, ← mul_sum] at h₁
    linarith

def peaked (f : ℕ → ℝ) : Prop :=
  ∀ ⦃i j l : ℕ⦄, i ≤ j → j ≤ l → min (f i) (f l) ≤ f j

theorem segment {f : ℕ → ℝ} (hf : peaked f) (r : ℝ) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ max a b ∧ (Ioc a b).filter (fun i ↦ r ≤ f i) = Ioc u v := by
  let t := (Ioc a b).filter (fun i ↦ r ≤ f i)
  rcases t.eq_empty_or_nonempty with he|he
  · exact ⟨a,a,le_rfl,le_rfl,le_max_left _ _,by rw [Ioc_self]; exact he⟩
  obtain ⟨hl,hl'⟩ := mem_filter.mp (t.min'_mem he)
  obtain ⟨hr,hr'⟩ := mem_filter.mp (t.max'_mem he)
  have h₁ := (mem_Ioc.mp hl).1
  have h₂ := (mem_Ioc.mp hr).2
  have h₃ := t.min'_le _ (t.max'_mem he)
  refine ⟨t.min' he-1,t.max' he,by omega,by omega,by omega,?_⟩
  ext j
  constructor
  · intro hj
    have hs := t.min'_le j hj
    have ht := t.le_max' j hj
    exact mem_Ioc.mpr ⟨by omega, ht⟩
  · intro hj
    obtain ⟨hp,hq⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
      (le_min hl' hr').trans (hf (by omega) hq)⟩


theorem weighted (hk : 0 < k) (hB : 0 < B) (ha : a ≤ b) (hb : b ≤ D * B)
    (Y : ℕ → ℕ)
    (hy : ∀ z ∈ N.primeFactors, Y z ∈ Ioc a b ∧ atom N z ∣ Y z)
    (f : ℕ → ℝ) (hp : peaked f) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ Ioc a b, 0 ≤ f i ∧ f i ≤ M) :
    ∑ z ∈ N.primeFactors, f (Y z) * wt N z ≤
      (∑ i ∈ Ioc a b, f i) * height B k + M * (D * (k : ℝ)) := by
  let u := fun i ↦ ∑ z ∈ N.primeFactors with Y z = i, wt N z
  have h₁ : ∀ r : ℝ, 0 < r →
      ∑ i ∈ Ioc a b with r ≤ f i, (u i - height B k) ≤ D * (k : ℝ) := by
    intro r _
    obtain ⟨l,v,hl,hv,hb',he⟩ := segment (a := a) (b := b) hp r
    let S := (N.primeFactors).filter (fun z ↦ Y z ∈ Ioc l v)
    have hh := bundle hk hB hv (show v ≤ D * B by omega)
      (show S ⊆ N.primeFactors from filter_subset _ _) (by
        intro z hz
        obtain ⟨hz₁,hz₂⟩ := mem_filter.mp hz
        exact ⟨Y z,hz₂,(hy z hz₁).2⟩)
    rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Ioc, sub_le_iff_le_add,
      add_comm (↑D * (k : ℝ))]
    have hs := sum_fiberwise_of_maps_to (s := S) (t := Ioc l v) (g := Y)
      (fun _ hz ↦ (mem_filter.mp hz).2) (wt N)
    rw [← hs] at hh
    convert hh using 1
    apply sum_congr rfl
    intro i hi
    unfold u
    apply sum_congr _ (fun _ _ ↦ rfl)
    ext z
    simp only [S, mem_filter]
    exact ⟨fun h ↦ ⟨⟨h.1,h.2.symm ▸ hi⟩,h.2⟩, fun h ↦ ⟨h.1.1,h.2⟩⟩
  have h₂ := layer _ _ (by positivity) _ hM hf h₁
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h₂
  rw [← sum_fiberwise_of_maps_to (g := Y) (fun z hz ↦ (hy z hz).1)
    (fun z ↦ f (Y z) * wt N z)]
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add.mp h₂).trans_eq (add_comm _ _))
  apply sum_congr rfl
  intro i _
  unfold u
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [(mem_filter.mp hz).2]

end
end Erdos677.ProjectionCap
