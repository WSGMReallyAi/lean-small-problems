module

public import LeanSmallProblems.Erdos677.JetMass

/-!
# 只用右段最高素数幂的同时排除判据

由全表的正偏差平方和控制每个素数幂各自超过阈值的平方和。
-/

@[expose] public section
namespace Erdos677.JetPeak
open JetMass Packets Finset
noncomputable section

def aboveSq (h : ℝ) (n : ℕ) := max (Real.log n - h) 0 ^ 2

def peaks (h : ℝ) (n : ℕ) := ∑ p ∈ n.primeFactors, aboveSq h (p ^ n.factorization p)

theorem add {h : ℝ} {a b : ℕ} (hh : 0 ≤ h) (ha : 0 < a) (hb : 0 < b) :
    aboveSq h a + aboveSq h b ≤ aboveSq h (a * b) := by
  have ha' := Real.log_nonneg (show (1 : ℝ) ≤ a by exact_mod_cast ha)
  have hb' := Real.log_nonneg (show (1 : ℝ) ≤ b by exact_mod_cast hb)
  unfold aboveSq
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have hs : max (Real.log a - h) 0 + max (Real.log b - h) 0 ≤
      max (Real.log a + Real.log b - h) 0 := by
    have h₁ := le_max_left (Real.log a + Real.log b - h) (0 : ℝ)
    have h₂ := le_max_right (Real.log a + Real.log b - h) (0 : ℝ)
    rw [max_def (Real.log a - h),max_def (Real.log b - h)]
    split_ifs <;> linarith
  apply le_trans _ (pow_le_pow_left₀ (by positivity) hs 2)
  nlinarith [mul_nonneg (le_max_right (Real.log a - h) 0) (le_max_right (Real.log b - h) 0)]

theorem product {ι : Type*} (S : Finset ι) (f : ι → ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hp : ∀ i ∈ S, 0 < f i) : ∑ i ∈ S, aboveSq h (f i) ≤ aboveSq h (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [aboveSq, max_eq_right (neg_nonpos.mpr hh)]
  | @insert i S hi ih =>
    have hs : ∀ j ∈ S, 0 < f j := fun j hj ↦ hp j (mem_insert_of_mem hj)
    rw [sum_insert hi,prod_insert hi]
    exact (add_le_add (le_refl _) (ih hs)).trans
      (add hh (hp _ (mem_insert_self _ _)) (prod_pos hs))

theorem bound {h : ℝ} {n : ℕ} (hh : 0 ≤ h) (hn : 0 < n) :
    peaks h n ≤ aboveSq h n := by
  have he : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn.ne'
  have hb := product n.primeFactors (fun p ↦ p ^ n.factorization p) hh
    (fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
  rwa [he] at hb

theorem split (h : ℝ) {a b : ℕ} (hc : a.Coprime b) :
    peaks h (a * b) = peaks h a + peaks h b := by
  unfold peaks
  rw [hc.primeFactors_mul, sum_union hc.disjoint_primeFactors]
  congr 1
  · apply sum_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_left hc (by simpa using hp : p ∈ a.primeFactorsList)]
  · apply sum_congr rfl
    intro p hp
    rw [Nat.factorization_eq_of_coprime_right hc (by simpa using hp : p ∈ b.primeFactorsList)]

theorem grouped {ι : Type*} (S : Finset ι) (f : ι → ℕ) {h : ℝ} (hh : 0 ≤ h)
    (hp : ∀ i ∈ S, 0 < f i)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).Coprime (f j)) :
    peaks h (∏ i ∈ S, f i) ≤ ∑ i ∈ S, aboveSq h (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [peaks]
  | @insert i S hi ih =>
    have ht : (f i).Coprime (∏ j ∈ S, f j) := Nat.Coprime.prod_right fun j hj ↦
      hc i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    rw [prod_insert hi, sum_insert hi, split h ht]
    exact add_le_add (bound hh (hp _ (mem_insert_self _ _))) (ih
      (fun j hj ↦ hp j (mem_insert_of_mem hj))
      (fun j hj l hl ↦ hc _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hl)))

/-- 左端不含 n。同一个右段的所有可能左起点都要通过。 -/
theorem right_only {m n k : ℕ} (hm : 1 ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k) :
    peaks (Real.log m / k) (lcmInterval m k / (lcmInterval m k).gcd (Nat.lcmUpto k)) ≤
      energy (grid k) (part (deviation m n k)) := by
  rw [← total (le_refl k) hd]
  exact grouped _ _ (div_nonneg (Real.log_nonneg (by exact_mod_cast hm)) (by positivity))
    (fun _ hz ↦ packet_pos _ _ _ hz)
    (fun _ hz _ hw ↦ coprime m n (le_refl k) hz hw)

end
end Erdos677.JetPeak
