module

public import LeanSmallProblems.Erdos677.PeakUnit

/-!
# 每个素数只需一对最高幂位置

包括最高幂不超过长度的小素数。所选格可以随素数改变。
所有本原读数的共同倍数因子在这样的格集上恰好完全消去。
-/

@[expose] public section
namespace Erdos677.PeakCover
open Finset PeakUnit Packets Alignment.Sieve
variable {m n k i j p : ℕ} {S : Finset (ℕ × ℕ)}

private lemma step {x z d a b r : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : z - x = d ∨ x - z = d) (hz : z ∣ x * r) (hr : p.Coprime r)
    (ha : p.Coprime a) (he : b * d = a * z) : p.Coprime b := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hb
  let e := d.factorization p
  have h₁ : p^(e+1) ∣ z := by
    apply (ha.pow_left (e+1)).dvd_of_dvd_mul_left
    rw [← he, pow_succ', mul_comm b]
    rw [mul_comm d]
    exact Nat.mul_dvd_mul hb (Nat.ordProj_dvd d p)
  have h₂ : p^(e+1) ∣ x := (hr.pow_left (e+1)).dvd_of_dvd_mul_right (h₁.trans hz)
  have h₃ : p^(e+1) ∣ d := h.elim
    (fun h' ↦ h' ▸ Nat.dvd_sub h₁ h₂) (fun h' ↦ h' ▸ Nat.dvd_sub h₂ h₁)
  exact (Nat.not_succ_le_self e) ((hp.pow_dvd_iff_le_factorization hd.ne').mp h₃)

/-- 一个位置已取到 p 的最高幂时，两侧二项式之积不再含 p。 -/
theorem rest_peak (hp : p.Prime) (hi : i ∈ Ioc 0 k)
    (hr : p.Coprime (cofactor m k i)) : p.Coprime (rest m k i) := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  let x := m+i
  have hh : ∀ z ∈ Ioc m (m+k), z ∣ x * cofactor m k i := by
    intro z hz
    unfold x
    rw [factor hi]
    exact dvd_lcmInterval (mem_Ioc.mp hz).1 (mem_Ioc.mp hz).2
  have hl : ∀ l ≤ i-1, p.Coprime ((x-1).choose l) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro h
      have hz : x-1-l ∈ Ioc m (m+k) := mem_Ioc.mpr (by unfold x; omega)
      exact step hp (Nat.succ_pos l) (Or.inr (by unfold x; omega)) (hh _ hz)
        hr (ih (by omega)) (Nat.choose_succ_right_eq (x-1) l)
  have hu : ∀ l ≤ k-i, p.Coprime ((x+l).choose l) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro h
      have hz : x+l+1 ∈ Ioc m (m+k) := mem_Ioc.mpr (by unfold x; omega)
      apply step hp (Nat.succ_pos l) (Or.inl (by omega)) (hh _ hz) hr (ih (by omega))
      rw [← Nat.add_assoc, ← Nat.add_one_mul_choose_eq, mul_comm]
  exact (hl (i-1) le_rfl).mul_right (hu (k-i) le_rfl)

theorem exists_peak (hp : p.Prime) (hk : 0 < k) (m : ℕ) :
    ∃ i ∈ Ioc 0 k, p.Coprime (cofactor m k i) := by
  let e := (lcmInterval m k).factorization p
  have h : ∃ y ∈ Ioc m (m+k), p^e ∣ y := by
    rcases Nat.eq_zero_or_pos e with he|he
    · exact ⟨m+1,mem_Ioc.mpr (by omega),by simp [he]⟩
    · exact exists_pow_dvd_of_pow_dvd_lcmInterval hp he (Nat.ordProj_dvd _ _)
  obtain ⟨y,hy,hd⟩ := h
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
  have hi : y-m ∈ Ioc 0 k := mem_Ioc.mpr (by omega)
  refine ⟨y-m,hi,hp.coprime_iff_not_dvd.mpr ?_⟩
  intro h'
  have ht : p^(e+1) ∣ lcmInterval m k := by
    rw [← factor hi, pow_succ, Nat.add_sub_of_le hl.le]
    exact Nat.mul_dvd_mul hd h'
  exact Nat.not_succ_le_self e ((hp.pow_dvd_iff_le_factorization (lcmInterval_pos m k).ne').mp ht)

def covers (m n k : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ z ∈ S, p.Coprime (cofactor m k z.1) ∧ p.Coprime (cofactor n k z.2)

theorem full (hk : 0 < k) (m n : ℕ) : covers m n k (grid k) := by
  intro p hp
  obtain ⟨i,hi,hu⟩ := exists_peak hp hk m
  obtain ⟨j,hj,hv⟩ := exists_peak hp hk n
  exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,hu,hv⟩

theorem unit (hs : S ⊆ grid k) (hc : covers m n k S) :
    (S.gcd fun z ↦ content m n k z.1 z.2) = 1 := by
  by_contra h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨z,hz,hr,ht⟩ := hc p hp
  obtain ⟨hi,hj⟩ := mem_product.mp (hs hz)
  have hu := content_unit hi hj (rest_peak hp hi hr) (rest_peak hp hj ht) hr ht
  exact (hp.coprime_iff_not_dvd.mp hu) (hd.trans (gcd_dvd hz))

/-- 对有覆盖的格集，任取次数的整数齐次式都可精确读回其在既约对上的值。
不需要预先知道各格的公共倍数因子。 -/
theorem recover (hs : S ⊆ grid k) (hc : covers m n k S)
    (f : ℕ → ℕ → ℕ) (d : ℕ)
    (hf : ∀ a x y, f (a * x) (a * y) = a ^ d * f x y) :
    (S.gcd fun z ↦ f (read m n k z.1 z.2) (read n m k z.2 z.1)) =
      f (gap m n k) (gap n m k) := by
  have he : ∀ z ∈ S, f (read m n k z.1 z.2) (read n m k z.2 z.1) =
      (content m n k z.1 z.2)^d * f (gap m n k) (gap n m k) := by
    intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp (hs hz)
    obtain ⟨h₁,h₂⟩ := PeakUnit.split hi hj m n
    rw [h₁,h₂,hf]
  rw [Finset.gcd_congr rfl he, Finset.gcd_mul_right]
  have hu : (S.gcd fun z ↦ (content m n k z.1 z.2)^d) = 1 := by
    by_contra hn
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
    have hq : p ∣ S.gcd (fun z ↦ content m n k z.1 z.2) :=
      dvd_gcd fun z hz ↦ hp.dvd_of_dvd_pow (hd.trans (gcd_dvd hz))
    rw [unit hs hc] at hq
    exact hp.not_dvd_one hq
  simp [hu]

theorem defect_eq (hs : S ⊆ grid k) (hc : covers m n k S) :
    (S.gcd fun z ↦ Nat.dist (read m n k z.1 z.2) (read n m k z.2 z.1)) = defect m n k :=
  recover hs hc Nat.dist 1 (by simp [Nat.dist_mul_left])

end Erdos677.PeakCover
