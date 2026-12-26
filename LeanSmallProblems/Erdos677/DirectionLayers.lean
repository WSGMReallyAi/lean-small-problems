module

public import LeanSmallProblems.Erdos677.DirectionSieve

/-!
# 不同既约方向的公共层和独占层

超过 k−1 的素数幂在每个长度为 k 的区间中至多整除一项，
故在所有方向中至多由一个既约余因子对承载。去掉公共低层后可以直接相乘。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset

variable {m n k h s t p e : ℕ} {z w : ℕ × ℕ} {S : Finset (ℕ × ℕ)}

def layer (m n k h : ℕ) (z : ℕ × ℕ) :=
  block m n k h z / (block m n k h z).gcd (Nat.lcmUpto h)

theorem layer_pos (m n k h : ℕ) (z : ℕ × ℕ) : 0 < layer m n k h z := by
  have hp : 0 < block m n k h z := lcmInterval_pos _ _
  exact Nat.div_pos (Nat.gcd_le_left _ hp) (Nat.gcd_pos_of_pos_left _ hp)

theorem layer_dvd_iff {b : ℕ} :
    layer m n k h z ∣ b ↔ block m n k h z ∣ Nat.lcmUpto h * b :=
  Packets.outside_iff (Nat.lcmUpto_pos _)

/-- 把单个方向区间的素数幂重新定位到原来的两段。 -/
theorem block_witness (hz : z ∈ pairs m n k h s t) (hp : p.Prime) (he : 0 < e)
    (hd : p ^ e ∣ block m n k h z) :
    ∃ d : ℕ, h < d ∧ z.1 * d ∈ Ioc m (m+k) ∧ z.2 * d ∈ Ioc n (n+k) ∧ p ^ e ∣ d := by
  obtain ⟨u,v⟩ := z
  obtain ⟨hu,hv,_⟩ := mem_pairs.mp hz
  obtain ⟨d,hd',hq⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hd
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hd'
  obtain ⟨hh,hx,hy⟩ := (mem hu hv).mp
    (show low m n h (u,v) < d ∧ d ≤ high m n k (u,v) from ⟨ha,by omega⟩)
  exact ⟨d,hh,hx,hy,hq⟩

private lemma unique_multiple {x y a q : ℕ} (hx : x ∈ Ioc a (a + k)) (hy : y ∈ Ioc a (a + k))
    (hq : k - 1 < q) (hd : q ∣ x) (he : q ∣ y) : x = y := by
  rw [mem_Ioc] at hx hy
  rcases lt_trichotomy x y with h|h|h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub he hd)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd he)
    omega

/-- 即便两次筛选的截断高度与禁用方向不同，高层的余因子对也是唯一的。 -/
theorem unique_pair {h' s' t' : ℕ}
    (hz : z ∈ pairs m n k h s t) (hw : w ∈ pairs m n k h' s' t')
    (hp : p.Prime) (he : 0 < e) (hq : k - 1 < p ^ e)
    (hd : p ^ e ∣ block m n k h z) (hd' : p ^ e ∣ block m n k h' w) : z = w := by
  obtain ⟨d,hh,hx,hy,hp₁⟩ := block_witness hz hp he hd
  obtain ⟨f,_,hx',hy',hp₂⟩ := block_witness hw hp he hd'
  have ha := unique_multiple hx hx' hq (dvd_mul_of_dvd_right hp₁ _) (dvd_mul_of_dvd_right hp₂ _)
  have hb := unique_multiple hy hy' hq (dvd_mul_of_dvd_right hp₁ _) (dvd_mul_of_dvd_right hp₂ _)
  have hzc : z.1.Coprime z.2 := (mem_pairs.mp hz).2.2.1
  have hwc : w.1.Coprime w.2 := (mem_pairs.mp hw).2.2.1
  have hf : d = f := by
    calc
      d = (z.1*d).gcd (z.2*d) := by rw [Nat.gcd_mul_right,hzc.gcd_eq_one,one_mul]
      _ = (w.1*f).gcd (w.2*f) := by rw [ha,hb]
      _ = f := by rw [Nat.gcd_mul_right,hwc.gcd_eq_one,one_mul]
  rw [← hf] at ha hb
  have hpos : 0 < d := by omega
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hpos ha) (Nat.eq_of_mul_eq_mul_right hpos hb)

theorem block_gcd {h' s' t' : ℕ}
    (hz : z ∈ pairs m n k h s t) (hw : w ∈ pairs m n k h' s' t') (hne : z ≠ w) :
    (block m n k h z).gcd (block m n k h' w) ∣ Nat.lcmUpto (k - 1) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
  exact Cross.upto (pow_pos hp.pos e) (le_of_not_gt fun hq ↦
    hne (unique_pair hz hw hp (Nat.pos_of_ne_zero he) hq ha hb))

theorem layer_coprime_of_dvd
    (hd : (block m n k h z).gcd (block m n k h w) ∣ Nat.lcmUpto h) :
    (layer m n k h z).Coprime (layer m n k h w) := by
  have hg : 0 < (block m n k h z).gcd (block m n k h w) :=
    Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  exact Nat.Coprime.of_dvd
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd))
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hd))
    (Nat.coprime_div_gcd_div_gcd hg)

theorem layer_coprime (hk : k ≤ h)
    (hz : z ∈ pairs m n k h s t) (hw : w ∈ pairs m n k h s t) (hne : z ≠ w) :
    (layer m n k h z).Coprime (layer m n k h w) :=
  layer_coprime_of_dvd ((block_gcd hz hw hne).trans
    (Nat.lcmUpto_dvd_lcmUpto ((Nat.sub_le k 1).trans hk)))

/-- 任意方向族，只须公共低层吸收成对的最大公因数。 -/
theorem sieve_eq_prod_of_dvd
    (hd : ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      (block m n k h z).gcd (block m n k h w) ∣ Nat.lcmUpto h) :
    sieve m n k h S = Nat.lcmUpto h * ∏ z ∈ S, layer m n k h z := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd (dvd_mul_right _ _)
    exact Finset.lcm_dvd fun z hz ↦ layer_dvd_iff.mp (dvd_prod_of_mem _ hz)
  have hl : Nat.lcmUpto h ∣ sieve m n k h S := Nat.dvd_lcm_left _ _
  obtain ⟨b,hb⟩ := hl
  rw [hb]
  apply Nat.mul_dvd_mul_left
  apply prod_dvd_of_isRelPrime (fun z hz w hw hne ↦
    Nat.coprime_iff_isRelPrime.mp (layer_coprime_of_dvd (hd z hz w hw hne)))
  intro z hz
  rw [layer_dvd_iff,← hb]
  exact (Finset.dvd_lcm (f := block m n k h) hz).trans (Nat.dvd_lcm_right _ _)

theorem sieve_eq_prod_of_le (hk : k - 1 ≤ h) (hs : S ⊆ pairs m n k h s t) :
    sieve m n k h S = Nat.lcmUpto h * ∏ z ∈ S, layer m n k h z :=
  sieve_eq_prod_of_dvd fun _ hz _ hw hne ↦
    (block_gcd (hs hz) (hs hw) hne).trans (Nat.lcmUpto_dvd_lcmUpto hk)

theorem sieve_eq_prod (hk : k ≤ h) (hs : S ⊆ pairs m n k h s t) :
    sieve m n k h S = Nat.lcmUpto h * ∏ z ∈ S, layer m n k h z :=
  sieve_eq_prod_of_le ((Nat.sub_le k 1).trans hk) hs

/-- 即使 h 小于 k−1，也可用本判据精确判断指定子族能否相乘。 -/
theorem sieve_eq_prod_iff :
    sieve m n k h S = Nat.lcmUpto h * (∏ z ∈ S, layer m n k h z) ↔
      ∀ z ∈ S, ∀ w ∈ S, z ≠ w →
      (block m n k h z).gcd (block m n k h w) ∣ Nat.lcmUpto h := by
  refine ⟨?_,sieve_eq_prod_of_dvd⟩
  intro he z hz w hw hne
  let a := layer m n k h z
  let b := ∏ i ∈ S.erase z, layer m n k h i
  have hd : sieve m n k h S ∣ Nat.lcmUpto h * a.lcm b := by
    apply Nat.lcm_dvd (dvd_mul_right _ _)
    apply Finset.lcm_dvd
    intro i hi
    rw [← layer_dvd_iff]
    by_cases hh : i = z
    · subst i
      exact Nat.dvd_lcm_left a b
    exact (dvd_prod_of_mem (layer m n k h) (mem_erase.mpr ⟨hh,hi⟩)).trans (Nat.dvd_lcm_right a b)
  rw [he,← mul_prod_erase _ _ hz] at hd
  have hm : a * b ∣ a.lcm b := Nat.dvd_of_mul_dvd_mul_left (Nat.lcmUpto_pos _) hd
  rw [← Nat.gcd_mul_lcm] at hm
  have hp : 0 < a.lcm b := Nat.lcm_pos (layer_pos _ _ _ _ _)
    (prod_pos fun _ _ ↦ layer_pos _ _ _ _ _)
  have hc : a.Coprime b :=
    Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hp (by simpa only [one_mul] using hm))
  have hr : a.Coprime (layer m n k h w) :=
    hc.of_dvd_right (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm,hw⟩))
  have hd' := Nat.dvd_gcd
    ((Nat.gcd_dvd_left (block m n k h z) (block m n k h w)).trans
      (layer_dvd_iff.mp (dvd_refl a)))
    ((Nat.gcd_dvd_right (block m n k h z) (block m n k h w)).trans
      (layer_dvd_iff.mp (dvd_refl (layer m n k h w))))
  rwa [Nat.gcd_mul_left,hr.gcd_eq_one,mul_one] at hd'

end Erdos677.Alignment.Sieve
