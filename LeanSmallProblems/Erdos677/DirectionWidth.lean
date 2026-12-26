module

public import LeanSmallProblems.Erdos677.DirectionCost
public import LeanSmallProblems.Erdos677.BlockRatio
public import LeanSmallProblems.Erdos677.DirectionLayers

/-!
# 方向宽度随起点高度退化

给定任意正整数 R，若方向的宽度至少为 R+1，第一余因子至多为 ⌊(k−1)/R⌋。
第二余因子同时受方向区间的上端限制。超过相应高度时所有方向的费用都至多为 R。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Finset Auxiliary

variable {m n k h s t R K : ℕ} {z : ℕ × ℕ}

theorem pair_inside (hz : z ∈ pairs m n k h s t) : inside m n k z.1 z.2 := by
  obtain ⟨u,v⟩ := z
  obtain ⟨_,_,_,_,d,_,hx,hy⟩ := mem_pairs.mp hz
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  have he : v*(u*d) = u*(v*d) := by ring
  exact ⟨(Nat.mul_le_mul_left v (show m+1 ≤ u*d from hx₁)).trans
      (he.le.trans (Nat.mul_le_mul_left u hy₂)),
    (Nat.mul_le_mul_left u (show n+1 ≤ v*d from hy₁)).trans
      (he.ge.trans (Nat.mul_le_mul_left v hx₂))⟩

theorem pair_lt (hm : n + k ≤ m) (hz : z ∈ pairs m n k h s t) : z.2 < z.1 := by
  obtain ⟨u,v⟩ := z
  obtain ⟨_,_,_,_,d,_,hx,hy⟩ := mem_pairs.mp hz
  rw [mem_Ioc] at hx hy
  exact Nat.lt_of_mul_lt_mul_right (by omega : v*d < u*d)

def rateCap (m n k K : ℕ) : ℕ := K + max 2 (min (K - 1) ((n + k) * K / (m + 1)))

theorem pair_rate (hm : n + k ≤ m) (hz : z ∈ pairs m n k h s t) (hu : z.1 ≤ K) :
    rate z.1 z.2 ≤ rateCap m n k K := by
  have hv := pair_lt hm hz
  have hb : z.2 ≤ (n+k)*K/(m+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr
    rw [mul_comm (n+k)]
    exact (pair_inside hz).1.trans (Nat.mul_le_mul_right _ hu)
  unfold rateCap rate
  split <;> omega

theorem rateCap_le (m n k : ℕ) (hK : 2 ≤ K) : rateCap m n k K ≤ 2 * K := by
  unfold rateCap
  omega

theorem first_le (hz : z ∈ pairs m n k h s t) (hR : 0 < R) (hc : R + 1 ≤ cost k z) :
    z.1 ≤ (k - 1) / R := by
  have hu : 0 < z.1 := (mem_pairs.mp hz).1
  apply (Nat.le_div_iff_mul_le hR).mpr
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hu).mp (by unfold cost at hc; omega)

/-- 即使只知道费用下界，仍可同时限制两项余因子，进而限制高度。 -/
theorem cost_height (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hz : z ∈ pairs m n k h s t) (hR : 0 < R) (hc : R + 1 ≤ cost k z) :
    m + 1 ≤ (k - 1) * 4 ^ rateCap m n k ((k - 1) / R) := by
  have hu := first_le hz hR hc
  have hk : 2 ≤ k := by
    have := Nat.div_le_self (k-1) R
    have := (valid_pair hm hz).two
    omega
  have hv : 0 < z.2 := (mem_pairs.mp hz).2.1
  have hcop : z.1.Coprime z.2 := (mem_pairs.mp hz).2.2.1
  have hd' := Alignment.direction hk hv (pair_lt hm hz) hcop (pair_inside hz) hd
  exact hd'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (pair_rate hm hz hu)))

theorem width_height (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hz : z ∈ pairs m n k h s t) (hR : 0 < R)
    (hw : R + 1 ≤ high m n k z - low m n h z) :
    m + 1 ≤ (k - 1) * 4 ^ (2 * ((k - 1) / R)) := by
  have hc := hw.trans (cost_width (show 0 < z.1 from (mem_pairs.mp hz).1))
  have hK := (valid_pair hm hz).two.trans (first_le hz hR hc)
  exact (cost_height hm hd hz hR hc).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (rateCap_le m n k hK)))

theorem cost_capped (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hz : z ∈ pairs m n k h s t) (hR : 0 < R)
    (hh : (k - 1) * 4 ^ (2 * ((k - 1) / R)) < m + 1) : cost k z ≤ R := by
  by_contra! hc
  have hK := (valid_pair hm hz).two.trans (first_le hz hR hc)
  exact hh.not_ge ((cost_height hm hd hz hR hc).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (rateCap_le m n k hK))))

theorem single_width (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hz : z ∈ pairs m n k h s t) (hh : (k - 1) * 4 ^ (2 * (k - 1)) < m + 1) :
    cost k z = 1 ∧ high m n k z - low m n h z = 1 := by
  have hc := cost_capped hm hd hz one_pos (by simpa using hh)
  have hl := (mem_filter.mp hz).2.2.2
  have hw := cost_width (m := m) (n := n) (k := k) (h := h)
    (show 0 < z.1 from (mem_pairs.mp hz).1)
  omega

/-- 单点块的二项式和最小公倍数都是该点本身，约除量等于全部低层。 -/
theorem single_data (hw : high m n k z - low m n h z = 1) :
    factor m n k h z = high m n k z ∧ block m n k h z = high m n k z ∧
    credit m n k h z = Nat.lcmUpto h ∧
    layer m n k h z = high m n k z / (high m n k z).gcd (Nat.lcmUpto h) := by
  have he : low m n h z + 1 = high m n k z := by omega
  have hl (a : ℕ) : Period.loss a 1 = 1 :=
    Nat.eq_one_of_dvd_one (by simpa using loss_dvd_factorial a 1)
  have hb : block m n k h z = high m n k z := by
    rw [block,hw,interval_factor,he,hl]
    simp
  refine ⟨by simp [factor,hw],hb,?_,by rw [layer,hb]⟩
  simp [credit,hw,intervalCredit,hl]

/-- 采用整数本身作为格子坐标，保留超过截断高度的非对齐格。 -/
def points (m n k h s t : ℕ) :=
  (Ioc m (m + k) ×ˢ Ioc n (n + k)).filter fun w ↦ h < w.1.gcd w.2 ∧ t * w.1 ≠ s * w.2

def project (w : ℕ × ℕ) :=
  (w.1 / w.1.gcd w.2, w.2 / w.1.gcd w.2)

theorem in_pairs {w : ℕ × ℕ} (hw : w ∈ points m n k h s t) :
    project w ∈ pairs m n k h s t := by
  obtain ⟨x,y⟩ := w
  obtain ⟨hxy,hg,hn⟩ := mem_filter.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  have h₁ := Nat.zero_lt_of_lt (mem_Ioc.mp hx).1
  have h₂ := Nat.zero_lt_of_lt (mem_Ioc.mp hy).1
  have hp : 0 < x.gcd y := Nat.gcd_pos_of_pos_left _ h₁
  have ha := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hb := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  refine mem_pairs.mpr ⟨Nat.div_pos (Nat.gcd_le_left _ h₁) hp,
    Nat.div_pos (Nat.gcd_le_right _ h₂) hp, Nat.coprime_div_gcd_div_gcd hp, ?_,
    x.gcd y,hg,ha.symm ▸ hx,hb.symm ▸ hy⟩
  intro he
  apply hn
  simpa only [mul_assoc,ha,hb] using congrArg (· * x.gcd y) he

/-- 每个既约方向的原像由连续的公因数参数化。 -/
theorem fiber_card (hz : z ∈ pairs m n k h s t) :
    #{w ∈ points m n k h s t | project w = z} = high m n k z - low m n h z := by
  obtain ⟨u,v⟩ := z
  obtain ⟨hu,hv,hc,hn,_⟩ := mem_pairs.mp hz
  rw [← Nat.card_Ioc]
  symm
  apply card_bij (fun d _ ↦ (u*d,v*d))
  · intro d hd
    obtain ⟨hl,hx,hy⟩ := (mem hu hv).mp (mem_Ioc.mp hd)
    have hp : 0 < d := by omega
    have he : t * (u*d) ≠ s * (v*d) := by
      rw [← mul_assoc, ← mul_assoc]
      exact fun h ↦ hn (Nat.eq_of_mul_eq_mul_right hp h)
    have hg : (u*d).gcd (v*d) = d := by rw [Nat.gcd_mul_right,hc.gcd_eq_one,one_mul]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hg.symm ▸ hl,he⟩,
      by simp only [project,hg,Nat.mul_div_cancel _ hp]⟩
  · intro d _ e _ he
    exact Nat.eq_of_mul_eq_mul_left hu (congrArg Prod.fst he)
  · rintro ⟨x,y⟩ hw
    obtain ⟨hxy,he⟩ := mem_filter.mp hw
    obtain ⟨hxy,hg,_⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    have ha : u * x.gcd y = x := by
      rw [← show x / x.gcd y = u from congrArg Prod.fst he,
        Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
    have hb : v * x.gcd y = y := by
      rw [← show y / x.gcd y = v from congrArg Prod.snd he,
        Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    exact ⟨x.gcd y,mem_Ioc.mpr ((mem hu hv).mpr ⟨hg,ha.symm ▸ hx,hb.symm ▸ hy⟩),
      Prod.ext ha hb⟩

theorem sum_width (m n k h s t : ℕ) :
    (∑ z ∈ pairs m n k h s t, (high m n k z - low m n h z)) = #(points m n k h s t) := by
  have hs : Set.MapsTo project ↑(points m n k h s t) ↑(pairs m n k h s t) :=
    fun _ hw ↦ in_pairs hw
  rw [card_eq_sum_card_fiberwise hs]
  exact sum_congr rfl fun _ hz ↦ (fiber_card hz).symm

theorem points_le (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hR : 0 < R) (hh : (k - 1) * 4 ^ (2 * ((k - 1) / R)) < m + 1) :
    #(points m n k h s t) ≤ #(pairs m n k h s t) * R := by
  rw [← sum_width,← smul_eq_mul]
  apply sum_le_card_nsmul
  intro z hz
  exact (cost_width (show 0 < z.1 from (mem_pairs.mp hz).1)).trans (cost_capped hm hd hz hR hh)

/-- 当每一方向都退化成单点时，所有保留格的既约方向互不相同。 -/
theorem single_count (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hh : (k - 1) * 4 ^ (2 * (k - 1)) < m + 1) :
    #(pairs m n k h s t) = #(points m n k h s t) := by
  rw [← sum_width]
  calc
    _ = ∑ _z ∈ pairs m n k h s t, 1 := by simp
    _ = _ := sum_congr rfl fun _ hz ↦ (single_width hm hd hz hh).2.symm

theorem full_count (hm : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (hh : (k - 1) * 4 ^ (2 * (k - 1)) < m + 1) :
    #(pairs m n k 0 0 1) = k ^ 2 := by
  have he : points m n k 0 0 1 = Ioc m (m+k) ×ˢ Ioc n (n+k) := by
    apply filter_true_of_mem
    intro w hw
    have hx := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_product.mp hw).1).1
    exact ⟨Nat.gcd_pos_of_pos_left _ hx,by simpa using hx.ne'⟩
  rw [single_count hm hd hh,he,card_product,Nat.card_Ioc,Nat.card_Ioc,
    Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,sq]

end Erdos677.Alignment.Sieve
