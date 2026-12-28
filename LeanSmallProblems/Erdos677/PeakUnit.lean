module

public import LeanSmallProblems.Erdos677.JointHeight
public import LeanSmallProblems.Erdos677.CellDirection

/-!
# 共同位置上的单位与任意阶精度

不预设两个最小公倍数相等。把每个位置的周期系数与二项式系数约成
本原对，证明额外精度不被约分消耗。位置按 1 至 k 编号。
-/

@[expose] public section
namespace Erdos677.PeakUnit
open Finset Packets Alignment.Sieve
variable {m n k i j g t : ℕ}

def scale (m k : ℕ) := lcmInterval m k / (k * (m+k).choose k)

def bin (k i : ℕ) := (k-1).choose (i-1)

def rest (m k i : ℕ) := Cross.rest (m+i) (i-1) (k-i)

def cofactor (m k i : ℕ) := lcmInterval m k / (m+i)

def lead (m n k i j : ℕ) :=
  scale m k * bin k j / (scale m k * bin k j).gcd (scale n k * bin k i)

def read (m n k i j : ℕ) :=
  lead m n k i j * rest m k i * ((m+i) / (m+i).gcd (n+j))

def defect (m n k : ℕ) := Nat.dist (gap m n k) (gap n m k)

theorem scale_spec (hk : 0 < k) (m : ℕ) :
    0 < scale m k ∧ scale m k ∣ Nat.lcmUpto k ∧
      lcmInterval m k = k * (m+k).choose k * scale m k := by
  obtain ⟨s,hs,hd,he⟩ := Cross.scale hk m
  have h : scale m k = s := by
    rw [scale, he, Nat.mul_div_cancel_left _ (Nat.mul_pos hk (Nat.choose_pos (by omega)))]
  exact h.symm ▸ ⟨hs,hd,he⟩

theorem factor (hi : i ∈ Ioc 0 k) (m : ℕ) :
    (m+i) * cofactor m k i = lcmInterval m k := by
  obtain ⟨hp,hq⟩ := mem_Ioc.mp hi
  exact Nat.mul_div_cancel' (dvd_lcmInterval (by omega) (by omega))

theorem local_eq (hi : i ∈ Ioc 0 k) (m : ℕ) :
    scale m k * rest m k i = bin k i * cofactor m k i := by
  obtain ⟨hp,hq⟩ := mem_Ioc.mp hi
  have h := Cross.at_member (m := m) (x := m+i) (k := k) (l := i-1) (r := k-i)
    (by omega) (by omega)
  change k * (m+k).choose k * bin k i = (m+i) * rest m k i at h
  apply Nat.eq_of_mul_eq_mul_left (show 0 < m+i by omega)
  rw [mul_left_comm, ← h, mul_left_comm (m+i), factor hi, (scale_spec (by omega) m).2.2]
  ring

theorem primitive (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (m n : ℕ) :
    (lead m n k i j).Coprime (lead n m k j i) ∧
    lead m n k i j * rest m k i * cofactor n k j =
    lead n m k j i * rest n k j * cofactor m k i := by
  have hk : 0 < k := by have := mem_Ioc.mp hi; omega
  have hc : 0 < bin k j := Nat.choose_pos (Nat.sub_le_sub_right (mem_Ioc.mp hj).2 _)
  have hg := Nat.gcd_pos_of_pos_left (scale n k * bin k i) (Nat.mul_pos (scale_spec hk m).1 hc)
  unfold lead
  rw [Nat.gcd_comm (scale n k * bin k i)]
  refine ⟨Nat.coprime_div_gcd_div_gcd hg, Nat.eq_of_mul_eq_mul_left hg ?_⟩
  rw [← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    ← mul_assoc _ (_ * _) (cofactor m k i), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rw [mul_right_comm (scale m k), mul_right_comm (scale n k), local_eq hi, local_eq hj]
  ring

theorem cofactor_unit (hi : i ∈ Ioc 0 k) (hd : g ∣ m + i) :
    (g / g.gcd (Nat.lcmUpto k)).Coprime (cofactor m k i) := by
  have hy : m+i ∈ Ioc m (m+k) := by simp only [mem_Ioc] at *; omega
  have hx := dvd_lcmInterval (mem_Ioc.mp hy).1 (mem_Ioc.mp hy).2
  have h := Lift.window_coprime (D := lcmInterval m k) le_rfl hy
  simp only [Nat.gcd_eq_right hx, Diagonal.common, Nat.gcd_self] at h
  apply Nat.Coprime.of_dvd_left _ h
  rw [outside_iff (Nat.lcmUpto_pos k)]
  exact hd.trans ((outside_iff (Nat.lcmUpto_pos k)).mp dvd_rfl)

theorem rest_unit (hi : i ∈ Ioc 0 k) (hd : g ∣ m + i) :
    (g / g.gcd (Nat.lcmUpto k)).Coprime (rest m k i) := by
  obtain ⟨hp,hq⟩ := mem_Ioc.mp hi
  let u := g / g.gcd (Nat.lcmUpto k)
  have hk : k = i-1+(k-i)+1 := by omega
  obtain ⟨v,hv⟩ := (Cross.expansion hk (show i-1 < m+i by omega)).1
  have hz : (u : ℤ) ∣ Cross.signedRest (m+i) (i-1) (k-i) - 1 := by
    apply Int.natAbs_dvd_natAbs.mp
    rw [Int.natAbs_natCast]
    apply (outside_iff (Nat.lcmUpto_pos k)).mpr
    have he : (g:ℤ) ∣ (Nat.lcmUpto k:ℤ) * (Cross.signedRest (m+i) (i-1) (k-i) - 1) := by
      rw [mul_sub, mul_one, hv, add_sub_cancel_left]
      exact dvd_mul_of_dvd_left (by exact_mod_cast hd : (g:ℤ) ∣ ((m+i:ℕ):ℤ)) _
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr he
  apply Nat.coprime_of_dvd
  intro p hpr hu hr
  have he : (p:ℤ) ∣ Cross.signedRest (m+i) (i-1) (k-i) :=
    dvd_mul_of_dvd_right (by exact_mod_cast hr : (p:ℤ) ∣ (rest m k i:ℤ)) _
  have hp' : (p:ℤ) ∣ (1:ℤ) := by
    simpa using dvd_sub he ((show (p:ℤ) ∣ (u:ℤ) by exact_mod_cast hu).trans hz)
  exact hpr.not_dvd_one (by exact_mod_cast hp')


def content (m n k i j : ℕ) := (read m n k i j).gcd (read n m k j i)

private theorem reduce {x y a b : ℕ} (ha : 0 < a) (hc : a.Coprime b)
    (he : x * b = y * a) :
    x = x.gcd y * a ∧ y = x.gcd y * b := by
  have hd : a ∣ x := hc.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_left _ _)
  obtain ⟨c,rfl⟩ := hd
  have h : y = c * b := Nat.eq_of_mul_eq_mul_left ha (by rw [← mul_assoc, he, mul_comm y])
  rw [h, mul_comm a, Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  exact ⟨rfl,rfl⟩

/-- 每格向量都沿同一条有理射线，倍数恰为它的内容。 -/
theorem split (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (m n : ℕ) :
    read m n k i j = content m n k i j * gap m n k ∧
    read n m k j i = content m n k i j * gap n m k := by
  apply reduce (Auxiliary.gap_pos _ _ _) (Auxiliary.gap_coprime _ _ _)
  have h := (primitive hi hj m n).2
  let x := m+i
  let y := n+j
  let g := x.gcd y
  have hx : g * (x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hy : g * (y/g) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by have := mem_Ioc.mp hi; unfold x; omega)
  have hc : 0 < common m n k := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  have hcm := (Auxiliary.gap_recover m n k).trans (factor hi m).symm
  have hcn := (Auxiliary.gap_recover n m k).trans (factor hj n).symm
  rw [common, Nat.gcd_comm, ← common] at hcn
  unfold read
  rw [Nat.gcd_comm (n+j)]
  apply Nat.eq_of_mul_eq_mul_left hc
  rw [mul_left_comm, hcn, mul_left_comm (common m n k), hcm]
  change _ * (x/g) * (y * _) = _ * (y/g) * (x * _)
  calc
    _ = lead m n k i j * rest m k i * cofactor n k j * (x/g) * (g*(y/g)) := by rw [hy]; ring
    _ = _ := by rw [h]; rw [show _ * (x/g) * (g*(y/g)) =
      lead n m k j i * rest n k j * cofactor m k i * (g*(x/g)) * (y/g) by ring, hx]; ring

theorem content_unit (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hr : t.Coprime (rest m k i)) (hs : t.Coprime (rest n k j))
    (hf : t.Coprime (cofactor m k i)) (hg : t.Coprime (cofactor n k j)) :
    t.Coprime (content m n k i j) := by
  obtain ⟨hab,he⟩ := primitive hi hj m n
  have hxy := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (n+j)
    (show 0 < m+i by have := mem_Ioc.mp hi; omega))
  apply Nat.coprime_of_dvd
  intro p hp ht hd
  have h₁ := hd.trans (Nat.gcd_dvd_left _ _)
  have h₂ := hd.trans (Nat.gcd_dvd_right _ _)
  unfold read at h₁ h₂
  rw [Nat.gcd_comm (n+j)] at h₂
  have ha : ¬ p ∣ lead m n k i j := by
    intro h
    have hb : p ∣ lead n m k j i := by
      apply (Nat.Coprime.of_dvd_left ht hs).dvd_of_dvd_mul_right
      apply (Nat.Coprime.of_dvd_left ht hf).dvd_of_dvd_mul_right
      rw [← he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    exact hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h hb)
  have hb : ¬ p ∣ lead n m k j i := by
    intro h
    apply ha
    apply (Nat.Coprime.of_dvd_left ht hr).dvd_of_dvd_mul_right
    apply (Nat.Coprime.of_dvd_left ht hg).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  have hx := ((hp.coprime_iff_not_dvd.mpr ha).mul_right
    (Nat.Coprime.of_dvd_left ht hr)).dvd_of_dvd_mul_left h₁
  have hy := ((hp.coprime_iff_not_dvd.mpr hb).mul_right
    (Nat.Coprime.of_dvd_left ht hs)).dvd_of_dvd_mul_left h₂
  exact hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hx hy)

theorem packet_unit (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (m n : ℕ) :
    (packet m n k (i,j)).Coprime (content m n k i j) :=
  content_unit hi hj (rest_unit hi (Nat.gcd_dvd_left _ _))
    (rest_unit hj (Nat.gcd_dvd_right _ _)) (cofactor_unit hi (Nat.gcd_dvd_left _ _))
    (cofactor_unit hj (Nat.gcd_dvd_right _ _))

theorem read_iff (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) (m n : ℕ)
    (h : ℕ) (ht : t ∣ packet m n k (i, j) ^ h) :
    read m n k i j ≡ read n m k j i [MOD t] ↔ t ∣ defect m n k := by
  obtain ⟨hx,hy⟩ := split hi hj m n
  rw [hx,hy,defect]
  have hc := Nat.Coprime.of_dvd_left ht ((packet_unit hi hj m n).pow_left h)
  have hm : gap m n k ≡ gap n m k [MOD t] ↔ t ∣ Nat.dist (gap m n k) (gap n m k) := by
    rcases le_total (gap m n k) (gap n m k) with h'|h'
    · rw [Nat.dist_eq_sub_of_le h', Nat.modEq_iff_dvd' h']
    · rw [Nat.dist_eq_sub_of_le_right h', ← Nat.modEq_iff_dvd' h']
      exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  exact ⟨fun h' ↦ hm.mp (Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one h'),
    fun h' ↦ (hm.mpr h').mul_left _⟩

end Erdos677.PeakUnit
