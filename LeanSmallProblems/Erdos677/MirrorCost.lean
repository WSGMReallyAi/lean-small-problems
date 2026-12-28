module

public import LeanSmallProblems.Erdos677.SpectrumMirror
public import LeanSmallProblems.Erdos677.RepeatBase

/-!
# 镜像平方整除的精确缺额

把“能否整除”改为“至少要把右边乘多少才能整除”。
一对的缺额等于两个方向各自的缺额之积。
-/

@[expose] public section
namespace Erdos677.MirrorCost
open SpectrumBlock SpectrumMirror

def debt (x c : ℕ) := x / x.gcd c

def cost (m n k i : ℕ) :=
  debt ((m + n + k + 1) ^ 2 - gap (m - n) k i ^ 2) (budget (m - n) k i)

variable {x y t c m n k i a b z : ℕ}

theorem iff_mul (hc : 0 < c) : debt x c ∣ z ↔ x ∣ c * z :=
  Packets.outside_iff hc

theorem one (hc : 0 < c) : debt x c = 1 ↔ x ∣ c := by
  simpa using (iff_mul (x := x) (z := 1) hc)

theorem coprime (hx : 0 < x) (hd : x.gcd y ∣ c) :
    (debt x c).Coprime (debt y c) :=
  Nat.Coprime.of_dvd
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd))
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hd))
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hx))

theorem pair (hx : 0 < x) (ht : 0 < t) (hc : 0 < c) (he : y = x + t) (hd : t ∣ c) :
    debt ((x + y) ^ 2 - t ^ 2) (4 * t * c) = debt x c * debt y c := by
  have hg := Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y)
  rw [show y - x = t by omega] at hg
  have hn := coprime hx (hg.trans hd)
  have both (r : ℕ) : debt ((x + y) ^ 2 - t ^ 2) (4 * t * c) ∣ r ↔
      debt x c * debt y c ∣ r := by
    rw [iff_mul (by positivity : 0 < 4 * t * c),mul_assoc (4 * t),
      ← SpectrumPair.square hx he (dvd_mul_of_dvd_left hd r),← iff_mul hc,← iff_mul hc]
    exact ⟨fun h => hn.mul_dvd_of_dvd_of_dvd h.1 h.2,
      fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩
  exact Nat.dvd_antisymm ((both _).mpr dvd_rfl) ((both _).mp dvd_rfl)

theorem across (hx : x < a) :
    x.gcd (mass a b) = x.gcd (mass (a-x) (b-x)) := by
  apply Nat.dvd_antisymm
  · by_contra hn
    obtain ⟨q,hq,hd,hf⟩ := witness hn
    obtain ⟨ht,hu⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨z,hl,hr,hz⟩ := (hit (by omega : 0 < a) hq).mp hu
    exact hf (Nat.dvd_gcd ht ((Nat.dvd_sub hz ht).trans (entry (by omega) (by omega))))
  · by_contra hn
    obtain ⟨q,hq,hd,hf⟩ := witness hn
    obtain ⟨ht,hu⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨z,hl,hr,hz⟩ := (hit (by omega : 0 < a-x) hq).mp hu
    exact hf (Nat.dvd_gcd ht ((dvd_add hz ht).trans (entry (by omega) (by omega))))

theorem behind (ha : 0 < a) (hx : b < x) :
    x.gcd (mass a b) = x.gcd (mass (x-b) (x-a)) := by
  apply Nat.dvd_antisymm
  · by_contra hn
    obtain ⟨q,hq,hd,hf⟩ := witness hn
    obtain ⟨ht,hu⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨z,hl,hr,hz⟩ := (hit ha hq).mp hu
    exact hf (Nat.dvd_gcd ht ((Nat.dvd_sub ht hz).trans (entry (by omega) (by omega))))
  · by_contra hn
    obtain ⟨q,hq,hd,hf⟩ := witness hn
    obtain ⟨ht,hu⟩ := Nat.dvd_gcd_iff.mp hd
    obtain ⟨z,hl,hr,hz⟩ := (hit (by omega : 0 < x-b) hq).mp hu
    exact hf (Nat.dvd_gcd ht ((Nat.dvd_sub ht hz).trans (entry (by omega) (by omega))))

theorem exact (hm : n + k ≤ m) (hi : 1 ≤ i) (hk : i ≤ k) :
    cost m n k i =
      debt (n + i) (lcmInterval m k) * debt (m + (k + 1 - i)) (lcmInterval n k) := by
  have ht : gap (m-n) k i ∣ block (m-n) k i := by
    unfold gap block
    exact entry (by omega) (by omega)
  have hc : 0 < block (m-n) k i := positive (by omega : 0 < m-n+1-i) _
  have he : m+(k+1-i) = n+i+gap (m-n) k i := by unfold gap; omega
  have hh := pair (by omega : 0 < n+i) (by unfold gap; omega) hc he ht
  rw [show n+i+(m+(k+1-i)) = m+n+k+1 by omega] at hh
  unfold cost budget
  rw [hh]
  unfold debt
  rw [← convert,← convert,across (by omega : n+i < m+1),
    behind (by omega : 0 < n+1) (by omega : n+k < m+(k+1-i)),
    show m+1-(n+i) = m-n+1-i by omega,show m+k-(n+i) = m-n+k-i by omega,
    show m+(k+1-i)-(n+k) = m-n+1-i by omega,show m+(k+1-i)-(n+1) = m-n+k-i by omega]
  rfl

end Erdos677.MirrorCost
