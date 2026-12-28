module

public import LeanSmallProblems.Erdos677.ContactMatrix
public import LeanSmallProblems.Erdos677.QuotientSquare

/-!
# 间距的任意真子集覆盖

不预先分配素因子。用所有指定位置公因数的最小公倍数衡量覆盖量。
k 个位置缺任意一个时，一次选取 k(k-1)/2+1 阶已足够。
-/

@[expose] public section
namespace Erdos677.ContactCover
open Finset ContactCell Eliminate WindowValuation
noncomputable section

variable {k A B d n h : ℕ} {S : Finset ℕ}

def order (k : ℕ) := k * (k-1) / 2 + 1
def price (k : ℕ) := (Ioc 0 k).lcm (fun i => weight k i 1)
def covered (n d : ℕ) (S : Finset ℕ) := carrier d (fun i => n+i) S

theorem price_pos (k : ℕ) : 0 < price k :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ => (weight_pos (by decide)).ne')

theorem room (hs : #S < k) :
    #S * order k < ∑ j ∈ range k, (order k - 1 + 1 - j) := by
  let t := k * (k - 1) / 2
  have ht : (∑ j ∈ range k, (t+1-j)) + t ≥ k * (t+1) := by
    calc
      _ = (∑ j ∈ range k, (t+1-j)) + ∑ j ∈ range k, j := by rw [sum_range_id]
      _ = ∑ j ∈ range k, (t+1-j+j) := (sum_add_distrib ..).symm
      _ ≥ ∑ _ ∈ range k, (t+1) := sum_le_sum fun _ _ => by omega
      _ = _ := by simp
  have hh := Nat.mul_le_mul_right (t+1) (show #S + 1 ≤ k from hs)
  rw [add_mul,one_mul] at hh
  change #S * (t+1) < ∑ j ∈ range k, (t+1-1+1-j)
  simp only [Nat.add_sub_cancel]
  omega

theorem full_cost (k h : ℕ) : (∑ j ∈ range k, (h - j)) ≤ k * h := by
  calc
    _ ≤ ∑ _ ∈ range k, h := sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = _ := by simp

theorem join {z : ℕ} (hd : 0 < d) (hs : S ⊆ Ioc 0 k)
    (hh : ∀ i ∈ S, d.gcd (n + i) ^ h ∣ weight k i 1 ^ h * z) :
    covered n d S ^ h ∣ price k ^ h * z := by
  have eq : covered n d S = Factors.capacity d (S.image (fun i => n+i)) := by
    rw [Factors.capacity,lcm_image]
    rfl
  rw [eq,Factors.power_iff hd]
  intro y hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact (hh i hi).trans (Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd
    (Finset.dvd_lcm (f := fun i => weight k i 1) (hs hi)) h) z)

theorem construct {w : ℕ} (hb : 0 < B) (hc : A.Coprime B) (hs : S ⊆ Ioc 0 k) (ht : #S < w) :
    ∃ G : Bi, G ≠ 0 ∧ G.natDegree < w ∧ degreeBound G (order w - 1) ∧
      ∀ n d, 0 < d → prodI (n+d) k * A = prodI n k * B →
        covered n d S ^ order w ∣ price k ^ order w * (atPair (n+d) n G).natAbs := by
  have h : (∑ _ : S, order w) < ∑ j ∈ range w, (order w - 1 + 1 - j) := by
    simpa using room ht
  obtain ⟨G,hg,hy,hd,hj⟩ := ContactMatrix.diagonal w hb hc (fun i : S => i.val)
    (fun _ => order w) (fun i => hs i.property) h
  exact ⟨G,hg,hy,hd,fun n d hd' he => join hd' hs fun i hi => hj n d he ⟨i,hi⟩⟩

end
end Erdos677.ContactCover
