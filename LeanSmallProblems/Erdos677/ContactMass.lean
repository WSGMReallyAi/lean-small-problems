module

public import LeanSmallProblems.Erdos677.ContactTotal

/-!
# 任意加权格族的统一幂界

一次固定任意格集与非负整数阶数。得到的常数对所有真实周期和高度通用。
只使用已经证明的次数二分、整数接触条件与互素分配。
-/

@[expose] public section
namespace Erdos677.ContactMass
open Finset Packets Period ContactCover ContactInfinity ContactCell Eliminate
noncomputable section

variable {A B k D m n H : ℕ} {S : Finset (ℕ × ℕ)} {e : ℕ × ℕ → ℕ}

def mass (m n k : ℕ) (S : Finset (ℕ × ℕ)) (e : ℕ × ℕ → ℕ) :=
  ∏ z ∈ S, packet m n k z ^ e z

lemma low (hm : m ≤ H) (hs : S ⊆ grid k) (n : ℕ) :
    mass m n k S e ≤ (H+k) ^ (∑ z ∈ S, e z) := by
  rw [mass,← prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro z hz
  have ht := mem_Ioc.mp (mem_product.mp (hs hz)).1
  have h := (packet_dvd m n k z).trans (Nat.gcd_dvd_left (m+z.1) (n+z.2))
  exact Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega) h).trans (by omega)) _

lemma fixed (hk : 0 < k) (ha : 0 < A) (hb : 0 < B)
    (hw : separates k A B k) (hs : S ⊆ grid k)
    (ht : (∑ z ∈ S, e z) < ∑ j ∈ range k, (D + 1 - j)) :
    ∃ C : ℕ, ∀ m n, 0 < m → n ≤ m → prodI m k * A = prodI n k * B →
      mass m n k S e ≤ C * m ^ D := by
  obtain ⟨G,hg,hl,hd,hj⟩ := ContactMatrix.simultaneous (A := A) (D := D) k hb
    (fun z : S => z.val.1) (fun z => z.val.2) (fun z => e z.val)
    (fun z => (mem_product.mp (hs z.property)).1)
    (fun z => (mem_product.mp (hs z.property)).2) (by simpa [← Finset.sum_attach S e] using ht)
  obtain ⟨H,hH⟩ := bounded hk ha hb hw hg hl
  let W := (B * price k) ^ S.sup e
  refine ⟨max ((H+k) ^ (∑ z ∈ S, e z)) (W * size G),fun m n hm hn he => ?_⟩
  by_cases hz : atPair m n G = 0
  · exact ((low (hH m n hm hn he hz) hs n).trans (le_max_left _ _)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hv : mass m n k S e ∣ W * (atPair m n G).natAbs := by
    apply prod_dvd_of_isRelPrime
    · exact fun z hz w hw hne => Nat.coprime_iff_isRelPrime.mp
        ((Packets.coprime m n le_rfl (hs hz) (hs hw) hne).pow _ _)
    intro z hz
    have hp := (hj m n he ⟨z,hz⟩).1
    rw [ContactMatrix.weight_scale k _ B] at hp
    apply (pow_dvd_pow_of_dvd (packet_dvd m n k z) (e z)).trans
    apply hp.trans
    apply Nat.mul_dvd_mul_right
    exact (pow_dvd_pow_of_dvd (Nat.mul_dvd_mul_left B
      (dvd_lcm (f := fun i => weight k i 1) (mem_product.mp (hs hz)).2)) (e z)).trans
        (pow_dvd_pow _ (le_sup hz))
  have hw' : 0 < W := pow_pos (Nat.mul_pos hb (price_pos _)) _
  apply (Nat.le_of_dvd (Nat.mul_pos hw' (Int.natAbs_pos.mpr hz)) hv).trans
  apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right _ _))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (estimate hm le_rfl hn hd)

theorem weighted (hk : 0 < k) (hs : S ⊆ grid k)
    (ht : (∑ z ∈ S, e z) < ∑ j ∈ range k, (D + 1 - j)) :
    ∃ C : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k →
      mass m n k S e ≤ C * m ^ D := by
  obtain ⟨H,hH⟩ := RootSplit.beyond hk
  let I := Ioc 0 (Nat.lcmUpto k)
  have get (x : ↥(I ×ˢ I)) : ∃ C : ℕ, separates k x.val.1 x.val.2 k →
      ∀ m n, 0 < m → n ≤ m → prodI m k * x.val.1 = prodI n k * x.val.2 →
        mass m n k S e ≤ C * m ^ D := by
    by_cases h : separates k x.val.1 x.val.2 k
    · obtain ⟨u,v⟩ := mem_product.mp x.property
      obtain ⟨C,hC⟩ := fixed hk (mem_Ioc.mp u).1 (mem_Ioc.mp v).1 h hs ht
      exact ⟨C,fun _ => hC⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose f hf using get
  refine ⟨max ((H+k) ^ (∑ z ∈ S, e z)) (univ.sup f),fun m n hm he => ?_⟩
  have hp : 0 < m := by omega
  rcases le_or_gt m H with hh|hh
  · exact ((low hh hs n).trans (le_max_left _ _)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have ha := Period.strict hk hm he
  have hb := Nat.le_of_dvd (Nat.lcmUpto_pos _) (ContactFactors.period_dvd hk
    (show k ≤ m-n by omega) n)
  have hv := hH n (m-n) (by omega) (by rwa [Nat.add_sub_of_le (by omega : n ≤ m)])
    (by omega)
  rw [Nat.add_sub_of_le (by omega : n ≤ m)] at hv hb
  let x : ↥(I ×ˢ I) := ⟨(coef n m k,coef m n k),mem_product.mpr
    ⟨mem_Ioc.mpr ⟨coef_pos ..,ha.le.trans hb⟩,mem_Ioc.mpr ⟨coef_pos ..,hb⟩⟩⟩
  exact (hf x hv m n hp (by omega) ((exact_ratio ..).mp he)).trans
    (Nat.mul_le_mul_right _ ((le_sup (f := f) (mem_univ x)).trans (le_max_right _ _)))

end
end Erdos677.ContactMass
