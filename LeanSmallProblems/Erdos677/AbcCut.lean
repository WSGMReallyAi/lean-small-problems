module

public import LeanSmallProblems.Erdos677.AbcInput
public import LeanSmallProblems.Erdos677.Profile

/-!
# 任意割的无重数根基与有效 abc

割内的公共格子在形成两个整数之前就消去。跨割格子的幂可以任意高，
根基只按实际出现的素数计一次。
-/

@[expose] public section
namespace Erdos677.AbcCut
open Finset MatrixLaw Overlap Period UniqueFactorizationMonoid AbcInput
variable {k m n U V W r K A X e f : ℕ} {I J : Finset ℕ}

def Supported (W U : ℕ) := ∀ p : ℕ, p.Prime → p ∣ U → p ∣ W

lemma support (hA : A ∣ Nat.lcmUpto k) (hL : Nat.lcmUpto k ∣ W) (hX : X ∣ W) :
    Supported W (A ^ f * (small m k I * X) ^ e) := by
  intro p hp hd
  rcases hp.dvd_or_dvd hd with h|h
  · exact (hp.dvd_of_dvd_pow h).trans (hA.trans hL)
  rcases hp.dvd_or_dvd (hp.dvd_of_dvd_pow h) with h|h
  · obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (m+i).gcd (Nat.lcmUpto k))).mp h
    exact hi.trans ((Nat.gcd_dvd_right _ _).trans hL)
  exact h.trans hX

lemma radical_bound {a b c : ℕ} (hw : 0 < W) (hu : Supported W U) (hv : Supported W V)
    (ha : a ∣ U) (hc : c ∣ V) :
    radical (a * b * c) ∣ radical W * b := by
  have h : radical (a * c) ∣ radical W := by
    apply (Nat.radical_dvd_iff (Nat.radical_pos _).ne').mpr
    rw [Nat.primeFactors_radical]
    intro p hp
    obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
    refine Nat.mem_primeFactors.mpr ⟨h₁, ?_, hw.ne'⟩
    rcases h₁.dvd_or_dvd h₂ with h|h
    · exact hu p h₁ (h.trans ha)
    exact hv p h₁ (h.trans hc)
  rw [mul_right_comm]
  exact radical_mul_dvd.trans (mul_dvd_mul h radical_dvd_self)

lemma oriented (hr : 0 < r) (hi : At r K) (hw : 0 < W)
    (hu : Supported W U) (hv : Supported W V) (hp : 0 < U) (hlt : U < V) :
    V ^ r * U.gcd V ≤ K ^ r * (radical W * (V - U)) ^ (r + 1) := by
  obtain ⟨a,b,c,d,ha,hb,he,hc,hd,eu,ev⟩ := AbcCenter.primitive hp hlt
  have h₁ : a ∣ U := eu.symm ▸ dvd_mul_right _ _
  have h₂ : c ∣ V := ev.symm ▸ dvd_mul_right _ _
  have hg : U.gcd V = d := by
    have hac : a.Coprime c := by rw [← he]; simpa using hc
    rw [eu, ev, Nat.gcd_mul_right, hac.gcd_eq_one, one_mul]
  have hrad : radical (a*b*c) ≤ radical W * b :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) hb) (radical_bound hw hu hv h₁ h₂)
  have hg' : V - U = b * d := by
    rw [ev, eu, ← he, add_mul, Nat.add_sub_cancel_left]
  rw [hg, hg', ev]
  calc
    _ = c^r * d^(r + 1) := by rw [mul_pow, pow_succ]; ring
    _ ≤ (K ^ r * (radical W * b) ^ (r + 1)) * d^(r + 1) :=
      Nat.mul_le_mul_right _ ((powered hr hi ha hb he hc).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad _)))
    _ = _ := by rw [← mul_assoc (radical W) b, mul_pow _ d]; ring

def outgoing (m n k : ℕ) (I J : Finset ℕ) :=
  mass m n k ((I ×ˢ Ioc 0 k) \ (I ×ˢ J))

def incoming (m n k : ℕ) (I J : Finset ℕ) :=
  mass m n k ((Ioc 0 k ×ˢ J) \ (I ×ˢ J))

def cost (m n k : ℕ) (I J : Finset ℕ) :=
  Nat.lcmUpto k * (outgoing m n k I J * incoming m n k I J)

def left (m n k e f : ℕ) (I J : Finset ℕ) :=
  coef n m k ^ f * (small m k I * outgoing m n k I J) ^ e

def right (m n k e f : ℕ) (I J : Finset ℕ) :=
  coef m n k ^ f * (small n k J * incoming m n k I J) ^ e

theorem ratio (hI : I ⊆ Ioc 0 k) (hJ : J ⊆ Ioc 0 k)
    (he : lcmInterval m k = lcmInterval n k) (e f : ℕ) :
    let T := mass m n k (I ×ˢ J)
    coef n m k ^ f * (∏ i ∈ I, (m+i)) ^ e = left m n k e f I J * T ^ e ∧
    coef m n k ^ f * (∏ j ∈ J, (n+j)) ^ e = right m n k e f I J * T ^ e := by
  obtain ⟨ha,hb⟩ := split_prod hI hJ he
  dsimp only [left, right, outgoing, incoming]
  rw [ha, hb, mul_pow, mul_pow (small n k J * _), mul_assoc, mul_assoc (coef m n k ^ f)]
  exact ⟨rfl,rfl⟩

lemma cost_pos (m n : ℕ) (hI : I ⊆ Ioc 0 k) (hJ : J ⊆ Ioc 0 k) :
    0 < cost m n k I J := by
  have pos {S} (hs : S ⊆ Packets.grid k) : 0 < mass m n k S :=
    prod_pos fun _ hz => Packets.packet_pos _ _ _ (hs hz)
  exact Nat.mul_pos (Nat.lcmUpto_pos _) (Nat.mul_pos
    (pos (Subset.trans sdiff_subset (product_subset_product hI (Subset.refl _))))
    (pos (Subset.trans sdiff_subset (product_subset_product (Subset.refl _) hJ))))

lemma small_pos (m : ℕ) (hI : I ⊆ Ioc 0 k) : 0 < small m k I :=
  prod_pos fun _ hi => Nat.gcd_pos_of_pos_left _ (by have := mem_Ioc.mp (hI hi); omega)

theorem joint (hr : 0 < r) (hi : At r K) (hk : 0 < k) (hm : n < m)
    (hI : I ⊆ Ioc 0 k) (hJ : J ⊆ Ioc 0 k)
    (hne : left m n k e f I J ≠ right m n k e f I J) :
    let u := left m n k e f I J
    let v := right m n k e f I J
    (max u v)^r * u.gcd v ≤
      K ^ r * (radical (cost m n k I J) * (max u v - min u v)) ^ (r + 1) := by
  have hw := cost_pos m n hI hJ
  have ht := squeeze (show m = n + (m-n) by omega) rfl (by omega) hk
  have hA : coef n m k * coef m n k ∣ Nat.lcmUpto k :=
    ht.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have hL : Nat.lcmUpto k ∣ cost m n k I J := dvd_mul_right _ _
  have hx : outgoing m n k I J ∣ cost m n k I J :=
    (dvd_mul_right _ _).trans (dvd_mul_left _ _)
  have hy : incoming m n k I J ∣ cost m n k I J :=
    (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have hu : Supported (cost m n k I J) (left m n k e f I J) :=
    support ((dvd_mul_right _ _).trans hA) hL hx
  have hv : Supported (cost m n k I J) (right m n k e f I J) :=
    support ((dvd_mul_left _ _).trans hA) hL hy
  dsimp only
  rcases lt_or_gt_of_ne hne with h|h
  · rw [max_eq_right h.le, min_eq_left h.le]
    exact oriented hr hi hw hu hv (Nat.mul_pos (pow_pos (coef_pos ..) _)
      (pow_pos (Nat.mul_pos (small_pos m hI) (Nat.pos_of_dvd_of_pos hx hw)) _)) h
  rw [max_eq_left h.le, min_eq_right h.le, Nat.gcd_comm]
  exact oriented hr hi hw hv hu (Nat.mul_pos (pow_pos (coef_pos ..) _)
    (pow_pos (Nat.mul_pos (small_pos n hJ) (Nat.pos_of_dvd_of_pos hy hw)) _)) h

end Erdos677.AbcCut
