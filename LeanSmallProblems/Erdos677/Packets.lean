module

public import LeanSmallProblems.Erdos677.Cuts

/-!
# Erdős 677 的互素因子及直线约束

从每格公因数中约去与 lcm(1,...,H) 的公因数。得到的整数两两互素，
且合并时总共只损失一个 lcm(1,...,H)。见 notes/erdos677-packets.md。
-/

@[expose] public section
namespace Erdos677.Packets
open Finset
open scoped Nat

def grid (k : ℕ) := Ioc 0 k ×ˢ Ioc 0 k

def cell (m n : ℕ) (z : ℕ × ℕ) := Nat.gcd (m + z.1) (n + z.2)

def packet (m n H : ℕ) (z : ℕ × ℕ) :=
  cell m n z / (cell m n z).gcd (Nat.lcmUpto H)

theorem packet_dvd (m n H : ℕ) (z : ℕ × ℕ) : packet m n H z ∣ cell m n z :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem cell_dvd (m n H : ℕ) (z : ℕ × ℕ) :
    cell m n z ∣ Nat.lcmUpto H * packet m n H z := by
  have h := Nat.mul_dvd_mul_right (Nat.gcd_dvd_right (cell m n z)
    (Nat.lcmUpto H)) (packet m n H z)
  unfold packet at h ⊢
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at h

theorem packet_pos {k : ℕ} (m n H : ℕ) {z : ℕ × ℕ} (hz : z ∈ grid k) :
    0 < packet m n H z := by
  have hx := (mem_Ioc.mp (mem_product.mp hz).1).1
  have h : 0 < cell m n z := Nat.gcd_pos_of_pos_left _ (by omega)
  exact Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h)

private lemma distinct {a i j k d : ℕ} (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hd : d ∣ a + i) (he : d ∣ a + j) (h : k < d) : i = j := by
  simp only [mem_Ioc] at hi hj
  rcases lt_trichotomy i j with h' | h' | h'
  · have := Nat.le_of_dvd (by omega : 0 < a + j - (a + i)) (Nat.dvd_sub he hd)
    omega
  · exact h'
  · have := Nat.le_of_dvd (by omega : 0 < a + i - (a + j)) (Nat.dvd_sub hd he)
    omega

theorem coprime {k H : ℕ} (m n : ℕ) (hk : k ≤ H) {z w : ℕ × ℕ}
    (hz : z ∈ grid k) (hw : w ∈ grid k) (hne : z ≠ w) :
    (packet m n H z).Coprime (packet m n H w) := by
  let d := (cell m n z).gcd (cell m n w)
  have hd : d ∣ cell m n z := Nat.gcd_dvd_left _ _
  have he : d ∣ cell m n w := Nat.gcd_dvd_right _ _
  have hx := (mem_Ioc.mp (mem_product.mp hz).1).1
  have hp : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (by omega))
  have hl : d ∣ Nat.lcmUpto H := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    apply dvd_lcmInterval hp
    by_contra! h
    have hh : k < d := by omega
    exact hne (Prod.ext (distinct (mem_product.mp hz).1 (mem_product.mp hw).1
      (hd.trans (Nat.gcd_dvd_left _ _)) (he.trans (Nat.gcd_dvd_left _ _)) hh)
      (distinct (mem_product.mp hz).2 (mem_product.mp hw).2
        (hd.trans (Nat.gcd_dvd_right _ _)) (he.trans (Nat.gcd_dvd_right _ _)) hh))
  exact Nat.Coprime.of_dvd
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hd hl))
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd he hl))
    (Nat.coprime_div_gcd_div_gcd hp)

theorem product_dvd {m n k H b : ℕ} (hk : k ≤ H) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) (hd : ∀ z ∈ S, packet m n H z ∣ b) :
    (∏ z ∈ S, packet m n H z) ∣ b :=
  prod_dvd_of_isRelPrime (fun _ hz _ hw he ↦ Nat.coprime_iff_isRelPrime.mp
    (coprime m n hk (hs hz) (hs hw) he)) hd

/-- 同一斜率的任意一条直线都有一个共同的整除上界。允许负系数。 -/
theorem line_dvd {m n k H : ℕ} {a b c : ℤ} (hk : k ≤ H) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) (hl : ∀ z ∈ S, a * z.1 + b * z.2 = c) :
    (∏ z ∈ S, packet m n H z) ∣ (a * m + b * n + c).natAbs := by
  apply product_dvd hk hs
  intro z hz
  have dx := (packet_dvd m n H z).trans (Nat.gcd_dvd_left _ _)
  have dy := (packet_dvd m n H z).trans (Nat.gcd_dvd_right _ _)
  have h : (packet m n H z : ℤ) ∣ a * m + b * n + c := by
    rw [← hl z hz, show a * m + b * n + (a * z.1 + b * z.2) =
      a * ((m : ℤ) + z.1) + b * ((n : ℤ) + z.2) by ring]
    exact dvd_add (dvd_mul_of_dvd_right (by exact_mod_cast dx) _)
      (dvd_mul_of_dvd_right (by exact_mod_cast dy) _)
  simpa using Int.natAbs_dvd_natAbs.mpr h

/-- 整张矩阵的乘积足以恢复除一个公共因子外的右段最小公倍数。 -/
theorem cover {m n k : ℕ} (H : ℕ) (hd : lcmInterval m k ∣ lcmInterval n k) :
    lcmInterval m k ∣ Nat.lcmUpto H * ∏ z ∈ grid k, packet m n H z := by
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  have he := Cross.recover ((dvd_lcmInterval hx₁ hx₂).trans hd)
  refine he.symm.dvd.trans (Finset.lcm_dvd ?_)
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  let z := (x - m,y - n)
  have hz : z ∈ grid k := mem_product.mpr ⟨mem_Ioc.mpr (by dsimp [z]; omega),
    mem_Ioc.mpr (by dsimp [z]; omega)⟩
  have eq : cell m n z = Nat.gcd x y := by
    simp only [cell,z,Nat.add_sub_of_le hx₁.le,Nat.add_sub_of_le hy₁.le]
  rw [← eq]
  exact (cell_dvd m n H z).trans (Nat.mul_dvd_mul_left _ (dvd_prod_of_mem _ hz))

theorem mass {m n k : ℕ} (H : ℕ) (hk : 0 < k)
    (hd : lcmInterval m k ∣ lcmInterval n k) :
    (m + 1) ^ k ≤ (k - 1)! * Nat.lcmUpto H * ∏ z ∈ grid k, packet m n H z := by
  have hp := Nat.mul_pos (Nat.lcmUpto_pos H)
    (prod_pos (s := grid k) fun _ hz ↦ packet_pos m n H hz)
  have hh := Cuts.subset_bound hk hp (m := m) Subset.rfl
    (fun _ hx ↦ (dvd_lcmInterval (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2).trans (cover H hd))
  rwa [Nat.card_Ioc,Nat.add_sub_cancel_left,← mul_assoc] at hh

theorem outside_iff {a b L : ℕ} (hL : 0 < L) :
    a / a.gcd L ∣ b ↔ a ∣ L * b := by
  have hg := Nat.gcd_pos_of_pos_right a hL
  constructor
  · intro h
    have hh := Nat.mul_dvd_mul (Nat.gcd_dvd_right a L) h
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)] at hh
  · intro h
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rwa [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

/-- 任意一组格的乘积精确等于该组公因数的最小公倍数去掉公共部分。 -/
theorem exact_product {m n k H : ℕ} (hk : k ≤ H) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) {A : ℕ} (ha : ∀ z ∈ S, cell m n z ∣ A)
    (hb : ∀ b : ℕ, (∀ z ∈ S, cell m n z ∣ b) → A ∣ b) :
    (∏ z ∈ S, packet m n H z) = A / A.gcd (Nat.lcmUpto H) := by
  have h := Nat.lcmUpto_pos H
  apply Nat.dvd_antisymm
  · apply product_dvd hk hs
    intro z hz
    exact (outside_iff h).mpr ((ha z hz).trans ((outside_iff h).mp dvd_rfl))
  · apply (outside_iff h).mpr
    apply hb
    intro z hz
    exact (outside_iff h).mp (dvd_prod_of_mem (packet m n H) hz)

theorem total {m n k H : ℕ} (hk : k ≤ H) (hd : lcmInterval m k ∣ lcmInterval n k) :
    (∏ z ∈ grid k, packet m n H z) =
      lcmInterval m k / (lcmInterval m k).gcd (Nat.lcmUpto H) := by
  apply Nat.dvd_antisymm _ ((outside_iff (Nat.lcmUpto_pos H)).mpr (cover H hd))
  apply product_dvd hk Subset.rfl
  intro z hz
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_product.mp hz).1
  have ha : cell m n z ∣ lcmInterval m k := (Nat.gcd_dvd_left _ _).trans
    (dvd_lcmInterval (by omega) (by omega))
  exact (outside_iff (Nat.lcmUpto_pos H)).mpr
    (ha.trans ((outside_iff (Nat.lcmUpto_pos H)).mp dvd_rfl))

private lemma scaled {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ∃ t : ℕ, 0 < t ∧ t ∣ Nat.lcmUpto k ∧
      prodI m k * t = (k - 1)! * lcmInterval m k := by
  obtain ⟨t,ht,hl,he⟩ := Cross.scale hk m
  refine ⟨t,ht,hl,?_⟩
  rw [he,prodI_eq_factorial_mul_choose,show k ! = k * (k - 1)! by
    simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k - 1)]
  ring

private lemma prod_strict {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m) :
    prodI n k < prodI m k := by
  apply (prodI_le_pow n k).trans_lt
  exact (Nat.pow_lt_pow_left (by omega : n + k < m + 1) hk.ne').trans_le (pow_le_prodI m k)

theorem prefix_dvd {m n k r l : ℕ} (hr : k ≤ r)
    (hd : lcmInterval m r ∣ lcmInterval n l) : lcmInterval m k ∣ lcmInterval n l := by
  apply dvd_trans _ hd
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  exact dvd_lcmInterval hl (by simp only [id]; omega)

/-- 单向整除已给出两个小系数。额外的整除商被吸收到较小系数。 -/
theorem small_ratio {m n k r : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hr : k ≤ r)
    (hd : lcmInterval m r ∣ lcmInterval n k) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ∣ Nat.lcmUpto k ∧
      prodI m k * a = prodI n k * b := by
  obtain ⟨q,hq⟩ := prefix_dvd hr hd
  obtain ⟨u,hu,_,he⟩ := scaled hk m
  obtain ⟨v,hv,hl,hf⟩ := scaled hk n
  have hp : 0 < q := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at hq
    exact (lcmInterval_pos _ _).ne' hq)
  have eq : prodI m k * (u * q) = prodI n k * v := by
    rw [← mul_assoc,he,hf,hq,mul_assoc]
  refine ⟨u * q,v,Nat.mul_pos hu hp,?_,hl,eq⟩
  by_contra! hh
  exact (Nat.mul_lt_mul_of_pos_right (prod_strict hk hm) hv).not_ge
    ((Nat.mul_le_mul_left _ hh).trans_eq eq)

/-- 右段多出哪怕一项，也有只依赖左长度的显式高度上界。 -/
theorem extra {m n k r : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hr : k < r)
    (hd : lcmInterval m r ∣ lcmInterval n k) : m + k + 1 < k * Nat.lcmUpto k := by
  obtain ⟨v,_,hl,hf⟩ := scaled hk n
  have hp := prod_dvd_factorial_mul_lcmInterval' (Nat.succ_pos k) m
  rw [Nat.succ_sub_one,prod_Ioc_eq_prodI,prodI] at hp
  have hq := hp.trans (Nat.mul_dvd_mul_left _ (prefix_dvd hr hd))
  have hh := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos k) (lcmInterval_pos _ _)) hq
  have he : k ! * lcmInterval n k = prodI n k * (k * v) := by
    rw [show k ! = k * (k - 1)! by
      simpa [Nat.sub_add_cancel hk] using Nat.factorial_succ (k - 1),mul_assoc,← hf]
    ring
  rw [he,mul_comm (m + k + 1)] at hh
  have hlt := Nat.mul_lt_mul_of_pos_right (prod_strict hk hm)
    (Nat.mul_pos hk (Nat.lcmUpto_pos k))
  exact Nat.lt_of_mul_lt_mul_left ((hh.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left k (Nat.le_of_dvd (Nat.lcmUpto_pos k) hl)))).trans_lt hlt)

end Erdos677.Packets
