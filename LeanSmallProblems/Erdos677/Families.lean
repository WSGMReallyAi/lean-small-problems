module

public import LeanSmallProblems.Erdos677.Coupled

/-!
# Erdős 677 无限观测与多方向覆盖阈值
-/

@[expose] public section
namespace Erdos677.Distribution
open Finset

/-- 对每个最高素数幂，允许位置紧、每一观测的可行集闭时，有限一致推出整体一致。 -/
theorem compact {ι τ : Type*} [TopologicalSpace ι] {N : ℕ} {c : ι → ℕ}
    {w : τ → ι → ℕ} {b : τ → ℕ} (hn : 0 < N)
    (hK : ∀ p ∈ N.primeFactors, IsCompact {i | p ^ N.factorization p ∣ c i})
    (hC : ∀ p ∈ N.primeFactors, ∀ a, IsClosed
      {i | (p ^ N.factorization p).gcd (b a) = (p ^ N.factorization p).gcd (w a i)})
    (h : ∀ s : Finset τ, joint N c (fun a : ↥s ↦ w a.val) (fun a ↦ b a.val)) :
    joint N c w b := by
  classical
  apply (joint_iff hn).mpr
  constructor
  · intro a
    exact ((joint_iff hn).mp (h {a})).1 ⟨a,mem_singleton_self a⟩
  intro p hp
  obtain ⟨i,hi,hw⟩ := (hK p hp).inter_iInter_nonempty _ (hC p hp) (by
    intro s
    obtain ⟨i,hi,hh⟩ := ((joint_iff hn).mp (h s)).2 p hp
    exact ⟨i,hi,Set.mem_iInter₂.mpr fun a ha ↦ hh ⟨a,ha⟩⟩)
  exact ⟨i,hi,fun a ↦ Set.mem_iInter.mp hw a⟩

end Erdos677.Distribution

namespace Erdos677.AffineLaw
open Finset Packets Period
open scoped Nat

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ

def Line.value (l : Line) (m n : ℕ) := (l.a * m + l.b * n + l.c).natAbs

def Line.share (l : Line) (m n k A B : ℕ) (z : ℕ × ℕ) :=
  (modulus m n k A B l.a l.b z).gcd (l.c - l.a * z.1 - l.b * z.2).natAbs

variable {ι : Type*} {m n k q A B : ℕ} {s : Finset ι} {L : ι → Line}

/-- 任何格集都可以使用不同方向的整除贡献。重合的直线允许重复计权。 -/
theorem cover_dvd {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (ha : 0 < A) (he : prodI m k * A = prodI n k * B)
    (hc : ∀ z ∈ S, packet m n k z ^ q ∣ ∏ i ∈ s, (L i).share m n k A B z) :
    Overlap.mass m n k S ^ q ∣ ∏ i ∈ s, (L i).value m n := by
  have h := prod_dvd_prod_of_dvd _ _ hc
  rw [prod_pow,prod_comm] at h
  exact h.trans (prod_dvd_prod_of_dvd _ _ fun i _ ↦ forced hs ha he (L i).a (L i).b (L i).c)

/-- 只要整个方向族在每一格都覆盖指定重数，就能对同一个起点给出乘积下界。 -/
theorem cover_bound (hk : 0 < k) (he : lcmInterval m k = lcmInterval n k)
    (hn : ∀ i ∈ s, 0 < (L i).value m n)
    (hc : ∀ z ∈ grid k, packet m n k z ^ q ∣
      ∏ i ∈ s, (L i).share m n k (coef n m k) (coef m n k) z) :
    (m + 1) ^ (k * q) ≤ ((k - 1)! * Nat.lcmUpto k) ^ q * ∏ i ∈ s, (L i).value m n := by
  have hd := cover_dvd Subset.rfl (coef_pos n m k) ((exact_ratio m n k).mp he) hc
  have hl := Nat.pow_le_pow_left (Packets.mass k hk he.dvd) q
  rw [pow_mul]
  rw [mul_pow] at hl
  exact hl.trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd (prod_pos hn) hd))

theorem threshold {C : ι → ℕ} (hk : 0 < k) (he : lcmInterval m k = lcmInterval n k)
    (hn : ∀ i ∈ s, 0 < (L i).value m n)
    (hu : ∀ i ∈ s, (L i).value m n ≤ C i * (m + 1))
    (hc : ∀ z ∈ grid k, packet m n k z ^ q ∣
      ∏ i ∈ s, (L i).share m n k (coef n m k) (coef m n k) z)
    (hq : #s ≤ k * q) :
    (m + 1) ^ (k * q - #s) ≤ ((k - 1)! * Nat.lcmUpto k) ^ q * ∏ i ∈ s, C i := by
  have ht := (cover_bound hk he hn hc).trans (Nat.mul_le_mul_left _ (prod_le_prod hu))
  rw [prod_mul_distrib,prod_const,← mul_assoc] at ht
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.succ_pos m) #s)
  rw [← pow_add,Nat.sub_add_cancel hq]
  exact ht

/-- 对某一方向，扣除已被选中格读到的公共部分，避免重复计算外部整除。 -/
def rest (x y : ℕ) := x / x.gcd y

private lemma combine {x y b : ℕ} (hy : 0 < y) (hx : x ∣ b) (hd : y ∣ b) :
    rest x y * y ∣ b := by
  have hg := Nat.gcd_pos_of_pos_right x hy
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [rest,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul_left _ (Nat.lcm_dvd hx hd)

/-- 任意区域、任意逐格重数、任意方向及同时给出的整除量。不要求完全覆盖。 -/
theorem combined {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (ha : 0 < A) (he : prodI m k * A = prodI n k * B)
    (e : ℕ × ℕ → ℕ) {b : ι → ℕ} (hb : ∀ i ∈ s, b i ∣ (L i).value m n) :
    let h := fun i z ↦ (L i).share m n k A B z
    (∏ z ∈ S, packet m n k z ^ e z) * (∏ i ∈ s, rest (b i) (∏ z ∈ S, h i z)) ∣
      (∏ z ∈ S, rest (packet m n k z ^ e z) (∏ i ∈ s, h i z)) *
        ∏ i ∈ s, (L i).value m n := by
  intro h
  have hd : (∏ z ∈ S, packet m n k z ^ e z) ∣
      (∏ z ∈ S, rest (packet m n k z ^ e z) (∏ i ∈ s, h i z)) *
        ∏ i ∈ s, ∏ z ∈ S, h i z := by
    rw [prod_comm (s := s),← prod_mul_distrib]
    apply prod_dvd_prod_of_dvd
    intro z hz
    have hy : 0 < ∏ i ∈ s, h i z := by
      have hp := packet_pos m n k (hs hz)
      exact prod_pos fun i _ ↦ Nat.gcd_pos_of_pos_left _
        (Nat.mul_pos hp (Nat.gcd_pos_of_pos_left _ hp))
    rw [mul_comm]
    exact (outside_iff hy).mp dvd_rfl
  have hl (i) (hi : i ∈ s) : rest (b i) (∏ z ∈ S, h i z) * (∏ z ∈ S, h i z) ∣
      (L i).value m n := by
    refine combine (prod_pos fun z hz ↦ ?_) (hb i hi) (forced hs ha he _ _ _)
    have hp := packet_pos m n k (hs hz)
    exact Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp (Nat.gcd_pos_of_pos_left _ hp))
  apply (Nat.mul_dvd_mul hd (dvd_refl _)).trans
  rw [mul_assoc,mul_comm (∏ i ∈ s, ∏ z ∈ S, h i z),← prod_mul_distrib]
  exact Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ hl)

/-- 将任意来源的区域乘积下界放入同一条联合排除式。 -/
theorem obstruction {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (ha : 0 < A) (he : prodI m k * A = prodI n k * B)
    {b : ι → ℕ} (hb : ∀ i ∈ s, b i ∣ (L i).value m n)
    (hn : ∀ i ∈ s, 0 < (L i).value m n)
    {X C : ℕ} (hx : X ≤ C * Overlap.mass m n k S) (q : ℕ) :
    let h := fun i z ↦ (L i).share m n k A B z
    X ^ q * (∏ i ∈ s, rest (b i) (∏ z ∈ S, h i z)) ≤
      C ^ q * ((∏ z ∈ S, rest (packet m n k z ^ q) (∏ i ∈ s, h i z)) *
        ∏ i ∈ s, (L i).value m n) := by
  intro h
  have hd := combined hs ha he (fun _ ↦ q) hb
  dsimp only at hd
  rw [prod_pow] at hd
  have hp (z) (hz : z ∈ S) : 0 < rest (packet m n k z ^ q) (∏ i ∈ s, h i z) := by
    have hu := pow_pos (packet_pos m n k (hs hz)) q
    exact Nat.div_pos (Nat.gcd_le_left _ hu) (Nat.gcd_pos_of_pos_left _ hu)
  have hv := Nat.le_of_dvd (Nat.mul_pos (prod_pos hp) (prod_pos hn)) hd
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hx q)).trans
  rw [mul_pow,mul_assoc]
  exact Nat.mul_le_mul_left _ hv

end Erdos677.AffineLaw
