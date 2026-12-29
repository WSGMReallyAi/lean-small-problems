module

public import LeanSmallProblems.Erdos677.JetGraph
public import LeanSmallProblems.Erdos677.QuotientCube
public import LeanSmallProblems.Erdos677.RoughGrid

/-!
# 从逐素数精度到指定一对起点的停止判定

输入是各素数处已换成指数的条件。给出有限的共同停止阶，包括表内
没有额外素数幂的情形。停止时可以返回相等，本文件不证明返回值恒否。
-/

@[expose] public section
namespace Erdos677.JetStopping
open Finset Packets PeakUnit PeakFamily Alignment.Sieve

variable {m n k D h q b : ℕ}

/-- 每格的每个有效素数幂按实际指数读出。 -/
def localAt (q b D h : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ e : ℕ, 0 < e → p ^ e ∣ q →
    p ^ (e * D + e * h) ∣ p ^ e * b

theorem local_iff (hq : 0 < q) (hh : 0 < h) :
    localAt q b D h ↔ q ^ (D + h - 1) ∣ b := by
  have he (p e : ℕ) (hp : p.Prime) :
      p ^ (e * D + e * h) ∣ p ^ e * b ↔ (p ^ e) ^ (D + h - 1) ∣ b := by
    conv_rhs =>
      rw [← Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e), ← pow_succ',
        Nat.sub_add_cancel (by omega : 1 ≤ D + h), ← pow_mul, mul_add]
  constructor
  · intro ht
    by_cases hb : b = 0
    · simp [hb]
    rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero _ hq.ne') hb]
    intro p hp
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    rcases Nat.eq_zero_or_pos (q.factorization p) with hz|hz
    · simp [hz]
    have hd := (he p _ hp).mp (ht p hp _ hz (Nat.ordProj_dvd q p))
    rw [← pow_mul] at hd
    exact (hp.pow_dvd_iff_le_factorization hb).mp hd
  intro hd p hp e _ hq'
  exact (he p e hp).mpr ((pow_dvd_pow_of_dvd hq' _).trans hd)

def mass (m n k : ℕ) := ∏ z ∈ grid k, packet m n k z

def joint (m n k D h : ℕ) :=
  ∀ z ∈ grid k, localAt (packet m n k z) (defect m n k) D h

theorem collapse (hh : 0 < h) :
    joint m n k D h ↔ mass m n k ^ (D + h - 1) ∣ defect m n k := by
  let e := D + h - 1
  let t := fun z => packet m n k z ^ e
  have ht : ∀ z ∈ grid k, t z ∣ packet m n k z ^ e := fun _ _ => dvd_rfl
  unfold mass
  rw [← Finset.prod_pow, ← passes_iff (e := fun _ => e) (t := t) (Subset.refl _) ht]
  unfold joint passes
  apply forall_congr'
  intro z
  apply forall_congr'
  intro hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  exact (local_iff (RoughGrid.packetPlus m n hi hj) hh).trans
    (PeakJet.digit_iff hi hj (ht _ hz)).symm

theorem compare (hh : 0 < h) : joint m n k D h ↔ allAt m n k (D + h - 1) := by
  have ht : ∀ z ∈ grid k, packet m n k z ^ (D + h - 1) ∣
      packet m n k z ^ (D + h - 1) := fun _ _ => dvd_rfl
  rw [collapse hh, allAt, passes_iff (Subset.refl _) ht,prod_pow,mass]

theorem nontrivial (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) : 1 < mass m n k := by
  have ht := PeakFamily.total m n k
  rw [← mass, common, ← he, Nat.gcd_self] at ht
  have h₁ := QuotientCube.upto hk
  have h₂ := QuotientCube.lower hk (by omega : k ≤ m)
  by_contra! h
  have := (Nat.mul_le_mul_left (Nat.lcmUpto k) h)
  rw [ht,mul_one] at this
  have := Nat.lcmUpto_pos k
  omega

theorem decisive (hh : 0 < h)
    (hb : max (gap m n k) (gap n m k) ≤ mass m n k ^ (D + h - 1)) :
    joint m n k D h ↔ lcmInterval m k = lcmInterval n k := by
  rw [collapse hh,defect,← HeightProbe.dist_zero_iff]
  refine ⟨fun hd => ?_,fun hz => by rw [hz]; exact dvd_zero _⟩
  by_contra! hn
  have := hb.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  have hm := Auxiliary.gap_pos m n k
  have hn' := Auxiliary.gap_pos n m k
  unfold Nat.dist at this
  omega

def stop (m n k : ℕ) := Nat.log (mass m n k) (max (gap m n k) (gap n m k)) + 1

/-- 真碰撞恰是此判定返回肯定的输入。有限停止本身不会消去这种输入。 -/
theorem stopping (hk : 0 < k) (hm : n + k ≤ m) :
    (1 < mass m n k ∧ joint m n k (stop m n k) 1) ↔
      lcmInterval m k = lcmInterval n k := by
  have hs (h : 1 < mass m n k) :
      joint m n k (stop m n k) 1 ↔ lcmInterval m k = lcmInterval n k := by
    apply decisive (by decide)
    rw [Nat.add_sub_cancel]
    exact (Nat.lt_pow_succ_log_self h _).le
  exact ⟨fun h => (hs h.1).mp h.2,fun he =>
    ⟨nontrivial hk hm he,(hs (nontrivial hk hm he)).mpr he⟩⟩

end Erdos677.JetStopping
