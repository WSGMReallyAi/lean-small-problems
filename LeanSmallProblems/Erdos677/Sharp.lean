module

public import LeanSmallProblems.Erdos677.Lock

/-!
# 给定逐格下界时的双侧高度判据

用周期损耗和两个区间乘积判定给定矩阵是否完全实现且两段相等。
只要求逐格整除，大小条件会排除全部多出的因子。
-/

@[expose] public section
namespace Erdos677.Height.Plan
open Finset Packets Signal Period
variable {k m n : ℕ} {U : Plan k}

def contains (U : Plan k) (m n : ℕ) :=
  ∀ z ∈ grid k, (cell m n z).gcd (Nat.lcmUpto k) * U.u z ∣ cell m n z

def small (U : Plan k) (m n : ℕ) :=
  prodI m k * prodI n k < 2 * (loss m k * loss n k * (Nat.lcmUpto k * U.W) ^ 2)

theorem contains_iff : U.contains m n ↔ ∀ z ∈ grid k, U.u z ∣ packet m n k z := by
  simp only [contains,packet,Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _)]

theorem sandwich (h : U.contains m n) :
    Nat.lcmUpto k * U.W ∣ (lcmInterval m k).gcd (lcmInterval n k) := by
  rw [← full_mass]
  exact Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_dvd _ _ (contains_iff.mp h))

lemma two_sided {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hd : c ∣ a) (he : c ∣ b) (hl : a * b < 2 * c ^ 2) : a = c ∧ b = c := by
  rw [sq,← mul_assoc] at hl
  constructor
  · exact Nat.eq_of_dvd_of_lt_two_mul ha.ne' hd (Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul_left a (Nat.le_of_dvd hb he)).trans_lt hl))
  · rw [mul_comm a b] at hl
    exact Nat.eq_of_dvd_of_lt_two_mul hb.ne' he (Nat.lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul_left b (Nat.le_of_dvd ha hd)).trans_lt hl))

theorem sharp (h : U.contains m n) :
    U.small m n ↔ U.realizes m n ∧ lcmInterval m k = lcmInterval n k := by
  have hp := Nat.mul_pos (loss_pos m k) (loss_pos n k)
  unfold small
  rw [← recover,← recover,mul_mul_mul_comm,
    show 2 * (loss m k * loss n k * (Nat.lcmUpto k * U.W) ^ 2) =
      loss m k * loss n k * (2 * (Nat.lcmUpto k * U.W) ^ 2) by ring,
    mul_lt_mul_iff_right₀ hp]
  constructor
  · intro hl
    obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp (sandwich h)
    obtain ⟨h₁,h₂⟩ := two_sided (lcmInterval_pos _ _) (lcmInterval_pos _ _) ha hb hl
    have hw : total m n k = U.W := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.lcmUpto_pos k)
      rw [Signal.total,full_mass,h₁,h₂,Nat.gcd_self]
    refine ⟨?_,h₁.trans h₂.symm⟩
    have hh : ∀ z ∈ grid k, U.u z ≤ packet m n k z :=
      fun z hz ↦ Nat.le_of_dvd (packet_pos _ _ _ hz) (contains_iff.mp h z hz)
    intro z hz
    by_contra hn
    have ht : U.W < total m n k :=
      prod_lt_prod₀ U.pos hh ⟨z,hz,lt_of_le_of_ne (hh z hz) (Ne.symm hn)⟩
    exact ht.ne hw.symm
  · rintro ⟨hu,he⟩
    have ht : Nat.lcmUpto k * U.W = lcmInterval n k := by
      rw [← total_eq hu,Signal.total,full_mass,he,Nat.gcd_self]
    rw [ht,he,← sq]
    have := pow_pos (lcmInterval_pos n k) 2
    omega

def passes (U : Plan k) :=
  U.left + k ≤ U.right ∧ U.contains U.right U.left ∧ U.small U.right U.left

/-- 只读两侧的周期损耗、乘积和格子的整除下界，无需直接比较区间最小公倍数。 -/
theorem inverse (hk : 0 < k) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.realizes m n ∧ P m n ∧ lcmInterval m k = lcmInterval n k) ↔
      U.passes ∧ P U.right U.left := by
  constructor
  · rintro ⟨m,n,hm,hu,hp,he⟩
    obtain ⟨rfl,rfl⟩ := unique hk hm hu (large_of_eq hk he)
    have hc : U.contains U.right U.left := contains_iff.mpr fun z hz ↦ (hu z hz).symm.dvd
    exact ⟨⟨hm,hc,(sharp hc).mpr ⟨hu,he⟩⟩,hp⟩
  · rintro ⟨⟨hm,hc,hl⟩,hp⟩
    obtain ⟨hu,he⟩ := (sharp hc).mp hl
    exact ⟨_,_,hm,hu,hp,he⟩

theorem obstruction : StatementFC ↔ ∀ k, 0 < k → ∀ U : Plan k, ¬ U.passes := by
  constructor
  · intro h k hk U hp
    obtain ⟨m,n,hm,_,_,he⟩ := (inverse hk fun _ _ ↦ True).mpr ⟨hp,trivial⟩
    exact h m n k hk hm he
  · intro h m n k hk hm he
    exact h k hk (actual m n k) ((inverse hk fun _ _ ↦ True).mp
      ⟨m,n,hm,actual_spec m n k,trivial,he⟩).1

end Erdos677.Height.Plan
