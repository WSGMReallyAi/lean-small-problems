module

public import LeanSmallProblems.Erdos677.DirectionCost
public import LeanSmallProblems.Erdos677.SieveGrowth
public import LeanSmallProblems.Erdos677.GapFamily
public import LeanSmallProblems.Erdos677.Exclusive

/-!
# 任意长度的高度二择一与充分大长度的统一下界

显式的二择一不使用素数间隔。用 Mathlib 的弱素数定理去掉固定的线性分支后，
得到充分大长度上的平方对数下界。只用右段最小公倍数整除左段。
-/

@[expose] public section
namespace Erdos677.Alignment.Sieve
open Filter Auxiliary

variable {m n k b B e J : ℕ}

private theorem small (hk : 0 < k) (hm : k ≤ m) (hB : B * k ≤ 3 * m)
    (hb : 0 < B) (he : 4 * e ≤ 3 * k)
    (h : (m + 1) ^ k ≤ (k * J) ^ k * (4 ^ (b * k) * (3 * B) ^ e)) :
    m ≤ 729 * 4 ^ (4 * b) * k * J ^ 4 := by
  have hp : 0 < m := by omega
  have hs : m^4 ≤ (k*J)^4 * (4^(4*b) * (3*B)^3) := by
    apply (Nat.pow_le_pow_iff_left hk.ne').mp
    calc
      _ ≤ ((k*J)^k * (4^(b*k) * (3*B)^e))^4 := by
        rw [← pow_mul,mul_comm 4 k,pow_mul]
        exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.le_succ m) k).trans h) _
      _ = ((k*J)^4)^k * ((4^(4*b))^k * (3*B)^(4*e)) := by
        simp only [mul_pow,← pow_mul]
        ring_nf
      _ ≤ ((k*J)^4)^k * ((4^(4*b))^k * (3*B)^(3*k)) := by
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by positivity) he))
      _ = _ := by rw [pow_mul (3*B),← mul_pow,← mul_pow]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 3)
  calc
    m * m^3 = m^4 := by ring
    _ ≤ _ := hs
    _ = k * J^4 * 4^(4*b) * (3*(B*k))^3 := by ring
    _ ≤ k * J^4 * 4^(4*b) * (3*(3*m))^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hB) 3)
    _ = _ := by ring

def common (m n k : ℕ) := (lcmInterval m k).gcd (lcmInterval n k)

theorem exact_sieve (m n k h s t : ℕ) :
    sieve m n k h (pairs m n k h s t) = (Nat.lcmUpto h).lcm (Exclusive.N m n k s t) := by
  apply Nat.dvd_antisymm
  · rw [Sieve.exact,← Exclusive.N_iff]
    exact ⟨Nat.dvd_lcm_left _ _,Nat.dvd_lcm_right _ _⟩
  rw [Nat.lcm_dvd_iff,Exclusive.N_iff,← Sieve.exact]

theorem common_le {h : ℕ} (hh : k ≤ h) :
    common m n k ≤ 4 ^ h * ∏ z ∈ pairs m n k h 0 1, factor m n k h z := by
  apply le_trans _ (sieve_le hh)
  apply Nat.le_of_dvd (sieve_pos _ _ _ _ _)
  rw [exact_sieve]
  have hn : Exclusive.aligned m n k 0 1 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hz,he⟩ := Finset.mem_filter.mp hz
    have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hz).1).1
    simp only [one_mul,zero_mul] at he
    omega
  rw [Exclusive.N,hn,Finset.sdiff_empty,Packets.grid, MatrixLaw.rectangle m n
    (Finset.Subset.refl _) (Finset.Subset.refl _),MatrixLaw.full,MatrixLaw.full]
  exact Nat.dvd_lcm_right _ _

/-- 只用共同部分的下界，允许损失 J 的 k 次幂。 -/
theorem tolerant (hk : 8 ≤ k) (hm : n + k ≤ m) (hb : 16 ≤ b)
    (hd : (m + 1) ^ k ≤ (k * J) ^ k * common m n k) :
    m ≤ 729 * 4 ^ (4 * b) * k * J ^ 4 ∨ (b * k) ^ 2 < 32 * (m + k) := by
  by_cases hu : (b*k)^2 < 32*(m+k)
  · exact Or.inr hu
  left
  let B := m / k + 2
  have hp : 0 < k := by omega
  have hh : 16*k ≤ b*k := Nat.mul_le_mul_right _ hb
  have hlo : m + k ≤ B * k := by
    have := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (m/k))
    unfold B
    rw [add_mul]
    rw [Nat.succ_eq_add_one,add_mul,one_mul] at this
    omega
  have hhi : B * k ≤ 3*m := by
    unfold B
    rw [add_mul,mul_comm (m/k)]
    have := Nat.mul_div_le m k
    omega
  have ht := budget (S := pairs m n k (b*k) 0 1) hk hh (le_of_not_gt hu)
    (fun _ hz ↦ valid_pair hm hz)
  apply small hp (by omega) hhi (by unfold B; positivity) ht
  exact hd.trans (Nat.mul_le_mul_left _ ((common_le (by omega : k ≤ b*k)).trans
    (Nat.mul_le_mul_left _ (product_bound hp hlo (fun _ hz ↦ valid_pair hm hz)))))

theorem lower (m : ℕ) (hk : 0 < k) : (m + 1) ^ k ≤ k ^ k * lcmInterval m k := by
  have ht := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) (lcmInterval_pos m k))
    (prod_dvd_factorial_mul_lcmInterval' hk m)
  rw [prod_Ioc_eq_prodI] at ht
  exact ((pow_le_prodI m k).trans ht).trans (Nat.mul_le_mul_right _
    ((Nat.factorial_le (Nat.sub_le k 1)).trans k.factorial_le_pow))

/-- 即使把右段中缺失的指数层合并成一个整数，它也必须超过 J^k。 -/
theorem deficit (hk : 8 ≤ k) (hm : n + k ≤ m) (hb : 16 ≤ b)
    (hl : 729 * 4 ^ (4 * b) * k * J ^ 4 < m) (hu : 32 * (m + k) ≤ (b * k) ^ 2) :
    J ^ k < lcmInterval m k / common m n k := by
  by_contra! hn
  apply hl.not_ge
  apply Or.resolve_right (tolerant hk hm hb ?_) hu.not_gt
  apply (lower m (by omega : 0 < k)).trans
  rw [mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  exact (Nat.div_mul_cancel (Nat.gcd_dvd_left (lcmInterval m k)
    (lcmInterval n k))).ge.trans (Nat.mul_le_mul_right _ hn)

/-- 对所有参数 b 同时成立，显式门槛不调用弱素数定理。 -/
theorem alternative : Dichotomy := by
  intro m n k b hk hm hd hb
  have he : (m + 1)^k ≤ (k * 1)^k * common m n k := by
    rw [common,Nat.gcd_eq_left hd,mul_one]
    exact lower _ (by omega)
  simpa only [one_pow,mul_one] using tolerant hk hm hb he

theorem uniform :
    ∀ᶠ k : ℕ in atTop, ∀ m n : ℕ, n + k ≤ m →
      lcmInterval m k ∣ lcmInterval n k → (Nat.log 256 k * k) ^ 2 < 32 * (m + k) :=
  growth alternative

/-- 统一排除高度带中的所有候选，直接给出行列式正下界。 -/
theorem nonzero {C D : ℕ} (hk : 8 ≤ k) (hm : n + k ≤ m)
    (hp : prodI m k * C = prodI n k * D) (hc : C.Coprime D)
    (hb : 16 ≤ b) (hl : 729 * 4 ^ (4 * b) * k < m)
    (hu : 32 * (m + k) ≤ (b * k) ^ 2) : 0 < delta m n k C D := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,zero_iff hp hc]
  intro he
  exact (alternative hk hm he.dvd hb).elim hl.not_ge hu.not_gt

/-- 上一轮几何漏网族中的参数同时具有下界和上界。 -/
theorem gap_bounds :
    ∀ᶠ k : ℕ in atTop, ∀ b : ℕ,
      let q := (b + 1) * k
      let n := (b + 1) * q
      let m := (b + 2) * q
      lcmInterval m k ∣ lcmInterval n k →
        k * (Nat.log 256 k)^2 < 32 * ((b+1)*(b+2)+1) ∧ b+1 < 4^(k-1) := by
  filter_upwards [uniform,eventually_ge_atTop 2] with k hg hk
  intro b q n m hd
  have hm : n+k ≤ m := by unfold m n q; nlinarith
  refine ⟨?_,GapFamily.cutoff hk hd⟩
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  calc
    _ = (Nat.log 256 k * k)^2 := by ring
    _ < _ := hg m n hm hd
    _ = _ := by unfold m q; ring

end Erdos677.Alignment.Sieve
