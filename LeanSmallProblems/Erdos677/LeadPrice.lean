module

public import LeanSmallProblems.Erdos677.JetFirst

/-!
# 各阶首项的最小正代价和联合乘积

以 W 为格子的越界因子，b 为两侧约分缺额的距离。
给出有限误差模数下的全部首项，并证明各阶的乘积望远镜公式。
-/

@[expose] public section
namespace Erdos677.LeadPrice
open Finset Packets
open scoped Nat

def precision (W b r : ℕ) := (W ^ r).gcd (W * b)

def price (W b r : ℕ) := precision W b (r + 1) / precision W b r

variable {W b n r m k : ℕ}

theorem pos (h : 0 < W) (b r : ℕ) : 0 < precision W b r :=
  Nat.gcd_pos_of_pos_left _ (pow_pos h _)

theorem step (W b r : ℕ) : precision W b r ∣ precision W b (r + 1) :=
  Nat.gcd_dvd_gcd_of_dvd_left _ (pow_dvd_pow _ (Nat.le_succ _))

theorem recover (W b r : ℕ) :
    precision W b r * price W b r = precision W b (r + 1) :=
  Nat.mul_div_cancel' (step W b r)

theorem positive (h : 0 < W) (b r : ℕ) : 0 < price W b r := by
  have ht := pos h b (r + 1)
  rw [← recover] at ht
  exact Nat.pos_of_mul_pos_left ht

/-- 消去指定阶的参数后，能取到的所有首项正是最小代价的倍数。 -/
theorem exact (h : 0 < W) : precision W b (r + 1) ∣ W ^ r * n ↔ price W b r ∣ n := by
  have he : (precision W b (r + 1)).gcd (W ^ r) = precision W b r := by
    rw [precision,precision,Nat.gcd_comm _ (W ^ r), ← Nat.gcd_assoc,
      Nat.gcd_eq_left (pow_dvd_pow _ (Nat.le_succ _))]
  have hd : precision W b r ∣ W ^ r := Nat.gcd_dvd_left _ _
  have hc : Nat.Coprime (price W b r) (W ^ r / precision W b r) := by
    have := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right
      (precision W b (r + 1)) (pow_pos h r))
    rwa [he] at this
  constructor
  · intro ht
    rw [← recover] at ht
    apply hc.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left (pos h b r)).mp
    rwa [← mul_assoc, Nat.mul_div_cancel' hd]
  intro ht
  rw [← recover]
  exact Nat.mul_dvd_mul hd ht

theorem cost_le (h : 0 < W) (b r : ℕ) : price W b r ∣ W := by
  rw [← exact h,← pow_succ]
  exact Nat.gcd_dvd_left _ _

theorem next (h : 0 < W) (b r : ℕ) :
    price W b (r + 1) = W.gcd (b / (W ^ r).gcd b) := by
  have hp : 0 < (W ^ r).gcd b := Nat.gcd_pos_of_pos_left _ (pow_pos h _)
  have hc := Nat.coprime_div_gcd_div_gcd hp
  apply Nat.eq_of_mul_eq_mul_left (pos h b (r + 1))
  rw [recover,precision,precision,pow_succ' W (r + 1),pow_succ' W r,
    Nat.gcd_mul_left,Nat.gcd_mul_left,mul_assoc]
  congr 1
  have he : (W ^ r).gcd b * (W ^ r / (W ^ r).gcd b) = W ^ r :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : (W ^ r).gcd b * (b / (W ^ r).gcd b) = b :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  rw [← hc.gcd_mul_right_cancel W, ← Nat.gcd_mul_left, ← mul_assoc,
    mul_right_comm,he,hf,mul_comm W]

theorem telescope (W b r : ℕ) :
    ∏ i ∈ range r, price W b i = precision W b r := by
  induction r with
  | zero => simp [precision]
  | succ r ih => rw [prod_range_succ,ih,recover]

theorem first (h : 0 < W) (b : ℕ) : price W b 1 = W.gcd b := by
  simpa using next h b 0

theorem full (h : 0 < W) :
    price W b r = W ↔ W ^ r ∣ b := by
  constructor
  · intro he
    cases r with
    | zero => simp
    | succ r =>
      rw [next h] at he
      have hd : W ∣ b / (W ^ r).gcd b := by
        have hw := Nat.gcd_dvd_right W (b / (W ^ r).gcd b)
        rwa [he] at hw
      have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left b (pow_pos h r))
      have ht := hc.of_dvd_right hd
      have hf : W ^ r / (W ^ r).gcd b ∣ 1 :=
        (ht.pow_right r).dvd_of_dvd_mul_left (by
          rw [mul_one]
          exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
      have hg := Nat.mul_div_cancel' (Nat.gcd_dvd_left (W ^ r) b)
      rw [Nat.eq_one_of_dvd_one hf,mul_one] at hg
      rw [hg] at hd
      rw [pow_succ, ← Nat.dvd_div_iff_mul_dvd (show W ^ r ∣ b from hg ▸ Nat.gcd_dvd_right _ _)]
      exact hd
  intro hd
  apply Nat.eq_of_mul_eq_mul_left (pos h b r)
  rw [recover,precision,precision,pow_succ',Nat.gcd_eq_left (Nat.mul_dvd_mul_left _ hd),
    Nat.gcd_eq_left (dvd_mul_of_dvd_right hd _),mul_comm]

/-- 任意格集上的整数乘积，所有非零首项同时达到各自最小值时取等。 -/
theorem first_total {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k) (m n b : ℕ) :
    ∏ z ∈ S, price (packet m n k z) b 1 = (∏ z ∈ S, packet m n k z).gcd b := by
  have hc : (↑S : Set (ℕ × ℕ)).Pairwise
      (fun z w => (packet m n k z).Coprime (packet m n k w)) :=
    fun _ hz _ hw he => Packets.coprime m n le_rfl (hs hz) (hs hw) he
  rw [Distribution.gcd_product hc]
  exact prod_congr rfl fun z hz => first (packet_pos m n k (hs hz)) b

theorem all_orders (m n k b r : ℕ) :
    ∏ z ∈ grid k, price (packet m n k z) b r = price (JetStopping.mass m n k) b r := by
  have hc : (↑(grid k) : Set (ℕ × ℕ)).Pairwise
      (fun z w => (packet m n k z).Coprime (packet m n k w)) :=
    fun _ hz _ hw he => Packets.coprime m n le_rfl hz hw he
  have hh (t : ℕ) : ∏ z ∈ grid k, precision (packet m n k z) b t =
      precision (JetStopping.mass m n k) b t := by
    cases t with
    | zero => simp [precision]
    | succ t =>
      have hh : (↑(grid k) : Set (ℕ × ℕ)).Pairwise
          (fun z w => (packet m n k z ^ t).Coprime (packet m n k w ^ t)) :=
        fun _ hz _ hw he => ((hc hz hw he).pow_left t).pow_right t
      simp only [precision,pow_succ',Nat.gcd_mul_left,prod_mul_distrib]
      rw [← Distribution.gcd_product hh,prod_pow,JetStopping.mass]
  have hp : 0 < JetStopping.mass m n k := prod_pos fun _ hz => packet_pos m n k hz
  apply Nat.eq_of_mul_eq_mul_left (pos hp b r)
  rw [recover,← hh r,← prod_mul_distrib]
  simp only [recover]
  exact hh _

end Erdos677.LeadPrice
