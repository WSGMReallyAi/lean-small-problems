module

public import LeanSmallProblems.Erdos677.SlopeProbe

/-!
# 删去对齐项后的联合整除

沿既约方向 s/t 对齐的两项为 sz,tz。保留其共同参数的整个连续区间，
用实际周期损耗和该区间的最大公因数代替单独的阶乘估计。
参照 Kapre, Separation and prime powers in disjoint blocks with equal least
common multiples, Lemma 3。这里只用库内定理。
-/

@[expose] public section
namespace Erdos677.Alignment
open Finset Period
open scoped Nat

variable {m n k s t u a H N : ℕ}

def start (m n s t : ℕ) := max (m/s) (n/t)

def count (m n k s t : ℕ) := min ((m+k)/s) ((n+k)/t) - start m n s t

def off (m k s u a : ℕ) := Ioc m (m+k) \ (Ioc u (u+a)).image (s * ·)

theorem hit {z : ℕ} (hs : 0 < s) (ht : 0 < t)
    (hu : u = start m n s t) (ha : a = count m n k s t) :
    z ∈ Ioc u (u + a) ↔ s*z ∈ Ioc m (m+k) ∧ t*z ∈ Ioc n (n+k) := by
  simp only [mem_Ioc,← mul_comm z,← Nat.div_lt_iff_lt_mul hs,← Nat.div_lt_iff_lt_mul ht,
    ← Nat.le_div_iff_mul_le hs,← Nat.le_div_iff_mul_le ht]
  unfold count at ha
  unfold start at ha hu
  omega

theorem split (hs : 0 < s) (hi : ∀ z ∈ Ioc u (u + a), s * z ∈ Ioc m (m + k)) :
    #(off m k s u a) = k-a ∧
    prodI m k = ((∏ x ∈ off m k s u a, x) * s^a) * prodI u a := by
  have hj : Set.InjOn (s * ·) ↑(Ioc u (u+a)) :=
    fun _ _ _ _ he ↦ Nat.eq_of_mul_eq_mul_left hs he
  have h : (Ioc u (u+a)).image (s * ·) ⊆ Ioc m (m+k) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hi z hz
  unfold off
  constructor
  · rw [card_sdiff_of_subset h,card_image_of_injOn hj]
    simp
  rw [← prod_Ioc_eq_prodI,← prod_sdiff (f := fun x ↦ x) h,prod_image hj]
  rw [prod_mul_distrib (f := fun _ ↦ s) (g := fun z : ℕ ↦ z),
    prod_const,Nat.card_Ioc,Nat.add_sub_cancel_left,prod_Ioc_eq_prodI,mul_assoc]

/-- 每个右段素数幂只需由 N 或左段的其中一方承担。 -/
def shared (m n k N : ℕ) :=
  ∀ p e : ℕ, p.Prime → p^e ∣ lcmInterval m k → p^e ∣ N ∨ p^e ∣ lcmInterval n k

theorem shared_of_dvd (N : ℕ) (hd : lcmInterval m k ∣ lcmInterval n k) : shared m n k N :=
  fun _ _ _ h ↦ .inr (h.trans hd)

/-- 右段最小公倍数的所有素数幂，必须由非对齐部分或共同参数区间承载。 -/
theorem cover (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hu : u = start m n s t) (ha : a = count m n k s t)
    (hd : shared m n k N)
    (ho : ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k), t * x ≠ s * y → x.gcd y ∣ N) :
    lcmInterval m k ∣ N.lcm (lcmInterval u a) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hdv
  rcases hd p e hp hdv with h | h
  · exact h.trans (Nat.dvd_lcm_left _ _)
  by_cases he : e = 0
  · simp [he]
  obtain ⟨x,hx,h₁⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hdv
  obtain ⟨y,hy,h₂⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) h
  apply (Nat.dvd_gcd h₁ h₂).trans
  by_cases he : t*x = s*y
  · obtain ⟨z,rfl⟩ := hc.dvd_of_dvd_mul_left (show s ∣ t*x by rw [he]; exact dvd_mul_right _ _)
    have hz : t*z = y := Nat.eq_of_mul_eq_mul_left hs (by rw [mul_left_comm,he])
    subst y
    obtain ⟨hz₁,hz₂⟩ := mem_Ioc.mp ((hit hs ht hu ha).mpr ⟨hx,hy⟩)
    rw [Nat.gcd_mul_right,hc.gcd_eq_one,one_mul]
    exact (dvd_lcmInterval hz₁ hz₂).trans (Nat.dvd_lcm_right _ _)
  exact (ho x hx y hy he).trans (Nat.dvd_lcm_left _ _)

/-- 低层损耗在以零起始的同长区间取整除意义下的最小值。 -/
theorem minimal_loss (u a : ℕ) : loss 0 a ∣ loss u a := by
  rw [← Nat.factorization_prime_le_iff_dvd (loss_pos _ _).ne' (loss_pos _ _).ne']
  intro p hp
  rw [layers 0 hp le_rfl,layers u hp le_rfl]
  apply sum_le_sum
  intro i _
  unfold extra
  rw [zero_add,Nat.zero_div,Nat.add_div (a := u) (pow_pos hp.pos i)]
  omega

def saving (u a N : ℕ) := loss u a * N.gcd (lcmInterval u a)

theorem factorial_dvd (hn : Nat.lcmUpto a ∣ N) : a ! ∣ saving u a N := by
  have he := recover 0 a
  rw [lcmInterval_zero_eq_lcmUpto,prodI_eq_factorial_mul_choose,zero_add,
    Nat.choose_self,mul_one] at he
  rw [← he]
  exact Nat.mul_dvd_mul (minimal_loss u a) (Nat.dvd_gcd hn (Signal.base_dvd _ _))

theorem trimmed {v : ℕ} (h : prodI m k = v * prodI u a)
    (hc : lcmInterval m k ∣ N.lcm (lcmInterval u a)) :
    v * saving u a N ∣ loss m k * N := by
  apply Nat.dvd_of_mul_dvd_mul_right (lcmInterval_pos u a)
  calc
    _ = prodI m k * N.gcd (lcmInterval u a) := by
      rw [h,← recover u a]; unfold saving; ring
    _ ∣ loss m k * (N.gcd (lcmInterval u a) * N.lcm (lcmInterval u a)) := by
      rw [← recover m k,mul_assoc,mul_comm (lcmInterval m k)]
      exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hc)
    _ = _ := by rw [Nat.gcd_mul_lcm,mul_assoc]

theorem loss_dvd (hk : 0 < k) (m : ℕ) : loss m k ∣ (k-1)! := by
  have h := prod_dvd_factorial_mul_lcmInterval' hk m
  rw [prod_Ioc_eq_prodI,← recover] at h
  exact Nat.dvd_of_mul_dvd_mul_right (lcmInterval_pos _ _) h

theorem scaled_loss (hk : 0 < k) (m n : ℕ) :
    coef n m k * loss m k ∣ (k - 1)! := by
  have h : coef n m k * loss m k = (loss n k).lcm (loss m k) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left (loss m k) (loss_pos n k))
    rw [Nat.gcd_mul_lcm,← mul_assoc,coef,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  exact h.dvd.trans (Nat.lcm_dvd (loss_dvd hk _) (loss_dvd hk _))

def tailProd (m k s u a : ℕ) := (∏ x ∈ off m k s u a, x) * s^a

/-- 不要求 N 形如最小公倍数，只需吸收所有非对齐格的公因数。 -/
theorem exact_cut (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hu : u = start m n s t) (ha : a = count m n k s t)
    (hd : shared m n k N)
    (ho : ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k), t * x ≠ s * y → x.gcd y ∣ N) :
    tailProd m k s u a * saving u a N ∣ loss m k * N :=
  trimmed (split hs (fun _ hz ↦ ((hit hs ht hu ha).mp hz).1)).2 (cover hs ht hc hu ha hd ho)

theorem balanced (hs : 0 < s) (ht : 0 < t)
    (hu : u = start m n s t) (ha : a = count m n k s t)
    (he : lcmInterval m k = lcmInterval n k) :
    coef n m k * tailProd m k s u a = coef m n k * tailProd n k t u a := by
  have h := (exact_ratio m n k).mp he
  have h₁ := (split hs (fun _ hz ↦ ((hit hs ht hu ha).mp hz).1)).2
  have h₂ := (split ht (fun _ hz ↦ ((hit hs ht hu ha).mp hz).2)).2
  rw [h₁,h₂] at h
  apply Nat.eq_of_mul_eq_mul_right (show 0 < prodI u a by
    rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
  unfold tailProd
  linear_combination h

theorem improved (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hu : u = start m n s t) (ha : a = count m n k s t)
    (hd : shared m n k N) (hn : Nat.lcmUpto a ∣ N)
    (ho : ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k), t * x ≠ s * y → x.gcd y ∣ N) :
    coef n m k * tailProd m k s u a * a ! ∣ (k-1)! * N := by
  rw [mul_assoc]
  apply dvd_trans (Nat.mul_dvd_mul_left _ ((Nat.mul_dvd_mul_left _ (factorial_dvd hn)).trans
    (exact_cut hs ht hc hu ha hd ho)))
  rw [← mul_assoc]
  exact Nat.mul_dvd_mul_right (scaled_loss hk m n) _

/-- 起点的直接检验。允许用 N 吸收未共享的素数幂。 -/
theorem bound (hk : 0 < k) (hs : 0 < s) (ht : 0 < t) (hc : s.Coprime t)
    (hu : u = start m n s t) (ha : a = count m n k s t)
    (hd : shared m n k N) (hn : Nat.lcmUpto a ∣ N) (hp : 0 < N)
    (ho : ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k), t * x ≠ s * y → x.gcd y ∣ N) :
    coef n m k * ((m+1)^(k-a) * s^a) * a ! ≤ (k-1)! * N := by
  apply le_trans _ (Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos _) hp)
    (improved hk hs ht hc hu ha hd hn ho))
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  have he := (split hs (fun _ hz ↦ ((hit hs ht hu ha).mp hz).1)).1
  rw [← he,← prod_const]
  exact prod_le_prod fun x hx ↦ (mem_Ioc.mp (mem_sdiff.mp hx).1).1

end Erdos677.Alignment
