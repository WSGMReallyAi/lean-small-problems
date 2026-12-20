module

public import LeanSmallProblems.Erdos677.Forms

/-!
# Erdős 677 的周期系数

只用各项与前面距离的最小公倍数的公因数恢复乘积损耗。
按素数幂逐层计数，保留平移和反射两种对称性。
-/

@[expose] public section
namespace Erdos677.Period
open Finset

def loss (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (a + k + 1).gcd (Nat.lcmUpto k) * loss a k

theorem loss_pos (a k : ℕ) : 0 < loss a k := by
  induction k with
  | zero => simp [loss]
  | succ k ih => exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by omega)) ih

theorem last_gcd (a k : ℕ) :
    (a + k + 1).gcd (lcmInterval a k) = (a + k + 1).gcd (Nat.lcmUpto k) := by
  rw [← lcmInterval_zero_eq_lcmUpto]
  apply Nat.dvd_antisymm <;> rw [Nat.dvd_iff_prime_pow_dvd_dvd] <;>
    intro p e hp h <;> obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp h <;>
    apply Nat.dvd_gcd hx <;> by_cases he : e = 0
  · simp [he]
  · obtain ⟨z,hz,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
    exact (Nat.dvd_sub hx hd).trans (dvd_lcmInterval (by omega) (by omega))
  · simp [he]
  · obtain ⟨z,hz,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hy
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
    exact (Nat.dvd_sub hx hd).trans (dvd_lcmInterval (by omega) (by omega))

theorem recover (a k : ℕ) : loss a k * lcmInterval a k = prodI a k := by
  induction k with
  | zero => simp [loss,lcmInterval_eq_lcmI,lcmI,prodI]
  | succ k ih =>
    rw [loss,← last_gcd,prodI,← ih,lcmInterval_eq_lcmI a (k + 1),lcmI,
      ← lcmInterval_eq_lcmI,mul_right_comm,Nat.gcd_mul_lcm]
    ring

theorem periodic {a b k : ℕ} (h : a ≡ b [MOD Nat.lcmUpto (k - 1)]) :
    loss a k = loss b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_sub_one] at h
    have hd : Nat.lcmUpto (k - 1) ∣ Nat.lcmUpto k := by
      rw [← lcmInterval_zero_eq_lcmUpto,← lcmInterval_zero_eq_lcmUpto]
      exact Packets.prefix_dvd (Nat.sub_le k 1) dvd_rfl
    rw [loss,loss,ih (h.of_dvd hd),((h.add_right k).add_right 1).gcd_eq]

/-- q 的倍数在窗口中除首次外的命中次数。 -/
def extra (a k q : ℕ) := (a + k) / q - a / q - 1

private lemma extra_step (a k : ℕ) {q : ℕ} (hq : 0 < q) :
    extra a (k + 1) q = extra a k q + if q ≤ k ∧ q ∣ a + k + 1 then 1 else 0 := by
  unfold extra
  rw [← add_assoc,Nat.succ_div]
  have hd := Nat.add_div (a := a) (b := k) hq
  by_cases h : q ≤ k
  · have := Nat.div_pos h hq
    simp only [h,true_and]
    split_ifs at * <;> omega
  · have h₃ : (a + k + 1) / q ≤ a / q + 1 := by
      rw [← Nat.add_div_right _ hq]
      exact Nat.div_le_div_right (by omega)
    rw [Nat.succ_div] at h₃
    simp only [h,false_and,ite_false]
    omega

private lemma count {r b : ℕ} (hr : r ≤ b) :
    (∑ e ∈ Ioc 0 b, if e ≤ r then 1 else 0 : ℕ) = r := by
  rw [sum_boole,show {e ∈ Ioc 0 b | e ≤ r} = Ioc 0 r by
    ext e; simp only [mem_filter,mem_Ioc]; omega,Nat.card_Ioc]
  simp

theorem layers {k p N : ℕ} (a : ℕ) (hp : p.Prime) (hn : Nat.log p (k - 1) ≤ N) :
    (loss a k).factorization p = ∑ e ∈ Ioc 0 N, extra a k (p ^ e) := by
  induction k with
  | zero => simp [loss,extra]
  | succ k ih =>
    rw [Nat.succ_sub_one] at hn
    let x := a + k + 1
    let g := x.gcd (Nat.lcmUpto k)
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold x; omega)
    have hle : g.factorization p ≤ N := by
      have hh := (Nat.factorization_prime_le_iff_dvd hg.ne' (Nat.lcmUpto_pos k).ne').mpr
        (Nat.gcd_dvd_right x (Nat.lcmUpto k)) p hp
      rw [Nat.factorization_lcmUpto k hp] at hh
      exact hh.trans hn
    rw [loss,Nat.factorization_mul hg.ne' (loss_pos a k).ne',Finsupp.add_apply,
      ih ((Nat.log_mono_right (Nat.sub_le _ _)).trans hn),← count hle,← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    have hq : p ^ e ∣ Nat.lcmUpto k ↔ p ^ e ≤ k := by
      rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos k).ne',Nat.factorization_lcmUpto k hp]
      by_cases hk : k = 0
      · have he₀ := (mem_Ioc.mp he).1
        simp [hk,hp.ne_zero,he₀.ne']
      exact Nat.le_log_iff_pow_le hp.one_lt hk
    have hiff : e ≤ g.factorization p ↔ p ^ e ≤ k ∧ p ^ e ∣ a + k + 1 := by
      rw [← hp.pow_dvd_iff_le_factorization hg.ne',Nat.dvd_gcd_iff,hq,and_comm]
    rw [extra_step _ _ (pow_pos hp.pos e),add_comm]
    simp only [hiff]

private lemma mirror {a b q : ℕ} (hq : 0 < q) (h : q ∣ a + b + 1) :
    (a + b + 1) / q = a / q + b / q + 1 := by
  have ha := Nat.mod_lt a hq
  have hb := Nat.mod_lt b hq
  have hd : q ∣ a % q + b % q + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_add_mod,← Nat.add_mod,Nat.mod_add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp h
  have ht := Nat.le_of_dvd (by omega) hd
  have hlt : a % q + b % q < q := by
    by_contra! hn
    have hh := Nat.le_of_dvd (by omega : 0 < a % q + b % q + 1 - q)
      (Nat.dvd_sub hd (dvd_refl _))
    omega
  rw [Nat.succ_div,ite_eq_left h,Nat.add_div hq,ite_eq_right hlt.not_ge,add_zero]

def cover (k d X : ℕ) := k.lcm (d.lcm X)

theorem fixed_layer {m n k d X p e : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hd : 0 < d) (hk : 0 < k) (hp : p.Prime) (ht : p ^ e ∣ cover k d X) :
    extra m k (p ^ e) = extra n k (p ^ e) := by
  have hX : X ≠ 0 := by omega
  have hq := pow_pos hp.pos e
  rw [cover,hp.pow_dvd_iff_le_factorization (Nat.lcm_pos hk (Nat.lcm_pos hd (by omega))).ne',
    Nat.factorization_lcm hk.ne' (Nat.lcm_pos hd (by omega : 0 < X)).ne',
    Nat.factorization_lcm hd.ne' hX,Finsupp.sup_apply,Finsupp.sup_apply,
    le_max_iff,le_max_iff,← hp.pow_dvd_iff_le_factorization hk.ne',
    ← hp.pow_dvd_iff_le_factorization hd.ne',← hp.pow_dvd_iff_le_factorization hX] at ht
  unfold extra
  rcases ht with h | h | h
  · rw [add_comm m k,add_comm n k,Nat.add_div_of_dvd_right h,Nat.add_div_of_dvd_right h]
    omega
  · rw [hm,add_right_comm n d k,add_comm _ d,add_comm n d,
      Nat.add_div_of_dvd_right h,Nat.add_div_of_dvd_right h]
    omega
  · have h₁ := mirror (a := m + k) (b := n) hq (by rwa [show m + k + n + 1 = X by omega])
    have h₂ := mirror (a := n + k) (b := m) hq (by rwa [show n + k + m + 1 = X by omega])
    rw [show m + k + n + 1 = X by omega] at h₁
    rw [show n + k + m + 1 = X by omega] at h₂
    omega

def budget (k d X : ℕ) :=
  Nat.lcmUpto k / (Nat.lcmUpto k).gcd (cover k d X)

def coef (n m k : ℕ) := loss n k / (loss n k).gcd (loss m k)

theorem coef_pos (n m k : ℕ) : 0 < coef n m k :=
  Nat.div_pos (Nat.gcd_le_left _ (loss_pos n k)) (Nat.gcd_pos_of_pos_left _ (loss_pos n k))

theorem coprime (n m k : ℕ) : (coef n m k).Coprime (coef m n k) := by
  unfold coef
  rw [Nat.gcd_comm (loss m k)]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (loss_pos _ _))

private lemma diff {a b k p t : ℕ} (hp : p.Prime)
    (hs : ∀ e, p ^ e ∣ t → extra a k (p ^ e) = extra b k (p ^ e)) (ht : 0 < t) :
    (loss a k).factorization p + min (Nat.log p k) (t.factorization p) ≤
      (loss b k).factorization p + Nat.log p k := by
  let N := Nat.log p k
  have hn : Nat.log p (k - 1) ≤ N := Nat.log_mono_right (Nat.sub_le _ _)
  rw [layers a hp hn,layers b hp hn,← count (min_le_left N (t.factorization p)),
    ← sum_add_distrib]
  have hN : (∑ _e ∈ Ioc 0 N, (1 : ℕ)) = Nat.log p k := by simp [Nat.card_Ioc,N]
  conv_rhs => rhs; rw [← hN]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e he
  split
  · rename_i h
    rw [hs e ((hp.pow_dvd_iff_le_factorization ht.ne').mpr (le_min_iff.mp h).2)]
  · unfold extra
    rw [Nat.add_div (a := a) (pow_pos hp.pos e),Nat.add_div (a := b) (pow_pos hp.pos e)]
    split_ifs <;> omega

theorem squeeze {m n k d X : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hd : 0 < d) (hk : 0 < k) :
    coef n m k * coef m n k ∣ budget k d X := by
  have ht : 0 < cover k d X := Nat.lcm_pos hk (Nat.lcm_pos hd (by omega))
  have hl := Nat.lcmUpto_pos k
  have hb : 0 < budget k d X :=
    Nat.div_pos (Nat.gcd_le_left _ hl) (Nat.gcd_pos_of_pos_left _ hl)
  rw [← Nat.factorization_prime_le_iff_dvd
    (Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _)).ne' hb.ne']
  intro p hp
  have hs := fun e ↦ fixed_layer hm hx hd hk hp (e := e)
  have h₁ := diff hp hs ht
  have h₂ := diff hp (fun e h ↦ (hs e h).symm) ht
  rw [Nat.factorization_mul (coef_pos _ _ _).ne' (coef_pos _ _ _).ne',Finsupp.add_apply]
  unfold coef budget
  simp only [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd (loss_pos _ _).ne' (loss_pos _ _).ne',
    Nat.factorization_gcd hl.ne' ht.ne',Finsupp.inf_apply,Nat.factorization_lcmUpto k hp]
  omega

theorem exact_ratio (m n k : ℕ) :
    lcmInterval m k = lcmInterval n k ↔
      prodI m k * coef n m k = prodI n k * coef m n k := by
  let g := (loss n k).gcd (loss m k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (loss_pos _ _)
  have ha : g * coef n m k = loss n k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g * coef m n k = loss m k := by
    unfold coef
    rw [Nat.gcd_comm (loss m k)]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  conv_rhs => rw [← mul_right_inj' hg.ne']
  rw [mul_left_comm g,mul_left_comm g (prodI n k),ha,hb,
    ← recover m k,← recover n k,mul_right_comm (loss m k),mul_right_comm (loss n k),
    mul_comm (loss n k) (loss m k)]
  exact (mul_right_inj' (Nat.mul_pos (loss_pos m k) (loss_pos n k)).ne').symm

theorem strict {m n k : ℕ} (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) : coef n m k < coef m n k := by
  have hh := (exact_ratio m n k).mp he
  have hp : prodI n k < prodI m k :=
    (prodI_le_pow n k).trans_lt ((Nat.pow_lt_pow_left (by omega : n + k < m + 1)
      hk.ne').trans_le (pow_le_prodI m k))
  by_contra! h
  exact (Nat.mul_lt_mul_of_pos_right hp (coef_pos n m k)).not_ge
    (hh.le.trans (Nat.mul_le_mul_left _ h))

theorem budget_pos (k d X : ℕ) : 0 < budget k d X :=
  Nat.div_pos (Nat.gcd_le_left _ (Nat.lcmUpto_pos k))
    (Nat.gcd_pos_of_pos_left _ (Nat.lcmUpto_pos k))

/-- 每个素数可以独立选择按 k、d 或 X 来消去。 -/
theorem exclude {m n k d X : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hd : k ≤ d) (hk : 0 < k) (hc : Nat.lcmUpto k ∣ cover k d X) :
    lcmInterval m k ≠ lcmInterval n k := by
  intro he
  have hab := strict hk (by omega) he
  have hh := Nat.le_of_dvd (budget_pos k d X) (squeeze hm hx (by omega) hk)
  rw [budget,Nat.gcd_eq_left hc,Nat.div_self (Nat.lcmUpto_pos _)] at hh
  have ha := coef_pos n m k
  have := (Nat.le_mul_of_pos_left _ ha).trans hh
  omega

end Erdos677.Period
