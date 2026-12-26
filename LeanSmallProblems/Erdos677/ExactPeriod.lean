module

public import LeanSmallProblems.Erdos677.Period

/-!
# Farhi–Kane 的精确周期与正反混合周期

loss a k 对应 Farhi–Kane (arXiv:0808.1507) 的 g_{k-1}(a+1)。
用 L_k 的前后两次取值判定全局周期，另给出反射混合的充分条件。
-/

@[expose] public section
namespace Erdos677.Period
open Finset

variable {k T a b q : ℕ}

/-- 一层在整倍数处下降的幅度最大，且在 q 不整除 k 时严格识别整倍数。 -/
theorem layer_drop (hq : 0 < q) (hl : q ≤ k) (ha : q ∣ a + 1) :
    extra b k q + extra (a+1) k q ≤ extra a k q + extra (b+1) k q ∧
    (extra b k q + extra (a+1) k q = extra a k q + extra (b+1) k q →
      q ∣ k ∨ q ∣ b+1) := by
  have ge (x : ℕ) : x / q + 1 ≤ (x+k) / q :=
    (Nat.add_div_right x hq).symm.le.trans (Nat.div_le_div_right (by omega))
  have step (x : ℕ) :
      extra (x+1) k q + (if q ∣ x+1 then 1 else 0) =
      extra x k q + (if q ∣ x+1+k then 1 else 0) := by
    have g := ge x
    have g' := ge (x+1)
    have h := Nat.succ_div (a := x+k) (b := q)
    rw [add_right_comm x k 1] at h
    have h' := Nat.succ_div (a := x) (b := q)
    unfold extra
    omega
  have h₁ := step a
  have h₂ := step b
  simp only [ite_eq_left ha,Nat.dvd_add_right ha] at h₁
  by_cases hd : q ∣ k
  · have h : q ∣ b+1+k ↔ q ∣ b+1 := Nat.dvd_add_left hd
    simp only [h] at h₂
    rw [ite_eq_left hd] at h₁
    exact ⟨by omega,fun _ ↦ .inl hd⟩
  rw [ite_eq_right hd] at h₁
  by_cases hb : q ∣ b+1
  · rw [ite_eq_left hb] at h₂
    exact ⟨by omega,fun _ ↦ .inr hb⟩
  rw [ite_eq_right hb] at h₂
  exact ⟨by omega,fun _ ↦ by omega⟩

theorem detect (hk : 0 < k)
    (h₀ : loss (Nat.lcmUpto k - 1 + T) k = loss (Nat.lcmUpto k - 1) k)
    (h₁ : loss (Nat.lcmUpto k + T) k = loss (Nat.lcmUpto k) k) :
    Nat.lcmUpto k ∣ k.lcm T := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases hz : e = 0
  · simp [hz]
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos k).ne',
    Nat.factorization_lcmUpto k hp] at he
  let a := Nat.lcmUpto k - 1
  let b := a + T
  have ha : a + 1 = Nat.lcmUpto k := Nat.sub_add_cancel (Nat.lcmUpto_pos k)
  have hb : b + 1 = Nat.lcmUpto k + T := by unfold b; omega
  have dv (i) (hi : i ∈ Ioc 0 (Nat.log p k)) : p ^ i ∣ Nat.lcmUpto k := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_pos k).ne',Nat.factorization_lcmUpto k hp]
    exact (mem_Ioc.mp hi).2
  have hh (i) (hi : i ∈ Ioc 0 (Nat.log p k)) :=
    layer_drop (pow_pos hp.pos i) ((Nat.le_log_iff_pow_le hp.one_lt hk.ne').mp (mem_Ioc.mp hi).2)
      (a := a) (b := b) (ha.symm ▸ dv i hi : p ^ i ∣ a + 1)
  have hs : ∑ i ∈ Ioc 0 (Nat.log p k), (extra b k (p^i) + extra (a+1) k (p^i)) =
      ∑ i ∈ Ioc 0 (Nat.log p k), (extra a k (p^i) + extra (b+1) k (p^i)) := by
    have hl := Nat.log_mono_right (b := p) (Nat.sub_le k 1)
    rw [sum_add_distrib,sum_add_distrib,← layers b hp hl,← layers (a+1) hp hl,
      ← layers a hp hl,← layers (b+1) hp hl,hb,ha,h₁]
    exact congrArg (fun x : ℕ ↦ x.factorization p + (loss (Nat.lcmUpto k) k).factorization p) h₀
  have hi := mem_Ioc.mpr (And.intro (Nat.pos_of_ne_zero hz) he : 0 < e ∧ e ≤ Nat.log p k)
  rcases (hh e hi).2 ((sum_eq_sum_iff_of_le (fun i h ↦ (hh i h).1)).mp hs e hi) with h|h
  · exact h.trans (Nat.dvd_lcm_left _ _)
  rw [hb,Nat.dvd_add_right (dv e hi)] at h
  exact h.trans (Nat.dvd_lcm_right _ _)

theorem mixed_loss (hk : 0 < k) (ht : 0 < T)
    (hc : Nat.lcmUpto k ∣ cover k T (a + T + a + k + 1)) : loss (a+T) k = loss a k := by
  have h := squeeze (m := a+T) (n := a) rfl rfl ht hk
  rw [budget,Nat.gcd_eq_left hc,Nat.div_self (Nat.lcmUpto_pos _)] at h
  have h₁ := Nat.dvd_one.mp ((dvd_mul_right _ _).trans h)
  have h₂ := Nat.dvd_one.mp ((dvd_mul_left _ _).trans h)
  have hu := Nat.mul_div_cancel' (Nat.gcd_dvd_left (loss a k) (loss (a+T) k))
  have hv := Nat.mul_div_cancel' (Nat.gcd_dvd_left (loss (a+T) k) (loss a k))
  unfold coef at h₁ h₂
  rw [h₁,mul_one] at hu
  rw [h₂,mul_one,Nat.gcd_comm] at hv
  exact hv.symm.trans hu

theorem exact_period (hk : 0 < k) (ht : 0 < T) :
    (∀ a, loss (a+T) k = loss a k) ↔ Nat.lcmUpto k ∣ k.lcm T := by
  refine ⟨fun h ↦ detect hk (h _) (h _),fun h a ↦ mixed_loss hk ht (h.trans ?_)⟩
  exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
    ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))

/-- 一个周期只需检查 L_k 前后的两个相邻读数。 -/
theorem two_samples (hk : 0 < k) (ht : 0 < T) :
    (∀ a, loss (a+T) k = loss a k) ↔
    loss (Nat.lcmUpto k - 1 + T) k = loss (Nat.lcmUpto k - 1) k ∧
    loss (Nat.lcmUpto k + T) k = loss (Nat.lcmUpto k) k :=
  ⟨fun h ↦ ⟨h _,h _⟩,fun h ↦ (exact_period hk ht).mpr (detect hk h.1 h.2)⟩

/-- 若间距与反向中心的最小公倍数是周期，则不可能碰撞。 -/
theorem exclude_mixed {m n d X : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hd : k ≤ d) (hk : 0 < k)
    (h : ∀ a, loss (a + d.lcm X) k = loss a k) : lcmInterval m k ≠ lcmInterval n k :=
  exclude hm hx hd hk ((exact_period hk (Nat.lcm_pos (by omega) (by omega))).mp h)

end Erdos677.Period
