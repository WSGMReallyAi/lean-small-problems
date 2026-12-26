module

public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 任意方向上未共享的素数幂

即使预先允许 L_H 及额外因子 E 吸收一部分不匹配，也有显式的严格排除界。
-/

@[expose] public section
namespace Erdos677.Alignment
open Finset Period Auxiliary
open scoped Nat

variable {m n k s t a T J E H : ℕ}

theorem window (hk : 2 ≤ k) (hm : n + k ≤ m) (ht : 0 < t) (hs : 0 < s)
    (hr : rate s t ≤ T) (ha : a = count m n k s t) (hw : spans m n k s t (T * k)) :
    a < k ∧ a ≤ T * (k - a) ∧ spans m n k s t (T * (k - a)) := by
  by_cases hi : inside m n k s t
  · have hst : t < s := by
      by_contra! h
      have hu := Nat.mul_le_mul_right (n+k) h
      have hv := Nat.mul_lt_mul_of_pos_left (by omega : n+k < m+1) ht
      exact hv.not_ge (hi.1.trans hu)
    obtain ⟨hl,hb,h₁,h₂⟩ := geometry hk ht hst ha hi
    have hv := Nat.mul_le_mul_right (k - a) hr
    exact ⟨hl,hb.trans hv,h₁.trans (Nat.add_le_add_left hv _),h₂.trans (Nat.add_le_add_left hv _)⟩
  have hz : a = 0 := by
    by_contra! h
    let u := start m n s t
    obtain ⟨hx,hy⟩ := (hit hs ht rfl ha (z := u+1)).mp
      (mem_Ioc.mpr (by change u < u+1 ∧ u+1 ≤ u+a; omega))
    obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
    obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
    apply hi
    have he : t*(s*(u+1)) = s*(t*(u+1)) := by ring
    exact ⟨(Nat.mul_le_mul_left t (show m+1 ≤ s*(u+1) from hx₁)).trans
      (he.le.trans (Nat.mul_le_mul_left s hy₂)),
      (Nat.mul_le_mul_left s (show n+1 ≤ t*(u+1) from hy₁)).trans
        (he.ge.trans (Nat.mul_le_mul_left t hx₂))⟩
  rw [hz]
  simpa only [Nat.sub_zero,Nat.zero_le,true_and] using
    (show 0 < k ∧ spans m n k s t (T * k) from ⟨by omega,hw⟩)

/-- 对每个给定的额外因子 E 都有见证。见证可以随 E 改变。 -/
theorem escape (hk : 2 ≤ k) (hm : n + k ≤ m) (ht : 0 < t) (hs : 0 < s)
    (hc : s.Coprime t) (hr : rate s t ≤ T) (ha : a = count m n k s t)
    (hw : spans m n k s t (T * k)) (hh : (k - 1) * 4 ^ T * J ≤ m) (he : 0 < E)
    (hb : E ≤ (k - 1) * coef n m k * s ^ a * J ^ (k - a)) :
    ∃ p e : ℕ, p.Prime ∧ T*(k - a) < p^e ∧ p^e ∣ lcmInterval m k ∧
      ¬ p^e ∣ lcmInterval n k ∧ ¬ p^e ∣ Nat.lcmUpto (T*(k - a)) * E := by
  obtain ⟨hl,haH,h⟩ := window hk hm ht hs hr ha hw
  have hn : ¬ shared m n k (Nat.lcmUpto (T*(k - a)) * E) := by
    intro hd
    have hu := power hk ht hs hc ha hl haH h he hd
    have hp : 0 < k - a := by omega
    have ht' := Nat.pow_lt_pow_left (Nat.lt_succ_of_le hh) hp.ne'
    have hv := Nat.mul_lt_mul_of_pos_left ht' (Nat.mul_pos (coef_pos n m k) (pow_pos hs a))
    apply hv.not_ge
    calc
      _ = coef n m k * ((m+1)^(k - a)*s ^ a) := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := hu
      _ ≤ (k - 1)^(k - a-1) * (4^(T*(k - a)) * ((k - 1)*coef n m k*s ^ a*J ^ (k - a))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
      _ = _ := by
        rw [pow_mul,show (k - 1)*coef n m k*s ^ a*J ^ (k - a) =
          (k - 1)*(coef n m k*s ^ a*J ^ (k - a)) by ring,mul_left_comm ((4 ^ T)^(k - a)),
          ← mul_assoc,← pow_succ,Nat.sub_add_cancel hp]
        simp only [mul_pow]
        ring
  unfold shared at hn
  push Not at hn
  obtain ⟨p,e,hp,hd,h₁,h₂⟩ := hn
  refine ⟨p,e,hp,?_,hd,h₂,h₁⟩
  by_contra! hq
  apply h₁
  apply dvd_mul_of_dvd_left
  rw [← lcmInterval_zero_eq_lcmUpto]
  exact dvd_lcmInterval (pow_pos hp.pos _) (by simpa using hq)

/-- 允许周期比偏离目标方向。两个端点都是自然数截断减法。 -/
def band (m k A B s t T : ℕ) : Prop :=
  let L := t*(m+k)+s*(k - 1) - T * k
  let U := t*(m+1)+T * k - s*(k - 1)
  B * L^k ≤ A * (s*(m+k))^k ∧ A * (s*(m+1))^k ≤ B * U^k

theorem band_nonzero {C D : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hp : prodI m k * C = prodI n k * D) (hcd : C.Coprime D)
    (ht : 0 < t) (hs : 0 < s) (hc : s.Coprime t) (hr : rate s t ≤ T)
    (hn : band m k (coef n m k) (coef m n k) s t T)
    (hh : (k - 1) * 4 ^ T ≤ m) : 0 < delta m n k C D := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,zero_iff hp hcd]
  intro he
  obtain ⟨h₁,h₂⟩ := locate_between (s := s) (L := t*(m+k)+s*(k - 1) - T * k)
    (U := t*(m+1)+T * k - s*(k - 1)) (by omega : 0 < k) hm
    (coef_pos _ _ _) ((exact_ratio m n k).mp he) hn
  have hw : spans m n k s t (T * k) := by
    have hle := Nat.mul_le_mul (show s ≤ T by unfold rate at hr; omega) (Nat.sub_le k 1)
    have hid : s*(n+k) = s*(n+1)+s*(k - 1) := by rw [← mul_add]; congr 1; omega
    unfold spans
    omega
  let a := count m n k s t
  have hb : 1 ≤ (k - 1)*coef n m k*s ^ a*1^(k - a) := by
    have := coef_pos n m k
    have hk' : 0 < k - 1 := by omega
    exact Nat.succ_le_of_lt (by positivity)
  obtain ⟨_,_,_,_,hd,hnd,_⟩ := escape hk hm ht hs hc hr (a := a) rfl hw
    (J := 1) (by simpa using hh) (by decide : 0 < 1) hb
  exact hnd (hd.trans he.dvd)

open Packets Signal Deficit Erdos677.Height

/-- 同一对系数适用于所有删除乘积不超过 c^k 的区域。 -/
theorem band_certificate {c : ℕ} (hk : 2 ≤ k) (hm : n + k < m)
    (ht : 0 < t) (hs : 0 < s) (hc : s.Coprime t) (hr : rate s t ≤ T)
    (hn : band m k (coef n m k) (coef m n k) s t T)
    (hh : (k - 1) * 4 ^ T ≤ m) (hl : large m n k) (hb : 24 * c * k ≤ m + 1) :
    ∃ C D, C.Coprime D ∧ ∀ S ⊆ grid k, Overlap.mass m n k (grid k \ S) ≤ c ^ k →
      certificate m n k C D S := by
  obtain ⟨C,D,hp,hd⟩ := reduced m n k
  have hz := band_nonzero hk hm.le hp hd ht hs hc hr hn hh
  have hne := mt (zero_iff hp hd).mpr hz.ne'
  have hlt := strong_bound (by omega) hm.le hp hd hl hb
  exact ⟨C,D,hd,fun _ h₁ h₂ ↦ (robust hm hp hd hlt h₁ h₂).mpr hne⟩

end Erdos677.Alignment
