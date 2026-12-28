module

public import LeanSmallProblems.Erdos677.ShiftSharp

/-!
# 乘积等式多出的数位条件

对 k = p ^ a，从连续积中约掉 k! 后模 p 读出一个数位。
此信息不能由各镜像位置的有限素数幂命中情况恢复。
-/

@[expose] public section
namespace Erdos677.ShiftLucas
open Period ShiftRatio

variable {k d p n m a b : ℕ}

theorem digit (hp : p.Prime) (a t : ℕ) : t.choose (p^a) ≡ t / p^a [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction a generalizing t with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (k := p^(a+1))
      (n := t)
    rw [pow_succ',Nat.mul_mod_right,Nat.mul_div_cancel_left _ hp.pos,Nat.choose_zero_right,
      one_mul] at h
    rw [pow_succ',← Nat.div_div_eq_div_mul]
    exact h.trans (ih _)

theorem read (hp : p.Prime) (hk : k = p ^ a) (he : lcmInterval m k = lcmInterval n k) :
    ((m/k)+1)*coef n m k ≡ ((n/k)+1)*coef m n k [MOD p] := by
  have hk' : 0 < k := by rw [hk]; exact pow_pos hp.pos a
  have h := (exact_ratio m n k).mp he
  rw [prodI_eq_factorial_mul_choose,prodI_eq_factorial_mul_choose,mul_assoc,mul_assoc,
    mul_right_inj' (Nat.factorial_pos k).ne'] at h
  have hm (x : ℕ) : (x+k).choose k ≡ x/k+1 [MOD p] := by
    rw [← Nat.add_div_right x hk',hk]
    exact digit hp _ _
  exact ((hm m).symm.mul_right _).trans (h.symm ▸ (hm n).mul_right _)

theorem one (ha : 0 < a) (h : ∀ l, Nat.Prime l → l ∣ a → l ≡ 1 [MOD p]) :
    a ≡ 1 [MOD p] := by
  have hc : ∀ l ∈ a.primeFactors, l ^ a.factorization l ≡ 1 [MOD p] := by
    intro l hl
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hl
    simpa using (h l hp hd).pow (a.factorization l)
  have hh := Nat.ModEq.prod_one hc
  rw [← Nat.prod_primeFactors_pow_factorization ha.ne'] at hh
  exact hh

theorem equal_digits (hp : p.Prime) (hk : k = p ^ a) (hd : 0 < d)
    (hs : ∀ l, Nat.Prime l → l ∣ allowance k d → l ≡ 1 [MOD p])
    (he : lcmInterval (n + d) k = lcmInterval n k) : (n+d)/k ≡ n/k [MOD p] := by
  have ht := read hp hk he
  have hb := ShiftRatio.squeeze n k hd (show 0 < k by rw [hk]; exact pow_pos hp.pos a)
  have h₁ := one (coef_pos n (n+d) k)
    (fun l hl h => hs l hl ((dvd_mul_of_dvd_left h _).trans hb))
  have h₂ := one (coef_pos (n+d) n k)
    (fun l hl h => hs l hl ((dvd_mul_of_dvd_right h _).trans hb))
  have hh := ((h₁.symm.mul_left _).trans ht).trans (h₂.mul_left _)
  rw [mul_one,mul_one] at hh
  exact Nat.ModEq.add_right_cancel' 1 hh

theorem exclude (hp : p.Prime) (hk : k = p ^ a) (hd : 0 < d) (ht : k ∣ d)
    (hu : ¬p * k ∣ d) (hs : ∀ l, Nat.Prime l → l ∣ allowance k d → l ≡ 1 [MOD p]) (n : ℕ) :
    lcmInterval (n + d) k ≠ lcmInterval n k := by
  intro he
  have hh := equal_digits hp hk hd hs he
  rw [Nat.add_div_of_dvd_left ht] at hh
  have hm := Nat.ModEq.add_left_cancel' (n/k) (show n/k+d/k ≡ n/k+0 [MOD p] by simpa using hh)
  exact hu ((Nat.mul_dvd_mul_iff_right (show 0 < k by rw [hk]; exact pow_pos hp.pos a)).mpr
    (Nat.modEq_zero_iff_dvd.mp hm) |>.trans (dvd_of_eq (Nat.div_mul_cancel ht)))

end Erdos677.ShiftLucas
