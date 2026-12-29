module

public import LeanSmallProblems.Erdos677.SlotSpan

/-!
# 每对位置的行列式与全局宽度

任意一对的实际距离等于局部标尺和全局放大倍数的乘积。
-/

@[expose] public section
namespace Erdos677.SlotPair
open SlotSpan

variable {n i j : ℕ} {r c : ℕ → ℕ}

def det (r c : ℕ → ℕ) (i j : ℕ) := r j * c i - r i * c j
def step (r c : ℕ → ℕ) (i j : ℕ) := det r c i j / (c i).gcd (c j)
def factor (n : ℕ) (c : ℕ → ℕ) (i j : ℕ) := gap n c / (c i).lcm (c j)

lemma gcd_dvd (r c : ℕ → ℕ) (i j : ℕ) : (c i).gcd (c j) ∣ det r c i j :=
  Nat.dvd_sub (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

lemma dvd (c : ℕ → ℕ) (hi : i ≤ n) (hj : j ≤ n) : (c i).lcm (c j) ∣ gap n c :=
  Nat.lcm_dvd (divides c hi) (divides c hj)

lemma actual (r c : ℕ → ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    (point n r c j - point n r c i) * (c i * c j) = gap n c * det r c i j := by
  rw [Nat.sub_mul, ← mul_assoc, mul_right_comm (point n r c j), identity r c hj,
    mul_comm (c i) (c j), ← mul_assoc, mul_right_comm (point n r c i), identity r c hi,
    det,Nat.mul_sub]
  congr 1 <;> ring

theorem distance (hc : ∀ i ≤ n, 0 < c i) (hi : i ≤ n) (hj : j ≤ n) :
    point n r c j - point n r c i = factor n c i j * step r c i j := by
  apply Nat.mul_right_cancel (Nat.mul_pos (hc i hi) (hc j hj))
  rw [actual r c hi hj,← Nat.gcd_mul_lcm (c i) (c j),factor,step,← mul_assoc,
    mul_assoc _ _ ((c i).gcd (c j)),Nat.div_mul_cancel (gcd_dvd _ _ _ _),
    mul_right_comm _ (det r c i j),Nat.div_mul_cancel (dvd c hi hj)]

theorem one (hc : ∀ i ≤ n, 0 < c i) (hi : i ≤ n) (hj : j ≤ n) :
    point n r c j = point n r c i + 1 ↔
      (c i).lcm (c j) = gap n c ∧ det r c i j = (c i).gcd (c j) := by
  have h := distance (r := r) hc hi hj
  constructor
  · intro he
    rw [he,Nat.add_sub_cancel_left] at h
    have hf := Nat.eq_one_of_mul_eq_one_right h.symm
    have hs := Nat.eq_one_of_mul_eq_one_left h.symm
    have hl := Nat.div_mul_cancel (dvd c hi hj)
    have hd := Nat.div_mul_cancel (gcd_dvd r c i j)
    rw [← factor,hf,one_mul] at hl
    rw [← step,hs,one_mul] at hd
    exact ⟨hl,hd.symm⟩
  · rintro ⟨hl,hd⟩
    rw [factor,hl,Nat.div_self (pos hc),step,hd,
      Nat.div_self (Nat.gcd_pos_of_pos_left _ (hc i hi)),one_mul] at h
    omega

theorem all (hn : 0 < n) (hc : ∀ i ≤ n, 0 < c i) :
    (∃ X d t, fit n X d r c t) ↔
      ∀ i < n, (c i).lcm (c (i+1)) = gap n c ∧ det r c i (i+1) = (c i).gcd (c (i+1)) := by
  constructor
  · rintro ⟨X,d,t,h⟩ i hi
    have hu : i ≤ n := by omega
    have hv : i+1 ≤ n := by omega
    rw [← one hc hu hv,(unique hn hc h hu).2,(unique hn hc h hv).2,add_assoc]
  · intro h
    have ha (i) (hi : i < n) := (one (r := r) hc (by omega : i ≤ n)
      (by omega : i+1 ≤ n)).mpr (h i hi)
    have he (i) (hi : i ≤ n) : point n r c i = point n r c 0 + i := by
      induction i with
      | zero => simp
      | succ i ih => rw [ha i hi,ih (by omega),add_assoc]
    apply (criterion hn hc).mpr
    refine ⟨fun i hi => (strict hc (by omega) (by omega)).mp ?_,(he n le_rfl).le⟩
    rw [ha i hi]
    omega

end Erdos677.SlotPair
