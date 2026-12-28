module

public import LeanSmallProblems.Erdos677.CrossSymbol

/-!
# 周期方程在交点处消去一次因子

删去两边各一项的乘积在交点处只留下带符号的下标差。
-/

@[expose] public section
namespace Erdos677.CrossCenter
open Finset CrossSymbol
open scoped NumberTheorySymbols
variable {k i j h m n A B z x y : ℕ}

def tailProd (m k i : ℕ) := ∏ h ∈ rest k i, (m + h)

def delta (k i z : ℕ) := ∏ h ∈ rest k i, J((h : ℤ) - i | z)

lemma off (hi : i ∈ Ioc 0 k) (hh : h ∈ rest k i)
    (hu : z.Coprime (Nat.lcmUpto k)) : J((h : ℤ) - i | z) ^ 2 = 1 := by
  obtain ⟨hne, hh⟩ := mem_erase.mp hh
  have ht := mem_Ioc.mp hi
  have hs := mem_Ioc.mp hh
  have hd : ((h : ℤ) - i).natAbs ∣ Nat.lcmUpto k := Cross.upto (by omega) (by omega)
  apply jacobiSym.sq_one
  simpa [Int.gcd, Nat.Coprime] using (hu.of_dvd_right hd).symm

lemma delta_sq (hi : i ∈ Ioc 0 k) (hu : z.Coprime (Nat.lcmUpto k)) :
    delta k i z ^ 2 = 1 := by
  rw [delta, ← prod_pow]
  exact prod_eq_one fun _ hh => off hi hh hu

lemma symbol_prod (s : Finset ℕ) (f : ℕ → ℕ) (z : ℕ) :
    J(((↑(∏ h ∈ s, f h)) : ℤ) | z) = ∏ h ∈ s, J((↑(f h) : ℤ) | z) := by
  induction s using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert h s hh ih =>
    rw [prod_insert hh, prod_insert hh, Nat.cast_mul, jacobiSym.mul_left, ih]

lemma tail_eq (k : ℕ) (hd : z ∣ m + i) :
    J((↑(tailProd m k i) : ℤ) | z) = delta k i z := by
  rw [tailProd, symbol_prod]
  exact prod_congr rfl fun h _ => offset m hd

lemma remove (m : ℕ) (hi : i ∈ Ioc 0 k) : prodI m k = (m + i) * tailProd m k i :=
  (Literature.consecutive m k).symm.trans (mul_prod_erase _ _ hi).symm

lemma cancel (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hx : m + i = z * x) (hy : n + j = z * y)
    (he : prodI m k * A = prodI n k * B) :
    x * (tailProd m k i * A) = y * (tailProd n k j * B) := by
  have hz : 0 < z := by
    have := mem_Ioc.mp hi
    exact Nat.pos_of_mul_pos_right (show 0 < z * x by omega)
  rw [remove m hi, remove n hj, hx, hy] at he
  simp only [mul_assoc] at he
  exact Nat.eq_of_mul_eq_mul_left hz he

lemma signs {u v s t : ℤ} (hu : u ^ 2 = 1) (ht : t ^ 2 = 1) (h : u * s = v * t) :
    u*v = s*t := by
  calc
    _ = (v*t)*(u*t) := by rw [mul_mul_mul_comm, ← sq, ht, mul_one, mul_comm]
    _ = (u*s)*(u*t) := by rw [h]
    _ = _ := by rw [mul_mul_mul_comm, ← sq, hu, one_mul]

theorem center (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hx : m + i = z * x) (hy : n + j = z * y)
    (hu : z.Coprime (Nat.lcmUpto k)) (hc : z.Coprime x)
    (hd : B ∣ Nat.lcmUpto k) (he : prodI m k * A = prodI n k * B) :
    J((↑(x*y) : ℤ) | z) = J((↑(A*B) : ℤ) | z) * delta k i z * delta k j z := by
  have h := congrArg (fun t : ℕ => J((t : ℤ) | z)) (cancel hi hj hx hy he)
  have hz₁ : z ∣ m + i := hx.symm ▸ dvd_mul_right _ _
  have hz₂ : z ∣ n + j := hy.symm ▸ dvd_mul_right _ _
  simp only [Nat.cast_mul, jacobiSym.mul_left, tail_eq k hz₁, tail_eq k hz₂] at h
  rw [Nat.cast_mul, jacobiSym.mul_left, Nat.cast_mul, jacobiSym.mul_left,
    signs (square hc.symm) (by rw [mul_pow, delta_sq hj hu, square (hu.of_dvd_right hd).symm,
      mul_one]) h]
  ac_rfl

end Erdos677.CrossCenter
