module

public import LeanSmallProblems.Erdos677.RayPairing

/-!
# 先在同格配对方向，再在格间取最小公倍数

行列式为单位的两个方向可以恢复该格的缩放公因数。对任意矩形，合并后
就是两侧最小公倍数的缩放公因数。对任意删格，逐格等式仍成立。
-/

@[expose] public section
namespace Erdos677.RayBind
open Finset RationalRead RayScale RayPairing

variable {a b u v s t q i j p e x y k : ℕ} {X Y : Finset ℕ}

def pair (a b u v s t : ℕ) (z : Cell) :=
  (diff (a * u) (b * v) z).gcd (diff (a * s) (b * t) z)

lemma align_iff (q a b u v : ℕ) (z : Cell) :
    q ∣ diff (a * u) (b * v) z ↔ align q u v (a * z.1) (b * z.2) := by
  unfold align
  rw [Nat.modEq_iff_dvd,Int.natCast_dvd,mul_left_comm u a,mul_left_comm v b,
    ← mul_assoc,← mul_assoc]
  rfl

theorem cell (a b : ℕ) (det : v * s = u * t + 1) (z : Cell) :
    pair a b u v s t z = (a * z.1).gcd (b * z.2) := by
  have he (d : ℕ) : d ∣ pair a b u v s t z ↔ d ∣ (a * z.1).gcd (b * z.2) := by
    rw [pair,Nat.dvd_gcd_iff,align_iff,align_iff,Nat.dvd_gcd_iff]
    refine ⟨fun h => RationalTriple.cancel det h.1 h.2,?_⟩
    rintro ⟨hi,hj⟩
    have ht (c d : ℕ) : align _ c d (a * z.1) (b * z.2) :=
      (dvd_mul_of_dvd_right hi c).modEq_zero_nat.trans (dvd_mul_of_dvd_right hj d).zero_modEq_nat
    exact ⟨ht u v,ht s t⟩
  exact Nat.dvd_antisymm ((he _).mp (dvd_refl _)) ((he _).mpr (dvd_refl _))

lemma witness {α : Type*} {X : Finset α} {f : α → ℕ}
    (hp : p.Prime) (he : 0 < e) (hd : p ^ e ∣ X.lcm f) :
    ∃ z ∈ X, p ^ e ∣ f z := by
  by_cases hz : ∀ z ∈ X, f z ≠ 0
  · have hs : X.lcm f ≠ 0 := by simpa [Finset.lcm_eq_zero_iff] using hz
    rw [hp.pow_dvd_iff_le_factorization hs,factorization_lcm hz,
      Finset.le_sup_iff (by simpa using he)] at hd
    obtain ⟨z,ha,hb⟩ := hd
    exact ⟨z,ha,(hp.pow_dvd_iff_le_factorization (hz z ha)).mpr hb⟩
  push Not at hz
  obtain ⟨z,ha,hb⟩ := hz
  exact ⟨z,ha,by rw [hb]; exact dvd_zero _⟩

lemma scaled (hx : X.Nonempty) (hp : p.Prime) (hd : p ^ e ∣ a * X.lcm id) :
    ∃ i ∈ X, p ^ e ∣ a * i := by
  obtain ⟨r,l,hr,hl,he⟩ := Nat.dvd_mul.mp hd
  obtain ⟨f,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp
    (show l ∣ p ^ e by rw [← he]; exact dvd_mul_left _ _)
  rw [← he]
  by_cases hf : f = 0
  · obtain ⟨i,hi⟩ := hx
    exact ⟨i,hi,Nat.mul_dvd_mul hr (by simp [hf])⟩
  obtain ⟨i,hi,hh⟩ := witness hp (Nat.pos_of_ne_zero hf) hl
  exact ⟨i,hi,Nat.mul_dvd_mul hr hh⟩

theorem rectangle (hx : X.Nonempty) (hy : Y.Nonempty) (a b : ℕ)
    (det : v * s = u * t + 1) :
    (X ×ˢ Y).lcm (pair a b u v s t) = weight (X.lcm id) (Y.lcm id) a b := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro z hz
    rw [cell a b det]
    obtain ⟨hi,hj⟩ := mem_product.mp hz
    exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul_left a (Finset.dvd_lcm hi)))
      ((Nat.gcd_dvd_right _ _).trans (Nat.mul_dvd_mul_left b (Finset.dvd_lcm hj)))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  obtain ⟨hi,hj⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨i,hi,hi'⟩ := scaled hx hp hi
  obtain ⟨j,hj,hj'⟩ := scaled hy hp hj
  apply dvd_trans _ (Finset.dvd_lcm (b := (i,j)) (mem_product.mpr ⟨hi,hj⟩))
  rw [cell a b det]
  exact Nat.dvd_gcd hi' hj'

theorem interval (x y : ℕ) (hk : 0 < k) (hc : a.Coprime b)
    (det : v * s = u * t + 1) :
    (Ioc x (x + k) ×ˢ Ioc y (y + k)).lcm (pair a b u v s t) =
      extra (JetDefect.defect y x k) (JetDefect.defect x y k) a b * JetDefect.common x y k := by
  rw [rectangle (show (Ioc x (x + k)).Nonempty from ⟨x+1,mem_Ioc.mpr (by omega)⟩)
    (show (Ioc y (y + k)).Nonempty from ⟨y+1,mem_Ioc.mpr (by omega)⟩) a b det]
  exact RayScale.interval hc x y k

/-- 不同实际比例在同一检验方向上的差，都由原始公因数乘行列式给出。 -/
theorem determinant (u v : ℕ) (z : Cell) :
    diff u v z = diff u v (bot z,top z) * g z := by
  unfold diff
  change _ = ((↑(v * top z) : ℤ) - ↑(u * bot z)).natAbs * g z
  rw [← Int.natAbs_natCast (g z),← Int.natAbs_mul,sub_mul,← Nat.cast_mul,
    ← Nat.cast_mul,mul_assoc,mul_assoc,second,first]

theorem factor (a b : ℕ) (det : v * s = u * t + 1) (z : Cell) :
    pair a b u v s t z = (a * bot z).gcd (b * top z) * g z := by
  rw [cell a b det,← Nat.gcd_mul_right,mul_assoc,mul_assoc,first,second]

end Erdos677.RayBind
