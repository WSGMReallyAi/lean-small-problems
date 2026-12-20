module

public import LeanSmallProblems.Erdos677.Matrix

/-!
# Erdős 677 任意仿射式在全矩阵上的加强同余

保留每格一份基础模数及由方向决定的第二份因子。不限于直线上的格子。
-/

@[expose] public section
namespace Erdos677.AffineLaw
open Finset Packets Lift Period

def weight (k A B : ℕ) (a b : ℤ) (z : ℕ × ℕ) : ℕ :=
  let h := first k A (z.2 - 1)
  let l := first k B (z.1 - 1)
  let r : ℤ := h.gcd l
  (a * (l / r) + b * (h / r)).natAbs

def modulus (m n k A B : ℕ) (a b : ℤ) (z : ℕ × ℕ) : ℕ :=
  let u := packet m n k z
  u * u.gcd (weight k A B a b z)

def read (m n k A B : ℕ) (a b c : ℤ) (S : Finset (ℕ × ℕ)) : ℕ :=
  ∏ z ∈ S, (modulus m n k A B a b z).gcd (c - a * z.1 - b * z.2).natAbs

variable {m n k A B : ℕ} {S : Finset (ℕ × ℕ)}

theorem between (m n k A B : ℕ) (a b : ℤ) (z : ℕ × ℕ) :
    packet m n k z ∣ modulus m n k A B a b z ∧
      modulus m n k A B a b z ∣ packet m n k z ^ 2 :=
  ⟨dvd_mul_right _ _, by rw [sq]; exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left _ _)⟩

def fullModulus (m n k A B : ℕ) (a b : ℤ) (z : ℕ × ℕ) : ℕ :=
  cell m n z * (packet m n k z).gcd (weight k A B a b z)

private lemma lifted {i j : ℕ} (hi : i < k) (hj : j < k)
    (ha : 0 < A) (he : prodI m k * A = prodI n k * B) (a b : ℤ) :
    (fullModulus m n k A B a b (i + 1,j + 1) : ℤ) ∣
      a * ↑(m + i + 1) + b * ↑(n + j + 1) := by
  let x := m + i + 1
  let y := n + j + 1
  let g := x.gcd y
  let u := g / g.gcd (Nat.lcmUpto k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by unfold x; omega)
  obtain ⟨hc,hm⟩ := primitive hi hj ha he
  have hf := forms_eq (Nat.coprime_div_gcd_div_gcd hg).isCoprime hc hm a b
  have h : u.gcd (weight k A B a b (i + 1,j + 1)) ∣
      (a * ↑(x / g) + b * ↑(y / g)).natAbs := by
    rw [← show u.gcd (a * ↑(x / g) + b * ↑(y / g)).natAbs =
      u.gcd (weight k A B a b (i + 1,j + 1)) from hf]
    exact Nat.gcd_dvd_right _ _
  have hd : (fullModulus m n k A B a b (i + 1,j + 1) : ℤ) ∣
      (g : ℤ) * (a * ↑(x / g) + b * ↑(y / g)) := by
    unfold fullModulus packet cell
    simp only [← Nat.add_assoc,Nat.cast_mul]
    exact mul_dvd_mul dvd_rfl (Int.natCast_dvd.mpr h)
  have hx : (g : ℤ) * ↑(x / g) = x := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hy : (g : ℤ) * ↑(y / g) = y := by exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  rw [mul_add,mul_left_comm (g : ℤ) a,mul_left_comm (g : ℤ) b,hx,hy] at hd
  exact hd

theorem full_dvd {z : ℕ × ℕ} (hz : z ∈ grid k) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (a b : ℤ) :
    (fullModulus m n k A B a b z : ℤ) ∣
      a * ((m : ℤ) + z.1) + b * ((n : ℤ) + z.2) := by
  rcases z with ⟨i,j⟩
  simp only [grid,mem_product,mem_Ioc] at hz
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  simpa only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one,add_assoc] using
    lifted (by omega : i < k) (by omega : j < k) ha he a b

theorem local_dvd {z : ℕ × ℕ} (hz : z ∈ grid k) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (a b : ℤ) :
    (modulus m n k A B a b z : ℤ) ∣
      a * ((m : ℤ) + z.1) + b * ((n : ℤ) + z.2) := by
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul (packet_dvd m n k z) dvd_rfl))
    (full_dvd hz ha he a b)

private lemma gcd_shift {q : ℕ} {x y : ℤ} (h : (q : ℤ) ∣ x - y) :
    q.gcd x.natAbs = q.gcd y.natAbs := by
  have step {x y : ℤ} (he : (q : ℤ) ∣ x - y) : q.gcd x.natAbs ∣ q.gcd y.natAbs := by
    have hd := Nat.gcd_dvd_left q x.natAbs
    exact Nat.dvd_gcd hd (Int.natCast_dvd.mp ((dvd_sub_right
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))).mp
        ((Int.natCast_dvd_natCast.mpr hd).trans he)))
  exact Nat.dvd_antisymm (step h) (step (by rw [← neg_sub,dvd_neg]; exact h))

/-- 小素数层也保留时，对重复的整除要求取最小公倍数。 -/
theorem full_read (hs : S ⊆ grid k) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (a b c : ℤ) :
    S.lcm (fun z ↦ (fullModulus m n k A B a b z).gcd (c - a * z.1 - b * z.2).natAbs) ∣
      (a * m + b * n + c).natAbs := by
  apply Finset.lcm_dvd
  intro z hz
  have hh : (fullModulus m n k A B a b z : ℤ) ∣
      (a * m + b * n + c) - (c - a * z.1 - b * z.2) := by
    convert full_dvd (hs hz) ha he a b using 1
    ring
  rw [← gcd_shift hh]
  exact Nat.gcd_dvd_right _ _

/-- 一条本原同余等价于所有方向的截断读数同时正确。 -/
theorem all_directions {x y a b : ℤ} {u : ℕ} (h : IsCoprime x y) (h' : IsCoprime a b) :
    a * x ≡ b * y [ZMOD (u : ℤ)] ↔
      ∀ c d : ℤ, u.gcd (c * x + d * y).natAbs = u.gcd (c * b + d * a).natAbs := by
  refine ⟨fun he ↦ forms_eq h h' he,fun he ↦ ?_⟩
  have ht := he a (-b)
  rw [neg_mul,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg,mul_comm b a,sub_self,
    Int.natAbs_zero,Nat.gcd_zero_right] at ht
  exact (Int.modEq_iff_dvd.mpr (Int.natCast_dvd.mpr (Nat.gcd_eq_left_iff_dvd.mp ht))).symm

theorem exact_read (hs : S ⊆ grid k) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (a b c : ℤ) :
    read m n k A B a b c S =
      (∏ z ∈ S, modulus m n k A B a b z).gcd (a * m + b * n + c).natAbs := by
  have hc : (↑S : Set (ℕ × ℕ)).Pairwise (fun z t ↦
      (modulus m n k A B a b z).Coprime (modulus m n k A B a b t)) := by
    intro z hz t ht hne
    exact Nat.Coprime.of_dvd (between _ _ _ _ _ _ _ _).2 (between _ _ _ _ _ _ _ _).2
      ((Packets.coprime m n le_rfl (hs hz) (hs ht) hne).pow 2 2)
  rw [Distribution.gcd_product hc]
  refine prod_congr rfl fun z hz ↦ Eq.symm (gcd_shift ?_)
  convert local_dvd (hs hz) ha he a b using 1
  ring

theorem forced (hs : S ⊆ grid k) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (a b c : ℤ) :
    read m n k A B a b c S ∣ (a * m + b * n + c).natAbs := by
  rw [exact_read hs ha he]
  exact Nat.gcd_dvd_right _ _

/-- 方向 (1,t) 的第二层在同一窗口中恰为窗口商与区域乘积的最大公因数。 -/
theorem window {D u l : ℕ} {t : ℤ} (hs : S ⊆ grid k) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) (hl : l ≤ k)
    (hy : ∀ z ∈ S, n + z.2 ∈ Ioc u (u + l))
    (hd : ∀ z ∈ S, ((↑(m + z.1) : ℤ) + t * ↑(n + z.2)).natAbs = D) :
    (∏ z ∈ S, modulus m n k A B 1 t z) = Overlap.mass m n k S *
      (Overlap.mass m n k S).gcd (Diagonal.residual D u l) := by
  rw [line_eq ha he hl hs hy hd]
  simp only [modulus,weight,one_mul,prod_mul_distrib,Overlap.mass,reducedForm]

end Erdos677.AffineLaw
