module

public import LeanSmallProblems.Erdos677.CutLocal

/-!
# 用一个素数排除短周期

当 p 不整除 k 时，模 p 余 1 的位置比余 0 的位置多一个。
因此，若各类的权重和为零，则所有权重模 d 相同只可能全部模 d 为零。
-/

@[expose] public section
namespace Erdos677.CutShift
open Finset CutApply CutSeries CutPacking
variable {k m n N L p h : ℕ} {d c : ℤ} {u f g f' g' : ℕ → ℤ} {B : ℝ}

theorem adjacent (hk : 0 < k) (hp : 1 < p) (hd : ¬p ∣ k) :
    #{i ∈ Ioc 0 k | i % p = 1} = #{i ∈ Ioc 0 k | i % p = 0} + 1 := by
  let T := {i ∈ Ioc 0 k | i % p = 1}
  have h1 : 1 ∈ T := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hk⟩,Nat.mod_eq_of_lt hp⟩
  have he : #{i ∈ Ioc 0 k | i % p = 0} = (T.erase 1).card := by
    apply card_bij (fun i _ ↦ i + 1)
    · intro i hi
      obtain ⟨hI,hz⟩ := mem_filter.mp hi
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hI
      have hne : i ≠ k := fun he ↦ hd (he ▸ Nat.dvd_of_mod_eq_zero hz)
      have h0 : i % p = 0 % p := by simpa using hz
      apply mem_erase.mpr
      exact ⟨by omega, mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
        (Nat.add_mod_eq_add_mod_right 1 h0).trans (by simp [Nat.mod_eq_of_lt hp])⟩⟩
    · intros; omega
    · intro j hj
      obtain ⟨hne,hT⟩ := mem_erase.mp hj
      obtain ⟨hI,he⟩ := mem_filter.mp hT
      obtain ⟨ha,hb⟩ := mem_Ioc.mp hI
      have hstep : (j - 1) + 1 ≡ 0 + 1 [MOD p] := by
        rw [Nat.sub_add_cancel ha, zero_add]
        exact he.trans (Nat.mod_eq_of_lt hp).symm
      have hz : (j - 1) ≡ 0 [MOD p] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hstep
      exact ⟨j-1,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
        Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hz)⟩,by omega⟩
  rw [he, card_erase_of_mem h1]
  have : 0 < T.card := card_pos.mpr ⟨1,h1⟩
  change T.card = T.card - 1 + 1
  omega

theorem shift (hk : 0 < k) (hp : p.Prime) (hd : ¬p ∣ k)
    (hh : h ≤ p - 1) (hn : h * (p - 1) ≤ N)
    (hw : ∑ i ∈ Ioc 0 k, (u i).natAbs < p ^ h) (hz : ∀ r ≤ N, moment k u r = 0)
    (hu : ∀ i ∈ Ioc 0 k, d ∣ u i + c) : d ∣ c := by
  have hf (j : ℕ) (hj : j < p) : d ∣ (#{i ∈ Ioc 0 k | i % p = j} : ℤ) * c := by
    have he : d ∣ ∑ i ∈ Ioc 0 k with i % p = j, (u i + c) :=
      dvd_sum fun i hi ↦ hu i (mem_filter.mp hi).1
    rwa [sum_add_distrib, CutResidue.fiber hz hp hh hn hw hj, zero_add, sum_const,
      nsmul_eq_mul] at he
  have he := dvd_sub (hf 1 hp.one_lt) (hf 0 hp.pos)
  rwa [adjacent hk hp.one_lt hd, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    add_sub_cancel_left] at he

/-- 若行侧逐项差都是 d 的倍数，总和相差 k 的倍数，则总和相差 kd 的倍数。 -/
theorem lift (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N (k * (2 * L)))
    (hp : p.Prime) (hpk : ¬p ∣ k) (hh : h ≤ p - 1) (hr : h * (p - 1) ≤ N)
    (hw : k * (2 * L) < p ^ h)
    (hf : box k L f) (hg : box k L g) (hf' : box k L f') (hg' : box k L g')
    (hb : total k f = total k g) (hb' : total k f' = total k g')
    (hv : CutGrid.variation m n k f g ≤ B) (hv' : CutGrid.variation m n k f' g' ≤ B)
    (hl : limit m n k L B) (he : (k : ℤ) ∣ total k f - total k f')
    (ha : ∀ i ∈ Ioc 0 k, d ∣ f i - f' i) :
    (k : ℤ) * d ∣ total k f - total k f' := by
  obtain ⟨c,hc,hz⟩ := CutLocal.congruent hk hm hn hd ht hf hg hf' hg' hb hb' hv hv' hl
    ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).mpr he).symm
  have hdc : d ∣ c := shift hk hp hpk hh hr
    ((weight_bound (center_bound hf hf' hc)).trans_lt hw) (fun r h ↦ (hz r h).1)
    (fun i hi ↦ by simpa [centered] using ha i hi)
  have he' := (hz 0 (Nat.zero_le _)).1
  simp only [moment, centered, pow_zero, mul_one, sum_sub_distrib, sum_const, Nat.card_Ioc,
    Nat.sub_zero, nsmul_eq_mul] at he'
  rw [total, total, sub_eq_zero.mp he']
  exact mul_dvd_mul_left _ hdc

/-- 例如，标号为 d 及 0 的一个非平凡平衡割，不允许 k 整除 d 乘以其中一侧的行数。 -/
theorem forbidden {t : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hn : 2 * k ≤ n)
    (hd : lcmInterval m k ∣ lcmInterval n k) (ht : height m n k N (k * (2 * L)))
    (hp : p.Prime) (hpk : ¬p ∣ k) (hh : h ≤ p - 1) (hr : h * (p - 1) ≤ N)
    (hw : k * (2 * L) < p ^ h)
    (hf : box k L f) (hg : box k L g) (hb : total k f = total k g)
    (hv : CutGrid.variation m n k f g ≤ B) (hB : 0 ≤ B) (hl : limit m n k L B)
    (ha : ∀ i ∈ Ioc 0 k, d ∣ f i) (hd' : 0 < d) (ht' : 0 < t) (hl' : t < k)
    (he : total k f = d * t) : ¬(k : ℤ) ∣ d * t := by
  intro hc
  have hz : box k L (fun _ ↦ 0) := fun _ _ ↦ by simp
  have hv' : CutGrid.variation m n k (fun _ ↦ 0) (fun _ ↦ 0) ≤ B := by
    simpa [CutGrid.variation] using hB
  have he' : total k (fun _ ↦ 0) = 0 := by simp [total]
  have h := lift (d := d) hk hm hn hd ht hp hpk hh hr hw hf hg hz hz hb rfl hv hv' hl
    (by rw [he, he', sub_zero]; exact hc) (fun i hi ↦ by simpa using ha i hi)
  rw [he, he', sub_zero] at h
  have hle := Int.le_of_dvd (by positivity : 0 < d * (t : ℤ)) h
  rw [mul_comm] at hle
  exact (mul_lt_mul_of_pos_left (by exact_mod_cast hl' : (t : ℤ) < k) hd').not_ge hle

end Erdos677.CutShift
