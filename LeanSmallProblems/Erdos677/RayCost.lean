module

public import LeanSmallProblems.Erdos677.RaySort

/-!
# 所有真实配对的既约分子积的最大公因数

第一重给出两侧最小公倍数的单向缺额。若已知一个公因数吸收两侧全部重复，
其余重数带来的代价可以只用截断后的数据精确计算。
-/

@[expose] public section
namespace Erdos677.RayCost
open Finset RepeatBase RaySort MirrorCost

variable {k L r A : ℕ} {X Y : Fin k → ℕ}

def cost (X Y : Fin k → ℕ) (m : Match k) : ℕ := ∏ i, debt (Y (m.2 i)) (X (m.1 i))

def core (X Y : Fin k → ℕ) : ℕ := univ.gcd (cost X Y)

def clip (L : ℕ) (X : Fin k → ℕ) (i : Fin k) : ℕ := (X i).gcd L

lemma complement (X Y : Fin k → ℕ) (m : Match k) :
    cost X Y m * (∏ i, paired X Y m i) = ∏ i, Y i := by
  rw [cost,← prod_mul_distrib,← Equiv.prod_comp m.2 Y]
  apply prod_congr rfl
  intro i _
  rw [debt,paired,Nat.gcd_comm (X _),Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

/-- 同一固定乘积下，取最大公因数与最小公倍数对偶。 -/
lemma dual {ι : Type*} [Fintype ι] [Nonempty ι] (f g : ι → ℕ) (hA : 0 < A)
    (h : ∀ i, f i * g i = A) : univ.gcd f * univ.lcm g = A := by
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hf : 0 < f i := Nat.pos_of_mul_pos_right ((h i).symm ▸ hA : 0 < f i * g i)
  have hl := Finset.lcm_dvd (s := univ) (f := g)
    (fun j _ => show g j ∣ A from ⟨f j,by rw [mul_comm,h]⟩)
  have hd : univ.gcd f ∣ A := (Finset.gcd_dvd (mem_univ i)).trans
    (show f i ∣ A from ⟨g i,(h i).symm⟩)
  apply Nat.dvd_antisymm
  · obtain ⟨t,ht⟩ := hd
    rw [ht,Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (mem_univ i)) hf)]
    apply Finset.lcm_dvd
    intro j _
    rw [← Nat.mul_dvd_mul_iff_left (Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (mem_univ i)) hf),
      ← ht,← h j]
    exact Nat.mul_dvd_mul (Finset.gcd_dvd (mem_univ j)) (dvd_refl _)
  have hp := Nat.pos_of_dvd_of_pos hl hA
  obtain ⟨t,ht⟩ := hl
  rw [ht,mul_comm (univ.lcm g),Nat.mul_dvd_mul_iff_right hp]
  apply Finset.dvd_gcd
  intro j _
  have hj : 0 < g j := Nat.pos_of_mul_pos_left ((h j).symm ▸ hA : 0 < f j * g j)
  rw [← Nat.mul_dvd_mul_iff_right hj,h j,ht,mul_comm (univ.lcm g)]
  exact Nat.mul_dvd_mul (dvd_refl _) (Finset.dvd_lcm (mem_univ j))

theorem levels (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i) :
    core X Y = ∏ r ∈ Ioc 0 k, debt (row Y r) (row X r) := by
  have hp : 0 < ∏ i, Y i := prod_pos fun i _ => hy i
  have ht := dual _ _ hp (complement X Y)
  rw [RaySort.optimal hx hy] at ht
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left (ht.symm ▸ hp))
  rw [core,ht,← mass hy,← prod_mul_distrib]
  symm
  apply prod_congr rfl
  intro r _
  rw [debt,shared,Nat.gcd_comm (row X _),Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

lemma first (hk : 0 < k) (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i) :
    core X Y = debt (univ.lcm Y) (univ.lcm X) *
      ∏ r ∈ Ioc 1 k, debt (row Y r) (row X r) := by
  have he : Ioc 0 k = insert 1 (Ioc 1 k) := by
    ext i
    simp only [mem_insert,mem_Ioc]
    omega
  rw [levels hx hy,he,prod_insert (by simp)]
  simp only [row,level_one]

lemma positive (hx : ∀ i, 0 < X i) (L : ℕ) (i : Fin k) : 0 < clip L X i :=
  Nat.gcd_pos_of_pos_left _ (hx i)

lemma trim (hx : ∀ i, 0 < X i) (hr : 0 < r) (L : ℕ) :
    row (clip L X) r = (row X r).gcd L := by
  have aux (p e : ℕ) (hp : p.Prime) :
      p ^ e ∣ row (clip L X) r ↔ p ^ e ∣ (row X r).gcd L := by
    by_cases he : e = 0
    · simp [he]
    have ht := Nat.pos_of_ne_zero he
    rw [Nat.dvd_gcd_iff,power (positive hx L) hp ht hr,power hx hp ht hr]
    by_cases hl : p ^ e ∣ L <;> simp [clip,Nat.dvd_gcd_iff,hl,hr.not_ge]
  exact Nat.dvd_antisymm
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p e hp => (aux p e hp).mp)
    ((Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p e hp => (aux p e hp).mpr)

lemma kept (hx : ∀ i, 0 < X i) (hr : 1 < r) (hd : R univ X ∣ L) :
    row (clip L X) r = row X r := by
  rw [trim hx (by omega)]
  apply Nat.gcd_eq_left
  exact (level_antitone univ X (fun i _ => hx i) (by decide : 0 < 2) hr).trans
    ((level_two univ X (fun i _ => hx i)).dvd.trans hd)

theorem separate (hk : 0 < k) (hx : ∀ i, 0 < X i) (hy : ∀ i, 0 < Y i)
    (hX : R univ X ∣ L) (hY : R univ Y ∣ L) (hL : L ∣ univ.lcm X) (hR : L ∣ univ.lcm Y)
    (hl : 0 < L) :
    core X Y = debt (univ.lcm Y) (univ.lcm X) * core (clip L X) (clip L Y) := by
  have hm (Z : Fin k → ℕ) (hz : ∀ i, 0 < Z i) (hd : L ∣ univ.lcm Z) :
      univ.lcm (clip L Z) = L := by
    have he := trim hz one_pos L
    simpa only [row,level_one,Nat.gcd_eq_right hd] using he
  rw [first hk hx hy,first hk (positive hx L) (positive hy L),hm X hx hL,hm Y hy hR,
    (MirrorCost.one hl).mpr (dvd_refl _),one_mul]
  congr 1
  apply prod_congr rfl
  intro r hr
  rw [kept hx (mem_Ioc.mp hr).1 hX,kept hy (mem_Ioc.mp hr).1 hY]

end Erdos677.RayCost
