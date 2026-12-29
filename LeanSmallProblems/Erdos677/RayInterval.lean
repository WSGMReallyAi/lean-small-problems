module

public import LeanSmallProblems.Erdos677.RayCost
public import LeanSmallProblems.Erdos677.RayPairing
public import LeanSmallProblems.Erdos677.Period

/-!
# 连续区间上的配对与低层分离

只用所有真实比例就可以算出配对后的最大公因数。再把每项换成它与
L_k 的最大公因数重算一次。两个结果之商精确等于单侧缺额。
-/

@[expose] public section
namespace Erdos677.RayInterval
open Finset RaySort RayCost MirrorCost RepeatBase

variable {x y k q r p e : ℕ}

def block (x k : ℕ) (i : Fin k) := x + i.val + 1
def raw (x y k : ℕ) := core (block x k) (block y k)
def low (x y k : ℕ) :=
  core (clip (Nat.lcmUpto k) (block x k)) (clip (Nat.lcmUpto k) (block y k))

lemma pos (x k : ℕ) (i : Fin k) : 0 < block x k i := Nat.succ_pos _

lemma mem (x k : ℕ) (i : Fin k) : block x k i ∈ Ioc x (x + k) := by
  rw [block,mem_Ioc]
  omega

lemma onto (ha : q ∈ Ioc x (x + k)) : ∃ i, block x k i = q := by
  rw [mem_Ioc] at ha
  exact ⟨⟨q - x - 1,by omega⟩,by simp only [block]; omega⟩

lemma whole (x k : ℕ) : univ.lcm (block x k) = lcmInterval x k := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun i _ => dvd_lcmInterval (mem_Ioc.mp (mem x k i)).1
      (mem_Ioc.mp (mem x k i)).2
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨i,rfl⟩ := onto ha
  exact Finset.dvd_lcm (mem_univ i)

lemma repeated (x k : ℕ) : R univ (block x k) ∣ Nat.lcmUpto k := by
  rw [R_dvd_iff]
  intro i _ j _ hn
  have ht : i.val ≠ j.val := fun h => hn (Fin.ext h)
  have ha := Nat.gcd_dvd_left (block x k i) (block x k j)
  have hb := Nat.gcd_dvd_right (block x k i) (block x k j)
  unfold block at *
  rcases lt_or_gt_of_ne ht with h|h
  · exact (Nat.dvd_sub hb ha).trans (Cross.upto (by omega) (by omega))
  exact (Nat.dvd_sub ha hb).trans (Cross.upto (by omega) (by omega))

lemma low_eq (x y : ℕ) (hk : 0 < k) :
    low x y k = ∏ r ∈ Ioc 1 k, debt (row (block y k) r) (row (block x k) r) := by
  have h := separate hk (pos x k) (pos y k) (repeated x k) (repeated y k)
    (by rw [whole]; exact Signal.base_dvd _ _) (by rw [whole]; exact Signal.base_dvd _ _)
    (Nat.lcmUpto_pos k)
  rw [first hk (pos x k) (pos y k),whole,whole] at h
  have hd : 0 < debt (lcmInterval y k) (lcmInterval x k) := JetDefect.defect_pos _ _ _
  exact Nat.eq_of_mul_eq_mul_left hd h.symm

theorem quotient (x y : ℕ) (hk : 0 < k) :
    raw x y k = JetDefect.defect y x k * low x y k := by
  rw [raw,first hk (pos x k) (pos y k),whole,whole,low_eq x y hk]
  rfl

lemma low_pos (x y k : ℕ) : 0 < low x y k := by
  let m : Match k := (Equiv.refl _,Equiv.refl _)
  refine Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (mem_univ m)) ?_
  apply Finset.prod_pos
  intro i _
  have h := positive (pos y k) (Nat.lcmUpto k) (m.2 i)
  exact Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h)

theorem unchanged (x y : ℕ) (hk : 0 < k) :
    raw x y k = low x y k ↔ lcmInterval y k ∣ lcmInterval x k := by
  rw [quotient x y hk]
  change debt _ _ * _ = _ ↔ _
  rw [← MirrorCost.one (lcmInterval_pos x k)]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right (low_pos x y k) (h.trans (one_mul _).symm),
    fun h => by rw [h,one_mul]⟩

theorem criterion (x y : ℕ) (hk : 0 < k) :
    lcmInterval x k = lcmInterval y k ↔
      raw x y k = low x y k ∧ raw y x k = low y x k := by
  rw [unchanged x y hk,unchanged y x hk]
  exact ⟨fun h => ⟨h.symm.dvd,h.dvd⟩,fun h => Nat.dvd_antisymm h.2 h.1⟩

lemma count (x k : ℕ) (hq : 0 < q) :
    #{i | q ∣ block x k i} = (x + k) / q - x / q := by
  rw [← Nat.card_Ioc]
  apply card_bij (fun i _ => block x k i / q)
  · intro i hi
    have ht := mem_Ioc.mp (mem x k i)
    have he := Nat.div_mul_cancel (mem_filter.mp hi).2
    rw [mem_Ioc,Nat.div_lt_iff_lt_mul hq]
    exact ⟨by omega,Nat.div_le_div_right ht.2⟩
  · intro i hi j hj he
    have ht := Nat.div_mul_cancel (mem_filter.mp hi).2
    have hu := Nat.div_mul_cancel (mem_filter.mp hj).2
    rw [he,hu] at ht
    unfold block at ht
    exact Fin.ext (by omega)
  intro a ha
  rw [mem_Ioc,Nat.div_lt_iff_lt_mul hq,Nat.le_div_iff_mul_le hq] at ha
  obtain ⟨i,hi⟩ := onto (x := x) (k := k) (q := a * q) (mem_Ioc.mpr ha)
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [hi]; exact dvd_mul_left _ _⟩,
    by rw [hi,Nat.mul_div_cancel _ hq]⟩

lemma multiple (x k : ℕ) (hp : p.Prime) (he : 0 < e) (hr : 0 < r) :
    p ^ e ∣ row (block x k) r ↔ r ≤ (x + k) / p ^ e - x / p ^ e := by
  rw [power (pos x k) hp he hr,count x k (pow_pos hp.pos e)]

end Erdos677.RayInterval
