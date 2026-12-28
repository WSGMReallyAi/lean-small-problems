module

public import LeanSmallProblems.Erdos677

/-!
# 两个起点的首次命中和长度推进

一次推进同时读取全部已经出现的素数幂，取另一侧最迟的首次出现位置。
定义不需要知道待判断的反例长度。下标从 1 开始。
-/

@[expose] public section
namespace Erdos677.EscapeClock
open Finset
variable {m n k q s t : ℕ}

def first (a q : ℕ) := q - a % q

theorem first_pos (a : ℕ) (hq : 0 < q) : 0 < first a q :=
  Nat.sub_pos_of_lt (Nat.mod_lt _ hq)

theorem first_hit (a : ℕ) (hq : 0 < q) : q ∣ a + first a q := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [← Nat.mod_add_mod,first,Nat.add_sub_of_le (Nat.mod_lt a hq).le,Nat.mod_self]

theorem first_le (h : m < n) (hd : q ∣ n) : first m q ≤ n - m := by
  have hq := Nat.pos_of_dvd_of_pos hd (by omega)
  by_contra! hn
  unfold first at hn
  have he : (m % q + (n - m)) % q = 0 := by
    rw [Nat.mod_add_mod,Nat.add_sub_of_le h.le,Nat.dvd_iff_mod_eq_zero.mp hd]
  rw [Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem arrival (hq : IsPrimePow q) :
    first m q ≤ k ↔ q ∣ lcmInterval m k := by
  constructor
  · intro h
    exact (first_hit _ hq.pos).trans (dvd_lcmInterval
      (Nat.lt_add_of_pos_right (first_pos _ hq.pos)) (Nat.add_le_add_left h _))
  · intro h
    obtain ⟨p,e,hp,he,rfl⟩ := (isPrimePow_nat_iff _).mp hq
    obtain ⟨x,hx,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
    exact (first_le hl hd).trans (by omega)

def visible (a t : ℕ) := (Iic (a + t)).filter fun q => IsPrimePow q ∧ first a q ≤ t

theorem mem_visible : q ∈ visible m t ↔ IsPrimePow q ∧ q ∣ lcmInterval m t := by
  rw [visible,mem_filter,mem_Iic]
  constructor
  · rintro ⟨_,hp,h⟩
    exact ⟨hp,(arrival hp).mp h⟩
  · rintro ⟨hp,h⟩
    have he := (arrival hp).mpr h
    refine ⟨?_,hp,he⟩
    exact (Nat.le_of_dvd (add_pos_of_nonneg_of_pos (Nat.zero_le m) (first_pos m hp.pos))
      (first_hit m hp.pos)).trans (Nat.add_le_add_left he _)

def waitFor (m n t : ℕ) := (visible m t).sup (first n)

theorem wait_le : waitFor m n t ≤ s ↔ lcmInterval m t ∣ lcmInterval n s := by
  rw [waitFor,Finset.sup_le_iff]
  constructor
  · intro h
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    have hq : IsPrimePow (p ^ e) :=
      (isPrimePow_nat_iff _).mpr ⟨p,e,hp,Nat.pos_of_ne_zero he,rfl⟩
    exact (arrival hq).mp (h _ (mem_visible.mpr ⟨hq,hd⟩))
  · intro h q hq
    obtain ⟨hp,hd⟩ := mem_visible.mp hq
    exact (arrival hp).mpr (hd.trans h)

def advance (m n t : ℕ) := max t (max (waitFor m n t) (waitFor n m t))

theorem advance_le :
    advance m n t ≤ s ↔ t ≤ s ∧ lcmInterval m t ∣ lcmInterval n s ∧
      lcmInterval n t ∣ lcmInterval m s := by
  simp only [advance,max_le_iff,wait_le]

theorem extensive (m n t : ℕ) : t ≤ advance m n t := le_max_left _ _

theorem monotone_wait (m n : ℕ) : Monotone (waitFor m n) := by
  intro a b hab
  apply Finset.sup_mono
  intro x hx
  simp only [visible,mem_filter,mem_Iic] at hx ⊢
  exact ⟨hx.1.trans (by omega),hx.2.1,hx.2.2.trans hab⟩

theorem mono (m n : ℕ) : Monotone (advance m n) := by
  intro a b hab
  exact max_le_max hab (max_le_max (monotone_wait m n hab) (monotone_wait n m hab))

theorem fixed : advance m n k = k ↔ lcmInterval m k = lcmInterval n k := by
  constructor
  · intro h
    have he := advance_le.mp h.le
    exact Nat.dvd_antisymm he.2.1 he.2.2
  · intro h
    exact le_antisymm (advance_le.mpr ⟨le_rfl,by rw [h],by rw [h]⟩) (extensive m n k)

theorem zero (m n : ℕ) : advance m n 0 = 0 := by
  rw [fixed]
  simp [lcmInterval]

end Erdos677.EscapeClock
