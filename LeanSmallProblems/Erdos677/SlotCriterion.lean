module

public import LeanSmallProblems.Erdos677.SlotBalance
public import LeanSmallProblems.Erdos677.StepSharp

/-!
# 677 等价于既约分数族的一条严格宽度不等式

右侧只指定分数，不预设两段起点、相位、共同余因子或连续性。
-/

@[expose] public section
namespace Erdos677.SlotCriterion
open Finset SlotSpan SlotBalance

variable {n x y : ℕ} {r c : ℕ → ℕ}

def admissible (n : ℕ) (r c : ℕ → ℕ) :=
  primitive n r c ∧ balanced n r c ∧ slopes n r c ∧ n + 1 ≤ gap n c

theorem forward (hn : 0 < n) (hxy : x + (n + 1) ≤ y)
    (he : lcmInterval y (n + 1) = lcmInterval x (n + 1)) :
    ∃ r c, admissible n r c ∧ point n r c n = point n r c 0 + n ∧
      point n r c 0 = x + 1 ∧ gap n c = y - x := by
  have hd : 0 < y - x := by omega
  obtain ⟨r,c,t,hp,h⟩ := encode n (Nat.succ_pos x) hd
  have hc (i) (hi : i ≤ n) := (hp i hi).2.1
  have hb : balanced n r c := by
    apply (read (Nat.succ_pos x) hd hp h).mp
    rw [show x.succ = x + 1 by rfl,show x + 1 + (y - x) = y + 1 by omega,
      StepSharp.reindex,StepSharp.reindex,he]
  have h₀ : point n r c 0 = x + 1 := (unique hn hc h (Nat.zero_le _)).2
  have hg := forced hn h
  have hs := ((criterion hn hc (r := r)).mp ⟨_,_,_,h⟩).1
  refine ⟨r,c,⟨hp,hb,hs,by omega⟩,?_,h₀,hg⟩
  rw [h₀,(unique hn hc h le_rfl).2]

theorem backward (ha : admissible n r c) (hw : point n r c n ≤ point n r c 0 + n) :
    ∃ x y, x + (n + 1) ≤ y ∧ lcmInterval y (n + 1) = lcmInterval x (n + 1) ∧
      point n r c 0 = x + 1 ∧ gap n c = y - x := by
  obtain ⟨hp,hb,hs,hg⟩ := ha
  have hc (i) (hi : i ≤ n) := (hp i hi).2.1
  have hd := pos hc
  have h₀ : 0 < point n r c 0 := Nat.mul_pos (hp 0 (Nat.zero_le _)).1
    (Nat.div_pos (Nat.le_of_dvd hd (divides c (Nat.zero_le _))) (hc 0 (Nat.zero_le _)))
  have he := (read h₀ hd hp (exact_fit hc hs hw)).mpr hb
  obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero h₀.ne'
  rw [hx,show x.succ + gap n c = x + gap n c + 1 by omega,
    Nat.succ_eq_add_one,StepSharp.reindex,StepSharp.reindex] at he
  exact ⟨x,x + gap n c,by omega,he.symm,hx,by omega⟩

theorem width_iff (hn : 0 < n) :
    (∀ x y : ℕ, x + (n + 1) ≤ y → lcmInterval y (n + 1) ≠ lcmInterval x (n + 1)) ↔
      ∀ r c, admissible n r c → point n r c 0 + n < point n r c n := by
  constructor
  · intro h r c ha
    by_contra! hw
    obtain ⟨x,y,hxy,he,_⟩ := backward ha hw
    exact h x y hxy he
  · intro h x y hxy he
    obtain ⟨r,c,ha,hw,_⟩ := forward hn hxy he
    exact (h r c ha).ne hw.symm

end Erdos677.SlotCriterion
