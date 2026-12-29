module

public import LeanSmallProblems.Erdos677.SlotPath

/-!
# 低层相位与共同损耗给出的拼接定理

只查共同损耗涉及的素数。由此把严格宽度问题化为某一个归一化行列式严格增大。
-/

@[expose] public section
namespace Erdos677.SlotJoin
open Finset SlotSpan SlotPair SlotBalance SlotPath SlotCriterion

variable {n H : ℕ} {r c f : ℕ → ℕ}

def phase (n H : ℕ) (f : ℕ → ℕ) :=
  ∀ p : ℕ, p.Prime → p ∣ H → ∀ i < n, f (i + 1) ≡ f i + 1 [MOD p]

def budget (n H : ℕ) (f : ℕ → ℕ) :=
  (∏ i ∈ range (n + 1), f i) ∣ H * (range (n + 1)).lcm f

lemma unit (hp : primitive n r c) (he : cost n c ∣ H)
    (hs : phase n H (point n r c)) (i : ℕ) (hi : i < n) :
    factor n c i (i + 1) = 1 := by
  by_contra h
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h
  have hv := hd.trans ((dvd_prod_of_mem (fun j => factor n c j (j + 1))
    (mem_range.mpr hi)).trans he)
  rw [SlotShape.common (fun j hj => (hp j hj).2.1) (by omega : i ≤ n) (by omega)] at hd
  have ha : p ∣ point n r c i :=
    dvd_mul_of_dvd_right (hd.trans (Nat.gcd_dvd_left _ _)) _
  have hb : p ∣ point n r c (i + 1) :=
    dvd_mul_of_dvd_right (hd.trans (Nat.gcd_dvd_right _ _)) _
  have hh := Nat.modEq_zero_iff_dvd.mp
    ((hs p hp' hv i hi).symm.trans (Nat.modEq_zero_iff_dvd.mpr hb))
  exact hp'.not_dvd_one ((Nat.dvd_add_right ha).mp hh)

theorem merge (hn : 0 < n) (hp : primitive n r c) (he : cost n c ∣ H)
    (hs : phase n H (point n r c)) :
    (∃ X d t, fit n X d r c t) ↔
      ∀ i < n, det r c i (i + 1) = (c i).gcd (c (i + 1)) := by
  rw [SlotPair.all hn (fun j hj => (hp j hj).2.1)]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have ha := Nat.div_mul_cancel (SlotPair.dvd c (by omega : i ≤ n) (by omega : i + 1 ≤ n))
  rw [← factor,unit hp he hs i hi,one_mul] at ha
  exact and_iff_right ha

lemma load (x n : ℕ) : budget n n.factorial (fun i => x + 1 + i) := by
  rw [budget,StepSharp.reindex,← prod_Ioc_eq_prod_range]
  exact prod_dvd_factorial_mul_lcmInterval x n

lemma charge_left (hp : primitive n r c) (hb : budget n H (point n r c)) :
    cost n c ∣ H :=
  charge hp (fun i hi => Nat.mul_pos (hp i hi).1 (SlotShape.pos hp hi))
    (fun _ _ => dvd_mul_left _ _) hb

theorem excess (ha : admissible n r c) (i : ℕ) (hi : i < n) :
    (c i).gcd (c (i + 1)) ≤ det r c i (i + 1) :=
  Nat.le_of_dvd (Nat.sub_pos_of_lt (ha.2.2.1 i hi)) (gcd_dvd _ _ _ _)

theorem strict_iff (hn : 0 < n) :
    (∀ x y : ℕ, x + (n + 1) ≤ y → lcmInterval y (n + 1) ≠ lcmInterval x (n + 1)) ↔
    ∀ r c, admissible n r c → budget n n.factorial (point n r c) →
      phase n n.factorial (point n r c) →
      ∃ i < n, (c i).gcd (c (i + 1)) < det r c i (i + 1) := by
  rw [width_iff hn]
  constructor
  · intro h r c ha hb hs
    by_contra! hle
    have he := (merge hn ha.1 (charge_left ha.1 hb) hs).mpr
      (fun i hi => le_antisymm (hle i hi) (excess ha i hi))
    exact (h r c ha).not_ge (((criterion hn (fun i hi => (ha.1 i hi).2.1)).mp he).2)
  · intro h r c ha
    by_contra! hw
    have hc (i : ℕ) (hi : i ≤ n) := (ha.1 i hi).2.1
    have hf := exact_fit hc ha.2.2.1 hw
    have hu (i) (hi : i ≤ n) := (unique hn hc hf hi).2
    have hp : 0 < point n r c 0 :=
      Nat.mul_pos (ha.1 0 (Nat.zero_le _)).1 (SlotShape.pos ha.1 (Nat.zero_le _))
    obtain ⟨x,hx⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have hb : budget n n.factorial (point n r c) := by
      have hv (i) (hi : i ∈ range (n + 1)) : point n r c i = x + 1 + i := by
        rw [hu i (Nat.le_of_lt_succ (mem_range.mp hi)),hx]
      rw [budget,prod_congr rfl hv,lcm_congr rfl hv]
      exact load x n
    have hs : phase n n.factorial (point n r c) := by
      intro p _ _ i hi
      rw [hu (i + 1) hi,hu i (by omega),add_assoc]
    obtain ⟨i,hi,he⟩ := h r c ha hb hs
    exact he.ne ((merge hn ha.1 (charge_left ha.1 hb) hs).mp ⟨_,_,_,hf⟩ i hi).symm

end Erdos677.SlotJoin
