module

public import LeanSmallProblems.Erdos677.StepScale

/-!
# 原始碰撞与一次端点比较

S 只有基数、所在窗口、最小公倍数及首项幂上界的要求。
不要求 S 连续，甚至不要求窗口的端点在 S 中。
-/

@[expose] public section
namespace Erdos677.StepSpan
open Finset

variable {n x y d q : ℕ} {S : Finset ℕ}

lemma sign (hn : 0 < n) (hxy : x < y) (hp : q ∣ d)
    (h : n * (y + 1) ≤ (n + q) * (x + 1)) :
    (x + 1) * (y + (n + 1) + d) < (x + (n + 1)) * (y + 1) ↔ d = 0 := by
  constructor
  · intro hs
    by_contra hne
    have hd := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hp
    nlinarith [Nat.mul_le_mul_right (x + 1) hd]
  · rintro rfl
    nlinarith [Nat.mul_lt_mul_of_pos_left hxy hn]

lemma mass (hc : S.card = n + 1) (hw : S ⊆ Ioc y (y + (n + 1) + d))
    (hs : ∏ z ∈ S, z ≤ n.factorial * lcmInterval x (n + 1)) :
    (y + 1) ^ (n + 1) ≤ n.factorial * lcmInterval x (n + 1) := by
  apply le_trans _ hs
  calc
    _ = ∏ _ ∈ S, (y + 1) := by rw [prod_const, hc]
    _ ≤ _ := prod_le_prod fun z hz => (mem_Ioc.mp (hw hz)).1

lemma recover (hn : 0 < n) (hxy : x < y) (hp : Nat.lcmUpto (n + 1) ∣ d)
    (hc : S.card = n + 1) (hw : S ⊆ Ioc y (y + (n + 1) + d))
    (hb : (y + 1) ^ (n + 1) ≤ n.factorial * lcmInterval x (n + 1))
    (hs : (x + 1) * (y + (n + 1) + d) < (x + (n + 1)) * (y + 1)) :
    d = 0 ∧ S = Ioc y (y + (n + 1)) := by
  have hd := (sign hn hxy hp (StepScale.fromMass hn hb)).mp hs
  subst d
  refine ⟨rfl, eq_of_subset_of_card_le hw ?_⟩
  rw [Nat.card_Ioc, hc]
  omega

/-- 量词保留任意长度和任意合法的早段。 -/
theorem collision_iff (hn : 0 < n) (x : ℕ) :
    (∃ y, x + (n + 1) ≤ y ∧ lcmInterval y (n + 1) = lcmInterval x (n + 1)) ↔
    ∃ (y d : ℕ) (S : Finset ℕ), x + (n + 1) ≤ y ∧ Nat.lcmUpto (n + 1) ∣ d ∧
      S.card = n + 1 ∧ S ⊆ Ioc y (y + (n + 1) + d) ∧
      S.lcm id = lcmInterval x (n + 1) ∧
      (y + 1) ^ (n + 1) ≤ n.factorial * lcmInterval x (n + 1) ∧
      (x + 1) * (y + (n + 1) + d) < (x + (n + 1)) * (y + 1) := by
  constructor
  · rintro ⟨y,hxy,he⟩
    have hc : (Ioc y (y + (n + 1))).card = n + 1 := by rw [Nat.card_Ioc]; omega
    have hb := mass (d := 0) hc (Subset.refl _) (prod_le_of_lcmInterval_eq (by omega) he)
    exact ⟨y, 0, Ioc y (y + (n + 1)), hxy, dvd_zero _, hc, Subset.refl _, he, hb,
      (sign hn (by omega) (dvd_zero _) (StepScale.fromMass hn hb)).mpr rfl⟩
  · rintro ⟨y,d,S,hxy,hp,hc,hw,he,hb,hs⟩
    obtain ⟨_,hS⟩ := recover hn (by omega) hp hc hw hb hs
    rw [hS] at he
    exact ⟨y,hxy,he⟩

end Erdos677.StepSpan
