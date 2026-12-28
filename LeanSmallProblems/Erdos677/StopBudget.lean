module

public import LeanSmallProblems.Erdos677

/-!
# 区间上的总质量与统一间隔

把一个区间需要的质量定为余因子平方的倒数。若总质量严格小于二且能满足
每个整除窗口的需求，就不可能有两个不交的满额窗口。反向构造用到全称唯一性。
-/

@[expose] public section
namespace Erdos677.StopBudget
open Finset

variable {k g a b r : ℕ}

def weight (r : ℕ) : ℚ := 1 / (r : ℚ)^2

theorem tail (hr : 2 ≤ r) :
    ∑ i ∈ Ioc 0 r, weight i ≤ 7/4 - 1/(r : ℚ) := by
  induction r, hr using Nat.le_induction with
  | base =>
    rw [show Ioc 0 2 = ({1,2} : Finset ℕ) by ext; simp; omega]
    norm_num [weight]
  | succ r hr ih =>
    have hc : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
    have hd : weight (r+1) ≤ 1/(r : ℚ) - 1/((r : ℚ)+1) := by
      unfold weight
      push_cast
      field_simp
      nlinarith
    have he := Ioc_add_succ 0 r
    simp only [zero_add] at he
    rw [he,sum_insert (by simp)]
    push_cast
    linarith

theorem sum_bound (g : ℕ) : ∑ i ∈ Ioc 0 g, weight i ≤ 7/4 := by
  by_cases h : 2 ≤ g
  · exact (tail h).trans (sub_le_self _ (by positivity))
  rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl
  · norm_num
  rw [show Ioc 0 1 = ({1} : Finset ℕ) by ext; simp]
  norm_num [weight]

def admits (k g : ℕ) (F : ℕ → ℚ) (B : ℚ) :=
  Monotone F ∧ 0 ≤ F 0 ∧ (∀ t, F t ≤ B) ∧
  ∀ a, lcmInterval a k ∣ g → F a + weight (g / lcmInterval a k) ≤ F (a+k)

theorem exclude (hab : a + k ≤ b) (h : lcmInterval b k = lcmInterval a k)
    {F : ℕ → ℚ} {B : ℚ} (hf : admits k (lcmInterval a k) F B) : 2 ≤ B := by
  obtain ⟨hm,hz,hb,hd⟩ := hf
  have ha := hd a dvd_rfl
  have hh := hd b h.dvd
  rw [h] at hh
  simp only [Nat.div_self (lcmInterval_pos a k),weight,Nat.cast_one,one_pow,div_one] at ha hh
  linarith [hm (show 0 ≤ a by omega),hm hab,hb (b+k)]

/-- 由质量分布直接读出一个公共位置。无需预先假定存在满额窗口。 -/
theorem crossing {F : ℕ → ℚ} {B : ℚ} (hb : B < 2) (h : admits k g F B)
    (ha : lcmInterval a k = g) : F a < 1 ∧ 1 ≤ F (a+k) := by
  obtain ⟨hm,hz,hf,hd⟩ := h
  have ht := hd a ha.dvd
  rw [← ha,Nat.div_self (lcmInterval_pos a k)] at ht
  norm_num [weight] at ht
  constructor <;> linarith [hf (a+k),hm (Nat.zero_le a)]

theorem pivot {F : ℕ → ℚ} {B : ℚ} (hb : B < 2) (h : admits k g F B) :
    ∃ z : ℕ, ∀ a, lcmInterval a k = g → a < z ∧ z ≤ a+k := by
  classical
  by_cases hu : ∃ b, 1 ≤ F b
  · refine ⟨Nat.find hu,?_⟩
    intro a ha
    obtain ⟨h₁,h₂⟩ := crossing hb h ha
    exact ⟨lt_of_not_ge (fun he => h₁.not_ge ((Nat.find_spec hu).trans (h.1 he))),
      Nat.find_min' hu h₂⟩
  exact ⟨0,fun a ha => (hu ⟨_,(crossing hb h ha).2⟩).elim⟩

def seen (k g t r : ℕ) := ∃ a, a+k ≤ t ∧ lcmInterval a k * r = g

open Classical in
noncomputable def fund (k g t : ℕ) :=
  ∑ r ∈ Ioc 0 g, if seen k g t r then weight r else 0

lemma grow (hg : 0 < g) (hk : 0 < k) (h : StatementFC) (hd : lcmInterval a k ∣ g) :
    fund k g a + weight (g / lcmInterval a k) ≤ fund k g (a+k) := by
  classical
  let r := g / lcmInterval a k
  have he : lcmInterval a k * r = g := Nat.mul_div_cancel' hd
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hg hd) (lcmInterval_pos _ _)
  have hs : seen k g (a+k) r := ⟨a,le_rfl,he⟩
  have hn : ¬seen k g a r := by
    rintro ⟨b,hb,hq⟩
    exact h a b k hk hb (Nat.eq_of_mul_eq_mul_right hr (he.trans hq.symm))
  have hm : r ∈ Ioc 0 g := mem_Ioc.mpr ⟨hr,Nat.div_le_self ..⟩
  unfold fund
  change _ + weight r ≤ _
  rw [← le_sub_iff_add_le', ← sum_sub_distrib]
  refine (le_of_eq ?_).trans (single_le_sum (f := fun i =>
      (if seen k g (a+k) i then weight i else 0) -
      (if seen k g a i then weight i else 0)) ?_ hm)
  · simp [hs,hn]
  intro i _
  by_cases hi : seen k g a i
  · obtain ⟨z,hz,he⟩ := hi
    simp [show seen k g a i from ⟨z,hz,he⟩,show seen k g (a+k) i from ⟨z,by omega,he⟩]
  simp only [hi,↓reduceIte,sub_zero]
  split <;> simp [weight]

theorem from_unique (h : StatementFC) (hk : 0 < k) (hg : 0 < g) :
    admits k g (fund k g) (7/4) := by
  classical
  refine ⟨?_,?_,?_,fun _ hd => grow hg hk h hd⟩
  · intro a b hab
    unfold fund
    apply sum_le_sum
    intro i _
    by_cases hi : seen k g a i
    · obtain ⟨z,hz,he⟩ := hi
      simp [show seen k g a i from ⟨z,hz,he⟩,show seen k g b i from ⟨z,hz.trans hab,he⟩]
    simp only [hi,↓reduceIte]
    split <;> simp [weight]
  · unfold fund
    apply sum_nonneg
    intro i _
    split <;> simp [weight]
  intro t
  apply le_trans _ (sum_bound g)
  apply sum_le_sum
  intro i _
  split <;> simp [weight]

/-- 给出任意严格小于二的可行总量就足够。反向还得到独立于长度的间隔。 -/
theorem criterion : StatementFC ↔ ∀ k g : ℕ, 0 < k → 0 < g →
    ∃ F B, B < 2 ∧ admits k g F B := by
  refine ⟨fun h _ _ hk hg => ⟨_,7/4,by norm_num,from_unique h hk hg⟩,?_⟩
  intro hall m n k hk hm he
  obtain ⟨F,B,hb,hf⟩ := hall k _ hk (lcmInterval_pos n k)
  exact hb.not_ge (exclude hm he hf)

end Erdos677.StopBudget
