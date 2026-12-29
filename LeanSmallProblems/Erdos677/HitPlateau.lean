module

public import LeanSmallProblems.Erdos677.HitMinimum

/-!
# 长度为一的实区间中，晚段除一次倍数以外的覆盖

两段起点分别为 s,t。检查步长 w>1 的整数倍。若有一段步长在晚段命中
且在早段完全错开，只取二倍或三倍就能找到见证。这里只论实区间，
由素数定理把开区间转为素数权重的步骤另见笔记。
-/

@[expose] public section
namespace Erdos677.HitPlateau

variable {s t w : ℝ}

def wedge (s t : ℝ) := s ≤ 1 ∧ t ≤ 2 * s + 1

def extra (s t : ℝ) := ∃ w : ℝ, 1 < w ∧ (∃ d : ℕ, 2 ≤ d ∧
    t < (d : ℝ) * w ∧ (d : ℝ) * w < t + 1) ∧ ∀ e : ℕ, 1 ≤ e →
      (e : ℝ) * w < s ∨ s + 1 < (e : ℝ) * w

theorem cover (h : wedge s t) (hw : 1 < w) {d : ℕ}
    (hd : 2 ≤ d) (ht : (d : ℝ) * w ≤ t + 1) : s < w ∧ w ≤ s + 1 := by
  have hu : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨h.1.trans_lt hw,by nlinarith [h.2]⟩

lemma between (hw : 1 < w) (hs : w < s) (hh : s + 1 < 2 * w) :
    ∀ e : ℕ, 1 ≤ e → (e : ℝ) * w < s ∨ s + 1 < (e : ℝ) * w := by
  intro e he
  by_cases h : e = 1
  · left
    simpa [h] using hs
  right
  have h₂ : (2:ℝ) ≤ e := by exact_mod_cast (by omega : 2 ≤ e)
  nlinarith

/-- 失败时存在严格余量。对所有大倍数同时错开的依据是 w>1。 -/
theorem witness (hs : 0 ≤ s) (ht : s + 1 ≤ t) (h : ¬wedge s t) :
    ∃ w : ℝ, 1 < w ∧ ((t < 2 * w ∧ 2 * w < t + 1) ∨ (t < 3 * w ∧ 3 * w < t + 1)) ∧
      (s + 1 < w ∨ (w < s ∧ s + 1 < 2 * w)) := by
  by_cases ha : 2 * s + 1 < t
  · obtain ⟨w,hl,hr⟩ := exists_between (show max (s + 1) (t / 2) < (t + 1) / 2 from
      max_lt (by linarith) (by linarith))
    rw [max_lt_iff] at hl
    exact ⟨w,by linarith [hl.1],Or.inl ⟨by linarith [hl.2],by linarith⟩,Or.inl hl.1⟩
  have hb : 1 < s := lt_of_not_ge fun h' => h ⟨h',le_of_not_gt ha⟩
  by_cases hc : t < 2 * s
  · obtain ⟨w,hl,hr⟩ := exists_between (show t / 2 < min s ((t + 1) / 2) from
      lt_min (by linarith) (by linarith))
    rw [lt_min_iff] at hr
    exact ⟨w,by linarith,Or.inl ⟨by linarith,by linarith [hr.2]⟩,Or.inr ⟨hr.1,by linarith⟩⟩
  obtain ⟨w,hl,hr⟩ := exists_between (show max (t / 3) ((s + 1) / 2) <
      min s ((t + 1) / 3) from
    max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
  rw [max_lt_iff] at hl
  rw [lt_min_iff] at hr
  exact ⟨w,by linarith [hl.2],Or.inr ⟨by linarith [hl.1],by linarith [hr.2]⟩,
    Or.inr ⟨hr.1,by linarith [hl.2]⟩⟩

theorem iff_extra (hs : 0 ≤ s) (ht : s + 1 ≤ t) : extra s t ↔ ¬wedge s t := by
  constructor
  · rintro ⟨w,hw,⟨d,hd,_,hd'⟩,he⟩ h
    obtain ⟨hl,hr⟩ := cover h hw hd hd'.le
    simpa only [Nat.cast_one,one_mul,hl.not_gt,hr.not_gt,or_self] using he 1 le_rfl
  intro h
  obtain ⟨w,hw,hh,hm⟩ := witness hs ht h
  refine ⟨w,hw,?_,?_⟩
  · rcases hh with h₂ | h₃
    · exact ⟨2,le_rfl,by norm_num; exact h₂⟩
    · exact ⟨3,by decide,by norm_num; exact h₃⟩
  rcases hm with h₁ | h₂
  · intro e he
    have hu : (1:ℝ) ≤ e := by exact_mod_cast he
    right
    nlinarith
  · exact between hw h₂.1 h₂.2

end Erdos677.HitPlateau
