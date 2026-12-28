module

public import LeanSmallProblems.Erdos677.SpectrumGrowth

/-!
# 从中间区间恢复唯一上层整数

两端之间的距离是内部最小公倍数的最小正非因数。
因此去掉两个端点后可以只从剩下的总整数恢复原总整数。
-/

@[expose] public section
namespace Erdos677.SpectrumParent

open SpectrumBlock SpectrumAtom SpectrumCorner SpectrumGrowth

variable {g h a b c d k m r q : ℕ}

def FirstGap (h q : ℕ) := 0 < q ∧ ¬q ∣ h ∧ ∀ t, 0 < t → t < q → t ∣ h

theorem unique (hs : FirstGap h q) (ht : FirstGap h r) : q = r := by
  rcases lt_trichotomy q r with he|he|he
  · exact (hs.2.1 (ht.2.2 q hs.1 he)).elim
  · exact he
  · exact (ht.2.1 (hs.2.2 r ht.1 he)).elim

theorem limit (hs : FirstGap h q) (hd : lcmInterval m k ∣ h) : k < q := by
  by_contra! he
  exact hs.2.1 ((Cross.upto hs.1 he).trans ((Signal.base_dvd m k).trans hd))

theorem interior (h : Corner g a b) :
    middle a b = lcmInterval a (b - a - 1) := by
  have := (label h).1.one_lt
  unfold middle
  rw [← convert,show a + (b - a - 1) = b - 1 by omega]

theorem first_gap (h : Corner g a b) : FirstGap (middle a b) (b - a) := by
  obtain ⟨hq,hd⟩ := label h
  refine ⟨hq.pos,((adjacent h.pos h.lt hq).mpr ⟨rfl,hd⟩).2,?_⟩
  intro t ht hl
  rw [interior h]
  exact (Cross.upto ht (by omega : t ≤ b - a - 1)).trans (Signal.base_dvd _ _)

theorem recover (h : Corner g a b) :
    Nat.lcm (middle a b) (b - a) = g := by
  have hq := (label h).1
  have hb := ((missing h hq).mpr rfl).1
  refine Nat.lcm_eq_iff.mpr
    ⟨(divides _ _).trans (joint h).dvd,hb,?_⟩
  intro z hm hd
  by_contra hn
  obtain ⟨q,hq',hg,hz⟩ := witness hn
  have he := (missing h hq').mp ⟨hg,fun hh => hz (hh.trans hm)⟩
  exact hz (he.symm ▸ hd)

theorem one_parent {g' : ℕ} (hs : Corner g a b) (ht : Corner g' c d)
    (he : middle a b = middle c d) : b - a = d - c ∧ g = g' := by
  have hl := unique (first_gap hs) (he.symm ▸ first_gap ht : FirstGap (middle a b) (d - c))
  exact ⟨hl,by rw [← recover hs,← recover ht,he,hl]⟩

theorem inverse (ha : 0 < a) (hab : a < b) (hs : FirstGap (middle a b) (b - a))
    (hl : a ∣ Nat.lcmUpto (b - a)) (hr : b ∣ Nat.lcmUpto (b - a))
    (h₁ : 1 < b - a) :
    Corner (Nat.lcm (middle a b) (b - a)) a b := by
  have he : Corner (mass a b) a b := by
    apply (classify ha hab ((peel_right ha hab).mpr hr) ((peel_left ha hab).mpr hl)).mpr
    by_contra hn
    have h₂ := factor a b
    rw [(unit_iff ha hab).mpr hn,mul_one,both,(peel_left ha hab).mpr hl,
      (peel_right ha hab).mpr hr,Nat.gcd_self] at h₂
    have hl' : b - a ∣ mass a b :=
      (Cross.upto (by omega : 0 < b - a) (by omega : b - a ≤ b + 1 - a)).trans (base ha hab.le)
    exact hs.2.1 (h₂.symm ▸ hl')
  rw [recover he]
  exact he

end Erdos677.SpectrumParent
