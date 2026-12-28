module

public import LeanSmallProblems.Erdos677.ShiftAnchor
public import LeanSmallProblems.Erdos677.ShiftSquares

/-!
# 反射起点与实际起点共用一个损耗比时的递降

要求每个模数的见证都使用所研究的损耗比。不同精度的见证不必相同。
-/

@[expose] public section
namespace Erdos677.ShiftDescent
open Period ShiftAnchor ShiftShadow

variable {a b k n d : ℕ}

def linked (a k d n : ℕ) :=
  ∀ q : ℕ, 0 < q → ∀ H : ℕ, ∃ j, H ≤ j ∧ q ∣ j + a + k + 1 ∧
    lcmInterval j k ≡ lcmInterval (j + d) k [MOD q] ∧
    loss (j + d) k * loss n k = loss j k * loss (n + d) k

theorem link_iff (hk : 0 < k) (hd : d = a + b + k + 1) :
    linked a k d n ↔ Even k ∧ lcmInterval a k = lcmInterval b k ∧
      loss b k * loss n k = loss a k * loss (n + d) k := by
  constructor
  · intro h
    have hf : follows a k d := by
      intro q hq H
      obtain ⟨j,hj,ht,he,_⟩ := h q hq H
      exact ⟨j,hj,ht,he⟩
    obtain ⟨hev,he⟩ := (criterion hk hd).mp hf
    obtain ⟨j,hj,ht,_,hr⟩ := h (precision a b k 1) (pos a b k one_pos) (a + 1)
    obtain ⟨hl,hu,_,_⟩ := reads hk hd hj ht
    rw [hl,hu] at hr
    exact ⟨hev,he,hr⟩
  · rintro ⟨hev,he,hr⟩ q hq H
    obtain ⟨j,hj,ht,hl,hu,h₁,h₂,_⟩ := ShiftAnchor.all hk hev hd he hq H
    exact ⟨j,hj,ht,(h₁.trans h₂.symm).of_dvd (dvd_mul_left q _),by rwa [hl,hu]⟩

theorem small (hk : 3 ≤ k) (hd : d = a + b + k + 1)
    (hc : lcmInterval (n + d) k = lcmInterval n k) (h : linked a k d n) :
    2 * a + k + 1 < 2 * k ^ 2 := by
  obtain ⟨_,he,hr⟩ := (link_iff (by omega) hd).mp h
  by_contra! ha
  apply ShiftSquares.forbid hk hd ha n
  simp only [← recover,hc,he]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (loss n k) (lcmInterval n k),
    mul_comm (loss (n + d) k),← hr,mul_comm (loss b k)]

theorem descend (hk : 3 ≤ k) (hd : d = a + b + k + 1) (hg : 2 * k ^ 2 + k ≤ d)
    (hc : lcmInterval (n + d) k = lcmInterval n k) (h : linked a k d n) :
    ∃ e, k ≤ e ∧ e < d ∧ 2 * a + k + 1 < 2 * k ^ 2 ∧
      lcmInterval (a + e) k = lcmInterval a k := by
  have ha := small hk hd hc h
  obtain ⟨_,he,_⟩ := (link_iff (by omega) hd).mp h
  exact ⟨b - a,by omega,by omega,ha,by rw [show a + (b - a) = b by omega,he]⟩

/-- 最小间距反例若够远，就不能与任何此类反射位置共用损耗比。 -/
theorem minimal (hk : 3 ≤ k) (hg : 2 * k ^ 2 + k ≤ d)
    (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hm : ∀ e, k ≤ e → e < d → ∀ j, lcmInterval (j + e) k ≠ lcmInterval j k)
    (hd : d = a + b + k + 1) : ¬linked a k d n := by
  intro h
  obtain ⟨e,hk',he,_,ht⟩ := descend hk hd hg hc h
  exact hm e hk' he a ht

end Erdos677.ShiftDescent
