module

public import LeanSmallProblems.Erdos677.SquareKernel

/-!
# 四连积落在 3 或 6 的平方类时，首项只能为一

两个奇数相差二。它们的平方自由部分只能为一或三，故模八决定次序。
-/

@[expose] public section
namespace Erdos677.SquareFour
open SquareKernel
variable {x y d w e : ℕ}

theorem odd_sq (h : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  let m := x / 2
  have hx : x = 2 * m + 1 := by unfold m; omega
  have ht : 2 ∣ m * (m + 1) := by
    rcases Nat.even_or_odd m with he|ho
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
    · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp ho.add_one) _
  obtain ⟨q,hq⟩ := ht
  rw [hx,show (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 by ring,hq]
  omega

theorem residues (hw : w % 2 = 1) (h : ∃ x, w = x ^ 2 ∨ w = 3 * x ^ 2) :
    (w % 8 = 1 ∧ IsSquare w) ∨ (w % 8 = 3 ∧ ∃ x, w = 3 * x ^ 2) := by
  obtain ⟨x,hx⟩ := h
  have hx' : x % 2 = 1 := by
    by_contra hn
    have hd := dvd_pow (show 2 ∣ x by omega) (by omega : 2 ≠ 0)
    omega
  have := odd_sq hx'
  rcases hx with h|h
  · exact Or.inl ⟨by omega,⟨x,by rw [h,sq]⟩⟩
  · exact Or.inr ⟨by omega,⟨x,h⟩⟩

theorem separated (hx : 0 < x) (hs : IsSquare x) (ht : IsSquare y) (hl : x < y) :
    x + 3 ≤ y ∧ (x + 3 = y → x = 1) := by
  obtain ⟨p,rfl⟩ := hs
  obtain ⟨q,rfl⟩ := ht
  have h := Nat.mul_self_lt_mul_self_iff.mp hl
  have h₁ := Nat.mul_self_le_mul_self_iff.mpr (show p + 1 ≤ q by omega)
  have hp : 0 < p := Nat.pos_of_mul_pos_left hx
  constructor
  · nlinarith
  · intro he
    have : p = 1 := by nlinarith
    simp [this]

/-- e 是最外侧的偶数。另一个偶数为 w+1。 -/
theorem outer (hw : w % 2 = 1) (he : 0 < e) (hne : e = w + 3 ∨ w = e + 1)
    (hd : d = 3 ∨ d = 6) (hs : IsSquare (d * (w * (w + 1) * (w + 2) * e))) :
    IsSquare w ∧ IsSquare e := by
  have h₁ := odd_four hw hd hs (by omega) (by omega) (by omega)
  have hs' : IsSquare (d * ((w + 2) * (w + 1) * w * e)) := by
    convert hs using 1
    ring
  have h₂ := odd_four (by omega : (w + 2) % 2 = 1) hd hs' (by omega) (by omega) (by omega)
  have h₃ := residues hw h₁
  have h₄ := residues (by omega) h₂
  have hw₁ : w % 8 = 1 := by rcases h₃ with h|h <;> rcases h₄ with h'|h' <;> omega
  have ⟨_,h₅⟩ := h₃.resolve_right (by rintro ⟨h,_⟩; omega)
  have ⟨_,v,hv⟩ := h₄.resolve_left (by rintro ⟨h,_⟩; omega)
  refine ⟨h₅,?_⟩
  obtain ⟨u,hu⟩ := h₅
  have hu' : 0 < u := by by_contra! h; rw [show u = 0 by omega] at hu; simp at hu; omega
  have hv' : 0 < v := by by_contra! h; rw [show v = 0 by omega] at hv; simp at hv
  let m := (w + 1) / 2
  let n := e / 2
  have hm : w + 1 = 2 * m := by unfold m; omega
  have hn : e = 2 * n := by unfold n; omega
  have hmn : m + 1 = n ∨ n + 1 = m := by
    rcases hne with h|h
    · left; lia
    · right; lia
  have hc : m.Coprime n := by
    rcases hmn with h|h
    · rw [← h]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    · rw [← h]; exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm
  have hmn' : 0 < m ∧ 0 < n := by omega
  have ha : d * (w * (w + 1) * (w + 2) * e) =
      (u * v * 6) ^ 2 * (m * (d / 3 * n)) := by
    rw [hv,hm,hu,hn]
    rcases hd with rfl|rfl <;> norm_num <;> ring
  rw [ha,cancel (by positivity)] at hs
  rcases hd with rfl|rfl
  · norm_num at hs
    have h₆ := coprime_left hmn'.1 hs hc
    rw [mul_comm] at hs
    have h₇ := coprime_left hmn'.2 hs hc.symm
    rcases hmn with h|h
    · have := (separated hmn'.1 h₆ h₇ (by omega)).1
      omega
    · have := (separated hmn'.2 h₇ h₆ (by omega)).1
      omega
  · have ho : Odd m := Nat.odd_iff.mpr (by omega)
    have hg := (Nat.coprime_two_left.mpr ho).symm.mul_right hc
    rw [hn]
    rw [mul_comm] at hs
    exact coprime_left (by omega) hs hg.symm

theorem only_one (hx : 0 < x) (hd : d = 3 ∨ d = 6)
    (hs : IsSquare (d * (x * (x + 1) * (x + 2) * (x + 3)))) : x = 1 := by
  by_cases ho : x % 2 = 1
  · have ⟨h₁,h₂⟩ := outer ho (by omega) (.inl rfl) hd hs
    exact (separated hx h₁ h₂ (by omega)).2 rfl
  · have ht : IsSquare (d * ((x + 1) * (x + 1 + 1) * (x + 1 + 2) * x)) := by
      convert hs using 1
      ring
    have ⟨h₁,h₂⟩ := outer (by omega) hx (.inr rfl) hd ht
    have := (separated hx h₂ h₁ (by omega)).1
    omega

end Erdos677.SquareFour
