module

public import LeanSmallProblems.Erdos677.AbcInput

/-!
# 两个未匹配的简单临界点如何给出有效高度界

只用整数证书。在 Belyi 多项式取值 u/w 处读 u 和 u-w 的素因子，
R 是清分母后的无重根部分，H 的平方由另一侧临界点给出。
多项式和临界点证书的构造见研究笔记。
-/

@[expose] public section
namespace Erdos677.AbcBranch
open AbcInput UniqueFactorizationMonoid
variable {u v w R H E N m C K a b c d : ℕ}

lemma saved (hr : 0 < R) (hs : H ^ 2 ∣ R) : radical R * H ≤ R := by
  obtain ⟨q,hq⟩ := hs
  have h : radical R ∣ H * q := by
    rw [hq]
    exact radical_mul_dvd.trans (mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self)
      radical_dvd_self)
  have ht : H * q * H = R := by rw [hq]; ring
  exact Nat.le_of_dvd hr (ht ▸ mul_dvd_mul_right h H : radical R * H ∣ R)

lemma support (hr : 0 < R) (hu : v * u ∣ R ^ E)
    (hv : v = a * d) (he : u = c * d) (hw : w = b * d) :
    radical (a * b * c) ∣ radical R * w := by
  have h : a * c ∣ R ^ E := by
    apply dvd_trans _ hu
    rw [hv,he]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  rw [mul_right_comm]
  exact radical_mul_dvd.trans (mul_dvd_mul
    ((radical_dvd_radical h (pow_pos hr _).ne').trans radical_pow_dvd)
    (radical_dvd_self.trans (hw ▸ dvd_mul_right b d : b ∣ w)))

lemma price (hn : 0 < N) (hm : 0 < m) (hr : 0 < R)
    (hh : m ^ 2 ≤ C * H) (hs : H ^ 2 ∣ R) (hc : R ≤ C * m ^ (N + 1))
    (h : radical (a * b * c) ∣ radical R * w) (hw : 0 < w) :
    radical (a * b * c) ≤ C ^ 2 * w * m ^ (N - 1) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hm (n := 2))
  calc
    _ ≤ radical R * w * (C * H) :=
      Nat.mul_le_mul (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) hw) h) hh
    _ = radical R * H * (C * w) := by ring
    _ ≤ C * m ^ (N + 1) * (C * w) := Nat.mul_le_mul_right _ ((saved hr hs).trans hc)
    _ = _ := by rw [show N + 1 = N - 1+2 by omega, pow_add]; ring

lemma cancel (hn : 0 < N) (hm : 0 < m) (hp : m ^ N ≤ C * w * c)
    (ha : c ^ N ≤ K ^ N * (C ^ 2 * w * m ^ (N - 1)) ^ (N + 1)) :
    m ≤ (C * w * K) ^ N * (C ^ 2 * w) ^ (N + 1) := by
  have h : N * N = 1 + (N - 1) * (N + 1) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hm (n := (N - 1)*(N + 1)))
  calc
    _ = (m ^ N) ^ N := by rw [← pow_mul,h,pow_add,pow_one]
    _ ≤ (C * w * c) ^ N := Nat.pow_le_pow_left hp _
    _ = (C * w) ^ N * c ^ N := mul_pow ..
    _ ≤ (C * w) ^ N * (K ^ N * (C ^ 2 * w * m ^ (N - 1)) ^ (N + 1)) :=
      Nat.mul_le_mul_left _ ha
    _ = _ := by rw [mul_pow (C^2*w), ← pow_mul, mul_pow (C*w) K]; ring

theorem bound (hn : 0 < N) (hi : At N K) (hm : 0 < m)
    (hv : 0 < v) (hw : 0 < w) (he : v + w = u)
    (hr : 0 < R) (hu : v * u ∣ R ^ E) (hs : H ^ 2 ∣ R)
    (hh : m ^ 2 ≤ C * H) (hc : R ≤ C * m ^ (N + 1)) (hl : m ^ N ≤ C * u) :
    m ≤ (C * w * K) ^ N * (C ^ 2 * w) ^ (N + 1) := by
  obtain ⟨a,b,c,d,ha,hb,hab,ho,hd,ev,eu⟩ := AbcCenter.primitive hv (show v < u by omega)
  have ew : w = b * d := by rw [ev, eu, ← hab, add_mul] at he; omega
  have ht := price hn hm hr hh hs hc (support hr hu ev eu ew) hw
  refine cancel hn hm (c := c) (hl.trans ?_) ((powered hn hi ha hb hab ho).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)))
  rw [eu, mul_assoc C w, mul_comm w]
  exact Nat.mul_le_mul_left C (Nat.mul_le_mul_left c
    (Nat.le_of_dvd hw (ew ▸ dvd_mul_left d b : d ∣ w)))

end Erdos677.AbcBranch
