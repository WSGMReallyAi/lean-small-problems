module

public import LeanSmallProblems.Erdos677.ExactRay

/-!
# 大素数共同命中的有理方向数

按 v/u 从小到大排列。把它乘以分母上界的平方再取整不会混淆不同方向。
同时落在同一小区间的方向中，至多有一个分母特别小。
-/

@[expose] public section
namespace Erdos677.HitDirections
open Finset

variable {x y k T Q v u w l A B p : ℕ}

/-- 点 (A,B) 的方向记作 (v,u)，即 A/B = v/u。 -/
def band (x y k T : ℕ) (a : ℕ × ℕ) : Prop :=
  0 < a.2 ∧ a.2 ≤ T ∧ a.1.Coprime a.2 ∧
    (x - k) * a.2 ≤ y * a.1 ∧ y * a.1 ≤ (x + k) * a.2

theorem locate (hy : x + k ≤ y) (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc y (y + k))
    (hp : Q ≤ p) (h₁ : p ∣ A) (h₂ : p ∣ B) (hQ : 0 < Q) :
    ∃ v u, 0 < v ∧ v < u ∧ u * A = v * B ∧ band x y k ((y + k) / Q) (v,u) := by
  rw [mem_Ioc] at ha hb
  let g := A.gcd B
  let v := A / g
  let u := B / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B (by omega)
  have ha' : g * v = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb' : g * u = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hv : 0 < v := Nat.pos_of_mul_pos_left (by rw [ha']; omega : 0 < g * v)
  have hlu : v < u := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le g)
    omega
  have he : u * A = v * B := by rw [←ha', ←hb']; ring
  have hq : Q ≤ g := hp.trans (Nat.le_of_dvd hg (Nat.dvd_gcd h₁ h₂))
  refine ⟨v,u,hv,hlu,he,hv.trans hlu,(Nat.le_div_iff_mul_le hQ).mpr ?_,
    Nat.coprime_div_gcd_div_gcd hg,?_,?_⟩
  · change u * Q ≤ _
    exact (Nat.mul_le_mul_left u hq).trans (by rw [mul_comm,hb']; exact hb.2)
  · change (x - k) * u ≤ y * v
    by_cases hx : x < k
    · rw [Nat.sub_eq_zero_of_le hx.le,zero_mul]
      omega
    nlinarith only [he, Nat.mul_le_mul_right u (show x - k + k ≤ A from by omega),
      Nat.mul_le_mul_left v hb.2, Nat.mul_le_mul_right k hlu.le]
  · change y * v ≤ (x + k) * u
    nlinarith only [he,Nat.mul_le_mul_left v hb.1.le,Nat.mul_le_mul_left u ha.2]

def index (T : ℕ) (a : ℕ × ℕ) := T ^ 2 * a.1 / a.2

lemma separate (hu : 0 < u) (hl : 0 < l) (hs : u ≤ T) (ht : l ≤ T)
    (hh : v * l < w * u) : index T (v,u) < index T (w,l) := by
  let j := T ^ 2 * v / u
  have hj : j * u ≤ T ^ 2 * v := Nat.div_mul_le_self _ _
  have hm : (j + 1) * l ≤ T ^ 2 * w := by
    apply le_of_mul_le_mul_right _ hu
    nlinarith only [Nat.mul_le_mul_right l hj,
      Nat.mul_le_mul_left (T ^ 2) (show v * l + 1 ≤ w * u from hh),Nat.mul_le_mul hs ht]
  exact (Nat.le_div_iff_mul_le hl).mpr hm

lemma reduced (_hu : 0 < u) (hl : 0 < l) (hc : v.Coprime u) (hd : w.Coprime l)
    (he : v * l = w * u) : (v,u) = (w,l) := by
  have h₁ := hc.symm.dvd_of_dvd_mul_left (show u ∣ v * l by rw [he]; exact dvd_mul_left _ _)
  have h₂ := hd.symm.dvd_of_dvd_mul_left (show l ∣ w * u by rw [←he]; exact dvd_mul_left _ _)
  obtain rfl := Nat.dvd_antisymm h₁ h₂
  rw [Nat.eq_of_mul_eq_mul_right hl he]

lemma inject {a b : ℕ × ℕ} (ha : band x y k T a) (hb : band x y k T b)
    (he : index T a = index T b) : a = b := by
  rcases lt_trichotomy (a.1 * b.2) (b.1 * a.2) with h | h | h
  · exact False.elim ((separate ha.1 hb.1 ha.2.1 hb.2.1 h).ne he)
  · exact reduced ha.1 hb.1 ha.2.2.1 hb.2.2.1 h
  · exact False.elim ((separate hb.1 ha.1 hb.2.1 ha.2.1 h).ne he.symm)

lemma range_index {a : ℕ × ℕ} (hy : 0 < y) (ha : band x y k T a) :
    index T a ∈ Icc (T ^ 2 * (x - k) / y) (T ^ 2 * (x + k) / y) := by
  unfold index
  rw [mem_Icc, Nat.le_div_iff_mul_le ha.1, Nat.le_div_iff_mul_le hy]
  constructor
  · apply le_of_mul_le_mul_right _ hy
    nlinarith only [Nat.mul_le_mul_left (T ^ 2) ha.2.2.2.1,
      Nat.mul_le_mul_right a.2 (Nat.div_mul_le_self (T ^ 2 * (x - k)) y)]
  · apply le_of_mul_le_mul_right _ ha.1
    nlinarith only [Nat.mul_le_mul_left (T ^ 2) ha.2.2.2.2,
      Nat.mul_le_mul_right y (Nat.div_mul_le_self (T ^ 2 * a.1) a.2)]

theorem count (S : Finset (ℕ × ℕ)) (hy : 0 < y) (h : ∀ a ∈ S, band x y k T a) :
    S.card ≤ 2 * k * T ^ 2/y + 2 := by
  have hc : S.card ≤ (Icc (T ^ 2 * (x - k) / y) (T ^ 2 * (x + k) / y)).card :=
    card_le_card_of_injOn (index T) (fun _ ha => range_index hy (h _ ha))
      (fun _ ha _ hb he => inject (h _ ha) (h _ hb) he)
  rw [Nat.card_Icc] at hc
  have hu : T ^ 2 * (x + k)/y < (T ^ 2 * (x - k)/y + 1) + (2 * k * T ^ 2/y + 1) := by
    rw [Nat.div_lt_iff_lt_mul hy]
    have hj (b : ℕ) : b < (b/y + 1) * y := (Nat.div_lt_iff_lt_mul hy).mp (Nat.lt_succ_self _)
    nlinarith only [hj (T ^ 2 * (x - k)),hj (2 * k * T ^ 2),
      Nat.mul_le_mul_left (T ^ 2) (show x + k ≤ x - k + 2 * k from by omega)]
  have := Nat.zero_le (2 * k * T ^ 2/y)
  omega

lemma order {a b : ℕ × ℕ} (ha : band x y k T a) (hb : band x y k T b)
    (ht : 2 * k * T ^ 2 < y) : a.1 * b.2 ≤ b.1 * a.2 := by
  by_contra! hn
  nlinarith only [Nat.mul_le_mul_right b.2 ha.2.2.2.2,
    Nat.mul_le_mul_right a.2 hb.2.2.2.1,
    Nat.mul_le_mul_left y (show b.1 * a.2 + 1 ≤ a.1 * b.2 from hn),
    Nat.mul_le_mul_left (2 * k) (Nat.mul_le_mul ha.2.1 hb.2.1),
    Nat.mul_le_mul_right (a.2 * b.2) (show x + k ≤ x - k + 2 * k from by omega),ht]

theorem small {a b : ℕ × ℕ} (ha : band x y k T a) (hb : band x y k T b)
    (ht : 2 * k * T ^ 2 < y) : a = b :=
  reduced ha.1 hb.1 ha.2.2.1 hb.2.2.1 (le_antisymm (order ha hb ht) (order hb ha ht))

end Erdos677.HitDirections
