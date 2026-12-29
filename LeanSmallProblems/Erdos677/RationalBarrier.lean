module

public import LeanSmallProblems.Erdos677.RationalScale
public import LeanSmallProblems.Erdos677.RationalRead

/-!
# 最小分母可以很大，即使同时保留一个大公因数格和所有方向的跨度

本文件分开检查几何约束和真实共同整数。后者在例族上不够大。
-/

@[expose] public section
namespace Erdos677.RationalBarrier
open Finset RationalHeight OrderLoss Erdos677.Alignment Alignment.Sieve

variable {k t Z x y u v H m : ℕ}

structure Shape (k t Z x y : ℕ) : Prop where
  ht : 4 ≤ t
  hz : 4 * t ≤ Z
  left : x + 3 * k = t * Z * k
  right : y + k = (t + 1) * Z * k

lemma Shape.gap (s : Shape k t Z x y) : y = x + (Z + 2) * k := by
  nlinarith [s.left,s.right]

lemma Shape.separated (s : Shape k t Z x y) (hk : 0 < k) : x + k < y := by
  nlinarith [s.gap]

theorem spread (s : Shape k t Z x y) (hk : 2 ≤ k) (hv : 0 < v)
    (hh : spans y x k u v H) : t * k ≤ 4 * H := by
  obtain ⟨h₁,h₂⟩ := hh
  by_cases h : t ≤ u + v
  · nlinarith [Nat.mul_le_mul_right k h,Nat.mul_le_mul_right (u + v) hk]
  have hZ := Nat.mul_le_mul_right k s.hz
  have hu : u < t := by omega
  have he := congrArg (u * ·) s.left
  have he' := congrArg (v * ·) s.right
  by_cases heq : u ≤ v
  · have ht := Nat.mul_le_mul_right (Z * k) (show t * u + 1 ≤ (t + 1) * v by
      nlinarith [Nat.mul_le_mul_left t heq])
    nlinarith [Nat.mul_le_mul_left u hk]
  have ht := Nat.mul_le_mul_right (Z * k) (show (t + 1) * v + 1 ≤ t * u by
    nlinarith [Nat.mul_le_mul_left t (show v + 1 ≤ u by omega)])
  nlinarith [Nat.mul_le_mul_left v hk,Nat.mul_le_mul_right k hu.le]

theorem denominator (s : Shape k t Z x y) (hk : 0 < k) (hv : 0 < v)
    (h : band x y k u v) : Z ≤ 6 * v := by
  obtain ⟨h₁,h₂⟩ := h
  have he := congrArg (u * ·) s.left
  have he' := congrArg (v * ·) s.right
  have hxy := s.separated hk
  have hvu : v < u := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right (x+k) h,Nat.mul_lt_mul_of_pos_left hxy hv]
  have h₃ : (t + 1) * v < t * u := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_right (Z * k) hn,Nat.mul_lt_mul_of_pos_right hvu hk]
  have h₄ : Z ≤ 3 * u := by
    apply Nat.le_of_mul_le_mul_right _ hk
    nlinarith [Nat.mul_le_mul_right (Z * k) (show (t + 1) * v + 1 ≤ t * u from h₃)]
  have hx : y + k ≤ 2 * x := by
    have ht : Z + 6 ≤ t * Z := by nlinarith [s.ht,s.hz]
    nlinarith [Nat.mul_le_mul_right k ht,s.left,s.right]
  have hx' : 0 < x := by omega
  nlinarith [Nat.mul_le_mul_left v hx,
    Nat.le_of_mul_le_mul_right (show u * x ≤ 2 * v * x by
      nlinarith [Nat.mul_le_mul_left v hx]) hx']

theorem corner (s : Shape k t Z x y) (hk : 0 < k) (hv : t + 1 ∣ Z + 2) :
    ∃ a : ℕ, 0 < a ∧ (t + 1) * k * a = y + k ∧
      ∃ b : ℕ, 0 < b ∧ b ≤ Z ∧ (t + 1) * k * b = x + k ∧ band x y k a b := by
  have hx : (t + 1) * k ∣ x + k := by
    apply (Nat.dvd_add_left (Nat.mul_dvd_mul hv (dvd_refl k))).mp
    rw [show x + k + (Z + 2) * k = (t + 1) * k * Z by nlinarith [s.left]]
    exact dvd_mul_right _ _
  obtain ⟨b,hb⟩ := hx
  have hp : 0 < (t + 1) * k := by positivity
  have hy : (t + 1) * k * Z = y + k := by nlinarith [s.right]
  have hb' : 0 < b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hb; omega
  have hu : b ≤ Z := Nat.le_of_mul_le_mul_left (by rw [← hb,hy]; have := s.separated hk; omega) hp
  refine ⟨Z,by omega,hy,b,hb',hu,hb.symm,?_⟩
  have h : Z * (x + k) = b * (y + k) := by rw [hb,← hy]; ring
  constructor <;> nlinarith

theorem missing (s : Shape k t Z x y) (hk : 0 < k) (hz : 2 ^ m ∣ Z)
    (hm : 3 * k * 4 ^ k < 2 ^ m) : ¬ budget x y k := by
  intro hs
  have hy : 2 ^ m ∣ lcmInterval y k := by
    apply dvd_trans _ (dvd_lcmInterval (by omega : y < y + k) (le_refl _))
    rw [s.right]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz _) _
  have hx : 2 ^ m ∣ x + 3 * k := by
    rw [s.left]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hz _) _
  let G := common x y k
  have hh : prodI y k ≤ (k - 1).factorial * G := by
    rwa [show G = common y x k by unfold G common; rw [Nat.gcd_comm]]
  have hp : 0 < G := Nat.gcd_pos_of_pos_left _ (lcmInterval_pos _ _)
  obtain ⟨U,hU⟩ := (show G ∣ lcmInterval y k from Nat.gcd_dvd_right _ _)
  have hu : 0 < U := Nat.pos_of_ne_zero fun he =>
    (lcmInterval_pos y k).ne' (by rw [hU,he,mul_zero])
  have hu' := SlopePair.price hk hh
  rw [hU,mul_comm (4 ^ k)] at hu'
  have hU' : U ≤ 4 ^ k := Nat.le_of_mul_le_mul_left hu' hp
  let g := (2 ^ m).gcd G
  have hg : g ≤ 3 * k := by
    obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow (m := m) Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ m) G)
    change (2 ^ m).gcd G ≤ _
    rw [he]
    by_cases h : e = 0
    · rw [h,pow_zero]; omega
    have hd : 2 ^ e ∣ lcmInterval x k := he ▸
      (Nat.gcd_dvd_right (2 ^ m) G).trans (show G ∣ lcmInterval x k from Nat.gcd_dvd_left _ _)
    obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval Nat.prime_two
      (Nat.pos_of_ne_zero h) hd
    have hi₀ := mem_Ioc.mp hi
    have h₁ : 2 ^ e ∣ x + 3 * k := by rw [← he]; exact (Nat.gcd_dvd_left _ _).trans hx
    exact (Nat.le_of_dvd (by omega : 0 < x + 3 * k - i) (Nat.dvd_sub h₁ hi')).trans (by omega)
  rw [hU] at hy
  have hl := Nat.lcm_dvd hy (dvd_mul_right G U)
  have he := Nat.mul_le_mul_left g (Nat.le_of_dvd (mul_pos hp hu) hl)
  rw [show g = (2 ^ m).gcd G from rfl,Nat.gcd_mul_lcm] at he
  have he' : 2 ^ m ≤ g * U := Nat.le_of_mul_le_mul_right (by
    change 2 ^ m * G ≤ (2 ^ m).gcd G * U * G
    simpa only [mul_assoc,mul_comm,mul_left_comm] using he) hp
  exact hm.not_ge (he'.trans (Nat.mul_le_mul hg hU'))

end Erdos677.RationalBarrier
