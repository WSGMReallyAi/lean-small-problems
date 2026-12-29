module

public import LeanSmallProblems.Erdos677.RayScale

/-!
# 任意覆盖行列的真实比例

从每个入选格子取既约比例。缩放后的共同因数在这些比例上的最大公因数与
最小公倍数分别恢复两侧最小公倍数的交与并。无需所有格子，也不必按序配对。
-/

@[expose] public section
namespace Erdos677.RayPairing
open Finset RayScale

abbrev Cell := ℕ × ℕ

def g (z : Cell) := z.2.gcd z.1
def top (z : Cell) := z.2 / g z
def bot (z : Cell) := z.1 / g z
def read (A B : ℕ) (z : Cell) := weight A B (top z) (bot z)

variable {z : Cell} {A B x y k : ℕ} {E : Finset Cell}

lemma first (z : Cell) : bot z * g z = z.1 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

lemma second (z : Cell) : top z * g z = z.2 :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

lemma primitive (hz : 0 < z.1) : (top z).Coprime (bot z) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hz)

lemma equal (z : Cell) : top z * z.1 = bot z * z.2 := by
  calc
    _ = top z * (bot z * g z) := by rw [first]
    _ = bot z * z.2 := by rw [mul_left_comm,second]

lemma carries (hi : z.1 ∣ A) (hj : z.2 ∣ B) :
    z.1.lcm z.2 ∣ read A B z := by
  have he : top z * z.1 ∣ read A B z :=
    Nat.dvd_gcd (Nat.mul_dvd_mul_left _ hi)
      (by rw [equal]; exact Nat.mul_dvd_mul_left _ hj)
  exact (Nat.lcm_dvd (dvd_mul_left _ _) (by rw [equal]; exact dvd_mul_left _ _)).trans he

lemma left (A B : ℕ) (z : Cell) : read A B z ∣ z.2 * A :=
  (Nat.gcd_dvd_left _ _).trans
    (Nat.mul_dvd_mul (show top z ∣ z.2 from ⟨_,(second z).symm⟩) (dvd_refl _))

lemma right (A B : ℕ) (z : Cell) : read A B z ∣ z.1 * B :=
  (Nat.gcd_dvd_right _ _).trans
    (Nat.mul_dvd_mul (show bot z ∣ z.1 from ⟨_,(first z).symm⟩) (dvd_refl _))

/-- 下端点只需要两组坐标的公因数都为一。 -/
theorem meet (A B : ℕ) (hx : E.gcd Prod.fst = 1) (hy : E.gcd Prod.snd = 1) :
    E.gcd (read A B) = A.gcd B := by
  apply Nat.dvd_antisymm
  · have ha : E.gcd (read A B) ∣ E.gcd (fun z => z.2 * A) :=
      Finset.dvd_gcd fun z hz => (Finset.gcd_dvd hz).trans (left _ _ z)
    have hb : E.gcd (read A B) ∣ E.gcd (fun z => z.1 * B) :=
      Finset.dvd_gcd fun z hz => (Finset.gcd_dvd hz).trans (right _ _ z)
    rw [Finset.gcd_mul_right,hy,one_mul,normalize_eq] at ha
    rw [Finset.gcd_mul_right,hx,one_mul,normalize_eq] at hb
    exact Nat.dvd_gcd ha hb
  exact Finset.dvd_gcd fun z _ => Nat.dvd_gcd
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left A B) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right A B) _)

/-- 上端点只需要两组坐标分别给出 A 和 B。 -/
theorem join (ha : 0 < A) (hp : ∀ z ∈ E, 0 < z.1)
    (hx : E.lcm Prod.fst = A) (hy : E.lcm Prod.snd = B) :
    E.lcm (read A B) = A.lcm B := by
  have he (z : Cell) (hz : z ∈ E) : z.1.lcm z.2 ∣ E.lcm (read A B) :=
    (carries ((Finset.dvd_lcm hz).trans hx.dvd) ((Finset.dvd_lcm hz).trans hy.dvd)).trans
      (Finset.dvd_lcm hz)
  refine Nat.dvd_antisymm (Finset.lcm_dvd fun z hz =>
    (bounds (primitive (hp z hz)) ha).2) (Nat.lcm_dvd ?_ ?_)
  · exact hx.symm.dvd.trans (Finset.lcm_dvd fun z hz => (Nat.dvd_lcm_left _ _).trans (he z hz))
  exact hy.symm.dvd.trans (Finset.lcm_dvd fun z hz => (Nat.dvd_lcm_right _ _).trans (he z hz))

lemma consecutive (x : ℕ) (hk : 2 ≤ k) : (Ioc x (x + k)).gcd id = 1 := by
  have h₁ : (Ioc x (x + k)).gcd id ∣ x + 1 :=
    Finset.gcd_dvd (b := x + 1) (mem_Ioc.mpr (by omega))
  have h₂ : (Ioc x (x + k)).gcd id ∣ x + 2 :=
    Finset.gcd_dvd (b := x + 2) (mem_Ioc.mpr (by omega))
  exact Nat.eq_one_of_dvd_one (by simpa using Nat.dvd_sub h₂ h₁)

theorem cover (hk : 2 ≤ k) (hx : E.image Prod.fst = Ioc x (x + k))
    (hy : E.image Prod.snd = Ioc y (y + k)) :
    E.gcd (read (lcmInterval x k) (lcmInterval y k)) =
        (lcmInterval x k).gcd (lcmInterval y k) ∧
    E.lcm (read (lcmInterval x k) (lcmInterval y k)) =
        (lcmInterval x k).lcm (lcmInterval y k) := by
  constructor
  · apply meet
    · rw [Finset.gcd_eq_gcd_image,hx,consecutive x hk]
    rw [Finset.gcd_eq_gcd_image,hy,consecutive y hk]
  apply join (lcmInterval_pos _ _)
  · intro z hz
    have ht : z.1 ∈ Ioc x (x + k) := hx ▸ mem_image_of_mem Prod.fst hz
    exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp ht).1
  · rw [Finset.lcm_eq_lcm_image,hx]; rfl
  rw [Finset.lcm_eq_lcm_image,hy]; rfl

/-- 两项相邻时只用这两项就能恢复共同部分。 -/
theorem adjacent (A B i j : ℕ) :
    (read A B (i,j)).gcd (read A B (i+1,j+1)) = A.gcd B := by
  apply Nat.dvd_antisymm
  · have hl := Nat.dvd_sub ((Nat.gcd_dvd_right (read A B (i,j)) _).trans
      (left A B (i+1,j+1))) ((Nat.gcd_dvd_left _ _).trans (left A B (i,j)))
    have hr := Nat.dvd_sub ((Nat.gcd_dvd_right (read A B (i,j)) _).trans
      (right A B (i+1,j+1))) ((Nat.gcd_dvd_left _ _).trans (right A B (i,j)))
    simp only [add_mul,one_mul,Nat.add_sub_cancel_left] at hl hr
    exact Nat.dvd_gcd hl hr
  have hd (z : Cell) : A.gcd B ∣ read A B z := Nat.dvd_gcd
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  exact Nat.dvd_gcd (hd _) (hd _)

/-- 只需相邻两次读数不同就能排除相等。对覆盖全体行列的一组读数，
两两相同也足以推出两段最小公倍数相等。 -/
theorem flat_iff (hk : 2 ≤ k) (hx : E.image Prod.fst = Ioc x (x + k))
    (hy : E.image Prod.snd = Ioc y (y + k)) :
    (∀ z ∈ E, ∀ w ∈ E, read (lcmInterval x k) (lcmInterval y k) z =
        read (lcmInterval x k) (lcmInterval y k) w) ↔ lcmInterval x k = lcmInterval y k := by
  obtain ⟨hm,hj⟩ := cover hk hx hy
  let A := lcmInterval x k
  let B := lcmInterval y k
  constructor
  · intro h
    have he : A.lcm B ∣ A.gcd B := by
      rw [← show E.lcm (read A B) = A.lcm B from hj,← show E.gcd (read A B) = A.gcd B from hm]
      exact Finset.lcm_dvd fun z hz => Finset.dvd_gcd fun w hw => (h z hz w hw).dvd
    exact Nat.dvd_antisymm
      ((Nat.dvd_lcm_left _ _).trans (he.trans (Nat.gcd_dvd_right _ _)))
      ((Nat.dvd_lcm_right _ _).trans (he.trans (Nat.gcd_dvd_left _ _)))
  intro h z hz w hw
  have he (t : Cell) (ht : t ∈ E) : read A B t = A := by
    have hl : read A B t ∣ A.lcm B := (Finset.dvd_lcm ht).trans hj.dvd
    have hg : A.gcd B ∣ read A B t := hm.symm.dvd.trans (Finset.gcd_dvd ht)
    have hab : A = B := h
    exact Nat.dvd_antisymm (hl.trans (Nat.lcm_dvd (dvd_refl _) hab.symm.dvd))
      ((Nat.dvd_gcd (dvd_refl _) hab.dvd).trans hg)
  exact (he z hz).trans (he w hw).symm

end Erdos677.RayPairing
