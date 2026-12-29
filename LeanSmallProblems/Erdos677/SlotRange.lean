module

public import LeanSmallProblems.Erdos677.SlotStop

/-!
# 同步放大因子的精确值域

固定共同整数与间距。给出每个允许因子的一个显式保留模数。
-/

@[expose] public section
namespace Erdos677.SlotRange
open MirrorCost SlotError

variable {G d M q : ℕ}

lemma extend (hg : 0 < G) (hd : 0 < d) (hm : 0 < M) (hs : M ∣ G)
    (ha : G.gcd d ∣ M) : debt G (M.lcm d) = G / M := by
  have hh : G.gcd d = G.gcd (G.gcd d) := by rw [← Nat.gcd_assoc,Nat.gcd_self]
  rw [debt,swap hg hd (Nat.gcd_pos_of_pos_left d hg) hm hh, Nat.lcm_eq_left ha,
    Nat.gcd_eq_right hs]

lemma choose (hg : 0 < G) (hd : 0 < d) (hq : q ∣ debt G d) :
    0 < G / q ∧ G / q ∣ G ∧ debt G ((G / q).lcm d) = q := by
  have he : G.gcd d * debt G d = G := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hs : q ∣ G := (dvd_mul_of_dvd_right hq _).trans he.dvd
  have hp := Nat.pos_of_dvd_of_pos hs hg
  have hm := Nat.div_pos (Nat.le_of_dvd hg hs) hp
  have hh := Nat.div_dvd_of_dvd hs
  have hc : G.gcd d ∣ G / q := by
    obtain ⟨u,hu⟩ := hq
    rw [hu,mul_left_comm] at he
    have hv : G / q = G.gcd d * u := by
      calc
        _ = q * (G.gcd d * u) / q := congrArg (· / q) he.symm
        _ = _ := Nat.mul_div_cancel_left _ hp
    rw [hv]
    exact dvd_mul_right _ _
  refine ⟨hm,hh,?_⟩
  rw [extend hg hd hm hh hc]
  apply Nat.mul_right_cancel hm
  rw [Nat.div_mul_cancel hh, Nat.mul_div_cancel' hs]

theorem range (hg : 0 < G) (hd : 0 < d) :
    (∃ M, 0 < M ∧ M ∣ G ∧ debt G (M.lcm d) = q) ↔ q ∣ debt G d := by
  constructor
  · rintro ⟨M,hm,_,rfl⟩
    rw [iff_mul (Nat.lcm_pos hm hd)]
    exact ((iff_mul hd).mp (dvd_refl (debt G d))).trans
      (Nat.mul_dvd_mul (Nat.dvd_lcm_right _ _) dvd_rfl)
  · exact fun h => ⟨_,choose hg hd h⟩

end Erdos677.SlotRange
