module

public import LeanSmallProblems.Erdos677.RationalFive
public import LeanSmallProblems.Erdos677.RationalCross

/-!
# 任何实开区间中的四方向恢复

将分子、分母两次测试的尺度绑在一起，就可以在不预知任一侧
最小公倍数的情况下，去掉五方向构造中的第三条方向。
-/

@[expose] public section
namespace Erdos677.RationalFour
open Finset RationalRead RationalCone Alignment.Sieve RationalCross
open RationalFive (prim valid edges)

variable {l h : ℝ} {a b c d k N w : ℕ}

def dirs (a b c d N w : ℕ) : Finset (ℕ × ℕ) :=
  {(a,b),(c,d),(a * w + 1,b * w),(c * (N * w),d * (N * w) + 1)}

lemma few (a b c d N w : ℕ) : (dirs a b c d N w).card ≤ 4 := by
  unfold dirs
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

theorem exactMeet (hb₀ : 0 < b) (hc₀ : 0 < c) (det : b * c = a * d + 1)
    (hn : N.Prime ∧ size k a b c d < N)
    (hw : Nat.lcmUpto (threshold (size k a b c d) N) ∣ w) (hb : b ∣ w) (hc : c ∣ w)
    (x y : ℕ) :
    (dirs a b c d N w).gcd (fun z => line x y k z.1 z.2) = common x y k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hh
    by_cases he : e = 0
    · simp [he]
    have get (u v : ℕ) (hz : (u,v) ∈ dirs a b c d N w) :
        hit x y k (p ^ e) u v :=
      (power hp (Nat.pos_of_ne_zero he)).mp (hh.trans (Finset.gcd_dvd hz))
    rcases lt_or_ge (threshold (size k a b c d) N) (p ^ e) with hq|hq
    · exact RationalCross.large (w := w) hb₀ hc₀ det hn hq (get a b (by simp [dirs]))
        (get c d (by simp [dirs])) (get _ _ (by simp [dirs])) (get _ _ (by simp [dirs]))
    have hd := (Cross.upto (pow_pos hp.pos e) hq).trans hw
    exact Nat.dvd_gcd
      (RationalFan.axis (prim a hb) (dvd_mul_of_dvd_right hd b) (get _ _ (by simp [dirs])))
      (RationalFan.axis (prim d (dvd_mul_of_dvd_right hc N))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd N) c)
        (RationalFan.reverse (get _ _ (by simp [dirs]))))
  exact Finset.dvd_gcd fun _ _ => lower _ _ _ _ _

/-- k 可以为 0。位置精度只影响系数大小，四个方向同时适用于所有起点。 -/
theorem uniform (k : ℕ) (hl : 0 ≤ l) (hh : l < h) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ 4 ∧ (∀ z ∈ F, valid l h z) ∧
      ∀ x y, F.gcd (fun z => line x y k z.1 z.2) = common x y k := by
  obtain ⟨T,hT⟩ := exists_nat_gt (2 / (h - l))
  have ht : 2 < (h - l) * T := by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hh)).mp hT
  obtain ⟨a,b,c,d,hb,hbt,hd,hdt,det,h₁,h₂⟩ := bracket hl ht
  have ha : 0 < a := by exact_mod_cast (mul_nonneg hl (Nat.cast_nonneg _)).trans_lt h₁.1
  have hc : 0 < c := by exact_mod_cast (mul_nonneg hl (Nat.cast_nonneg _)).trans_lt h₂.1
  obtain ⟨N,hpN,hlN,_⟩ := Nat.exists_prime_lt_and_le_two_mul (size k a b c d + 1) (by omega)
  let L := Nat.lcmUpto (threshold (size k a b c d) N)
  let w := a * b * c * d * L
  have hp : 0 < L := Nat.lcmUpto_pos _
  have hw : 0 < w := by unfold w; positivity
  have hbw : b ∣ w := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hcw : c ∣ w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have haw : a ≤ w := Nat.le_of_dvd hw (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have hdw : d ≤ w := Nat.le_of_dvd hw (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hl₁ := (edges det h₁ h₂ hb hc hd hw haw hdw hbw hcw).1
  have hN : 0 < N := hpN.pos
  have hh' : w ≤ N * w := Nat.le_mul_of_pos_left _ hN
  have hl₂ := (edges det h₁ h₂ hb hc hd (Nat.mul_pos hN hw) (haw.trans hh') (hdw.trans hh')
    (dvd_mul_of_dvd_right hbw N) (dvd_mul_of_dvd_right hcw N)).2
  have hab : a.Coprime b := (unit (u := b) (v := a) (r := c) (s := d)
    (by rw [mul_comm c b,det,mul_comm d a])).symm
  have hcd : c.Coprime d := unit det
  refine ⟨dirs a b c d N w,few _ _ _ _ _ _,?_,
    exactMeet hb hc det ⟨hpN,by omega⟩ (dvd_mul_left L _) hbw hcw⟩
  intro z hz
  simp only [dirs,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl
  · exact ⟨ha,hb,hab,h₁⟩
  · exact ⟨hc,hd,hcd,h₂⟩
  · exact hl₁
  exact hl₂

end Erdos677.RationalFour
