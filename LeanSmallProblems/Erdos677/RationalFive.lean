module

public import LeanSmallProblems.Erdos677.RationalTriple

/-!
# 任意窄区间中的五个预选方向

三个方向给出误判上界，再用分子、分母分别含有全部小层的两个方向。
全程不必预先知道任何一侧的最小公倍数。
-/

@[expose] public section
namespace Erdos677.RationalFive
open Finset RationalRead RationalTriple RationalCone Alignment.Sieve

variable {l h : ℝ} {a b c d k n w q : ℕ}

def valid (l h : ℝ) (z : ℕ × ℕ) :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧ inside l h z.1 z.2

lemma prim (a : ℕ) (hb : b ∣ w) : (a * w + 1).Coprime (b * w) := by
  have hu : (a * w + 1).Coprime w := unit (r := 1) (s := a) (by simp)
  exact (Nat.Coprime.of_dvd_right hb hu).mul_right hu

lemma edges (det : b * c = a * d + 1) (h₁ : inside l h a b) (h₂ : inside l h c d)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hw : 0 < w) (ha' : a ≤ w) (hd' : d ≤ w)
    (hb' : b ∣ w) (hc' : c ∣ w) :
    valid l h (a * w + 1,b * w) ∧ valid l h (c * w,d * w + 1) := by
  have hdet : (b : ℝ) * c = (a : ℝ) * d + 1 := by exact_mod_cast det
  have hb₀ : (0 : ℝ) < (b : ℝ) * w := by positivity
  have hd₀ : (0 : ℝ) < d := by positivity
  have hw₀ : (0 : ℝ) < w := by positivity
  have hb₁ : (0 : ℝ) < b := by positivity
  have hl : l * (b * (w : ℝ)) < (a : ℝ) * w := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right h₁.1 hw₀
  have hu : ((c : ℝ) * w) < h * (d * (w : ℝ)) := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_right h₂.2 hw₀
  have hh : 0 < h := pos_of_mul_pos_left
    (lt_trans (by positivity) h₂.2) hd₀.le
  refine ⟨⟨by simp,mul_pos hb hw,prim a hb',?_⟩,
    ⟨mul_pos hc hw,by simp,(prim d hc').symm,?_⟩⟩
  · change inside l h (a * w + 1) (b * w)
    unfold inside
    push_cast
    constructor
    · linarith
    apply lt_of_mul_lt_mul_right _ hd₀.le
    have hdw : (d : ℝ) ≤ w := by exact_mod_cast hd'
    nlinarith [mul_lt_mul_of_pos_right h₂.2 hb₀,congrArg (· * (w : ℝ)) hdet]
  · change inside l h (c * w) (d * w + 1)
    unfold inside
    push_cast
    constructor
    · apply lt_of_mul_lt_mul_right _ hb₁.le
      have haw : (a : ℝ) ≤ w := by exact_mod_cast ha'
      nlinarith [mul_lt_mul_of_pos_right h₁.1
        (show (0 : ℝ) < (d : ℝ) * w + 1 by positivity),congrArg (· * (w : ℝ)) hdet]
    linarith

def dirs (a b c d n w : ℕ) : Finset (ℕ × ℕ) :=
  {(a,b),(c,d),(mix a c n,mix b d n),(a * w + 1,b * w),(c * w,d * w + 1)}

lemma few (a b c d n w : ℕ) : (dirs a b c d n w).card ≤ 5 := by
  unfold dirs
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

theorem exactMeet (det : b * c = a * d + 1) (hn : bound k c d < n)
    (hw : Nat.lcmUpto (n * bound k a b + bound k c d) ∣ w) (hb : b ∣ w) (hc : c ∣ w)
    (x y : ℕ) :
    (dirs a b c d n w).gcd (fun z => line x y k z.1 z.2) = common x y k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hh
    by_cases he : e = 0
    · simp [he]
    have get (u v : ℕ) (hz : (u,v) ∈ dirs a b c d n w) :
        hit x y k (p ^ e) u v :=
      (power hp (Nat.pos_of_ne_zero he)).mp (hh.trans (Finset.gcd_dvd hz))
    rcases lt_or_ge (n * bound k a b + bound k c d) (p ^ e) with hq|hq
    · exact large det hn hq (get a b (by simp [dirs])) (get c d (by simp [dirs]))
        (get _ _ (by simp [dirs]))
    have hd := (Cross.upto (pow_pos hp.pos e) hq).trans hw
    exact Nat.dvd_gcd
      (RationalFan.axis (prim a hb) (dvd_mul_of_dvd_right hd b) (get _ _ (by simp [dirs])))
      (RationalFan.axis (prim d hc) (dvd_mul_of_dvd_right hd c)
        (RationalFan.reverse (get _ _ (by simp [dirs]))))
  exact Finset.dvd_gcd fun _ _ => lower _ _ _ _ _

/-- k 可以为 0。位置精度只影响系数大小，五个方向同时适用于所有起点。 -/
theorem uniform (k : ℕ) (hl : 0 ≤ l) (hh : l < h) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ 5 ∧ (∀ z ∈ F, valid l h z) ∧
      ∀ x y, F.gcd (fun z => line x y k z.1 z.2) = common x y k := by
  obtain ⟨T,hT⟩ := exists_nat_gt (2 / (h - l))
  have ht : 2 < (h - l) * T := by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hh)).mp hT
  obtain ⟨a,b,c,d,hb,hbt,hd,hdt,det,h₁,h₂⟩ := bracket hl ht
  have ha : 0 < a := by exact_mod_cast (mul_nonneg hl (Nat.cast_nonneg _)).trans_lt h₁.1
  have hc : 0 < c := by exact_mod_cast (mul_nonneg hl (Nat.cast_nonneg _)).trans_lt h₂.1
  let n := bound k c d + 1
  let L := Nat.lcmUpto (n * bound k a b + bound k c d)
  let w := a * b * c * d * L
  have hp : 0 < L := Nat.lcmUpto_pos _
  have hw : 0 < w := by unfold w; positivity
  have hbw : b ∣ w := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hcw : c ∣ w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have haw : a ≤ w := Nat.le_of_dvd hw (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have hdw : d ≤ w := Nat.le_of_dvd hw (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨hl₁,hl₂⟩ := edges det h₁ h₂ hb hc hd hw haw hdw hbw hcw
  have h₃ := combine (k := n + 1) hl hbt hd hdt h₁ h₂
    (show n ≤ 8 * (n + 1) ^ 2 by nlinarith) (primitive det n).1
  have hab : a.Coprime b := (unit (u := b) (v := a) (r := c) (s := d)
    (by rw [mul_comm c b,det,mul_comm d a])).symm
  have hcd : c.Coprime d := unit det
  refine ⟨dirs a b c d n w,few _ _ _ _ _ _,?_,
    exactMeet det (Nat.lt_succ_self _) (dvd_mul_left L _) hbw hcw⟩
  intro z hz
  simp only [dirs,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact ⟨ha,hb,hab,h₁⟩
  · exact ⟨hc,hd,hcd,h₂⟩
  · exact ⟨h₃.1,h₃.2.1,h₃.2.2.1,h₃.2.2.2.2⟩
  · exact hl₁
  exact hl₂

end Erdos677.RationalFive
