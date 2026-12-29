module

public import LeanSmallProblems.Erdos677.RationalFive

/-!
# 已知晚段最小公倍数时，在任意窄区间预选三个方向

把新方向 u/v 的命中格代回 a/b，利用 bu - av = 1，
得到 uA 加一个窗口内偏移。允许不同方向命中不同格子。
-/

@[expose] public section
namespace Erdos677.RationalAnchor
open Finset RationalRead RationalTriple RationalCone Alignment.Sieve
open RationalFive (prim valid edges)

variable {l h : ℝ} {x y k a b c d u v n p e w : ℕ}

theorem largeGiven (hp : p.Prime) (he : 0 < e) (det : b * u = a * v + 1)
    (hu : k ≤ u) (hq : u * bound k a b + (k - 1) < p ^ e)
    (hy : p ^ e ∣ lcmInterval y k) (h : hit x y k (p ^ e) a b)
    (h' : hit x y k (p ^ e) u v) : p ^ e ∣ common x y k := by
  obtain ⟨i,hi,j,hj,hh⟩ := h'
  obtain ⟨j₀,hj₀,hd⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hy
  obtain ⟨A,hA,ha⟩ := move h hi hj
  let C := (j : ℤ) - j₀
  have hC : C.natAbs ≤ bound k 0 1 := by
    have ht := mem_Ioc.mp hj
    have ht' := mem_Ioc.mp hj₀
    simp only [bound,zero_add,one_mul,C]
    omega
  have hu' : C.natAbs < u := by
    have := mem_Ioc.mp hj
    simp only [bound,zero_add,one_mul] at hC
    omega
  have hc : (j : ℤ) ≡ C [ZMOD ↑(p ^ e)] := by
    rw [Int.modEq_iff_dvd]
    simpa [C] using (show (↑(p ^ e) : ℤ) ∣ -(j₀ : ℤ) by
      exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd))
  have hm : (↑(p ^ e) : ℤ) ∣ u * A + C := by
    apply ((ha.mul_left (u : ℤ)).add hc).dvd_iff.mp
    have hd' : (b : ℤ) * u = a * (v : ℤ) + 1 := by exact_mod_cast det
    have hh' := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (Nat.ModEq.symm hh))
    simp only [Nat.cast_mul] at hh'
    convert dvd_mul_of_dvd_right hh' (a : ℤ) using 1
    linear_combination - (j : ℤ) * hd'
  obtain ⟨hh₁,_⟩ := unpack hA hu' (by simpa [bound] using hq) hC hm
  rw [hh₁] at ha
  have hg : align (p ^ e) a b i j := by
    apply Nat.ModEq.symm
    rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
    exact Int.modEq_zero_iff_dvd.mp ha
  exact Nat.dvd_gcd ((cancel det hg hh).1.trans
    (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)) hy

def dirs (a b c d n w : ℕ) : Finset (ℕ × ℕ) :=
  {(a,b),(mix a c n,mix b d n),(a * w + 1,b * w)}

theorem exactMeet (det : b * c = a * d + 1) (ha : 0 < a)
    (hw : Nat.lcmUpto (mix a c k * bound k a b + (k - 1)) ∣ w) (hb : b ∣ w)
    (x y : ℕ) :
    (lcmInterval y k).gcd ((dirs a b c d k w).gcd (fun z => line x y k z.1 z.2)) =
      common x y k := by
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hh
    by_cases he : e = 0
    · simp [he]
    obtain ⟨hy,hh'⟩ := Nat.dvd_gcd_iff.mp hh
    have get (u v : ℕ) (hz : (u,v) ∈ dirs a b c d k w) :
        hit x y k (p ^ e) u v :=
      (power hp (Nat.pos_of_ne_zero he)).mp (hh'.trans (Finset.gcd_dvd hz))
    rcases lt_or_ge (mix a c k * bound k a b + (k - 1)) (p ^ e) with hq|hq
    · have hu : k ≤ mix a c k :=
        (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_right _ _)
      have ht : b * mix a c k = a * mix b d k + 1 := by unfold mix; nlinarith
      exact largeGiven hp (Nat.pos_of_ne_zero he) ht hu hq hy
        (get a b (by simp [dirs])) (get _ _ (by simp [dirs]))
    have hd := (Cross.upto (pow_pos hp.pos e) hq).trans hw
    exact Nat.dvd_gcd
      (RationalFan.axis (prim a hb) (dvd_mul_of_dvd_right hd b) (get _ _ (by simp [dirs]))) hy
  exact Nat.dvd_gcd (Nat.gcd_dvd_right _ _) (Finset.dvd_gcd fun _ _ => lower _ _ _ _ _)

theorem uniform (k : ℕ) (hl : 0 ≤ l) (hh : l < h) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ 3 ∧ (∀ z ∈ F, valid l h z) ∧
      ∀ x y, (lcmInterval y k).gcd (F.gcd (fun z => line x y k z.1 z.2)) = common x y k := by
  obtain ⟨T,hT⟩ := exists_nat_gt (2 / (h - l))
  have ht : 2 < (h - l) * T := by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hh)).mp hT
  obtain ⟨a,b,c,d,hb,hbt,hd,hdt,det,h₁,h₂⟩ := bracket hl ht
  have ha : 0 < a := by exact_mod_cast (mul_nonneg hl (Nat.cast_nonneg _)).trans_lt h₁.1
  have hc : 0 < c := by exact_mod_cast (mul_nonneg hl (Nat.cast_nonneg _)).trans_lt h₂.1
  let n := k
  let L := Nat.lcmUpto (mix a c k * bound k a b + (k - 1))
  let w := a * b * c * d * L
  have hp : 0 < L := Nat.lcmUpto_pos _
  have hw : 0 < w := by unfold w; positivity
  have hbw : b ∣ w := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hcw : c ∣ w := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have haw : a ≤ w := Nat.le_of_dvd hw (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _)
  have hdw : d ≤ w := Nat.le_of_dvd hw (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  obtain ⟨hl₁,_⟩ := edges det h₁ h₂ hb hc hd hw haw hdw hbw hcw
  have h₃ := combine (k := n + 1) hl hbt hd hdt h₁ h₂
    (show n ≤ 8 * (n + 1) ^ 2 by nlinarith) (primitive det n).1
  have hab : a.Coprime b := (unit (u := b) (v := a) (r := c) (s := d)
    (by rw [mul_comm c b,det,mul_comm d a])).symm
  refine ⟨dirs a b c d n w,?_,?_,exactMeet det ha (dvd_mul_left L _) hbw⟩
  · unfold dirs
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  intro z hz
  simp only [dirs,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact ⟨ha,hb,hab,h₁⟩
  · exact ⟨h₃.1,h₃.2.1,h₃.2.2.1,h₃.2.2.2.2⟩
  exact hl₁

end Erdos677.RationalAnchor
