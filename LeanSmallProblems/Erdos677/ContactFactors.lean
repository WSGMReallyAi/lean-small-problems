module

public import LeanSmallProblems.Erdos677.ContactWidth

/-!
# 任意间距因子的联合打包和终止界

把 u ∣ d 的可见部分压到至多 ω(u) 个位置，未见部分由周期差控制。
一次给出全部间距分解和全部周期类的同一个常数。
-/

@[expose] public section
namespace Erdos677.ContactFactors
open Finset Period ContactCover ContactInfinity ContactWidth
noncomputable section

variable {k w n d A B r u : ℕ}

theorem pack (hd : 0 < d) (hu : u ∣ d)
    (he : prodI (n + d) k * A = prodI n k * B) :
    ∃ S ⊆ Ioc 0 k, #S ≤ #u.primeFactors ∧ u ∣ covered n d S * (B-A) := by
  let x := u.gcd (lcmInterval n k)
  have hp := Nat.pos_of_dvd_of_pos hu hd
  have hx : 0 < x := Nat.gcd_pos_of_pos_left _ hp
  obtain ⟨J,hj,ht,hc⟩ := Factors.pack hx (dvd_refl x) (Nat.gcd_dvd_right _ _)
  let S := J.image (fun y => y-n)
  have hs : S ⊆ Ioc 0 k := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    have := mem_Ioc.mp (hj hy)
    exact mem_Ioc.mpr (by omega)
  have hcard := (card_image_le (s := J) (f := fun y => y-n)).trans (ht.trans
    (card_le_card (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) hp.ne')))
  have hv : x ∣ covered n d S := by
    apply hc.trans
    apply Finset.lcm_dvd
    intro y hy
    have hi : y-n ∈ S := mem_image_of_mem _ hy
    have ht' : x ∣ d := (Nat.gcd_dvd_left _ _).trans hu
    apply dvd_trans _ (Finset.dvd_lcm (f := fun i => d.gcd (n+i)) hi)
    have := mem_Ioc.mp (hj hy)
    rw [Nat.add_sub_of_le (by omega)]
    exact Nat.gcd_dvd_gcd_of_dvd_left y ht'
  have ht' : Diagonal.residual d n k ∣ B-A := (Diagonal.compare rfl he).dvd'
  have hf := QuotientSquare.split (u := Diagonal.common d n k)
    (v := Diagonal.residual d n k) (show u ∣ _ by rw [Diagonal.factor]; exact hu)
  rw [Diagonal.common,QuotientSquare.contain hu] at hf
  exact ⟨S,hs,hcard,hf.trans (mul_dvd_mul hv ht')⟩

theorem period_dvd (hk : 0 < k) (hd : k ≤ d) (n : ℕ) :
    coef (n + d) n k ∣ Nat.lcmUpto k :=
  (dvd_mul_left _ _).trans (QuotientGap.allocation hk hd (one_dvd d) n)

/-- 素因子个数可以随 k 变化，余因子 r 也可与 u 不互素。 -/
theorem joint (hk : 0 < k) (w : ℕ) :
    ∃ C : ℕ, ∀ n d u r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      separates k (coef n (n + d) k) (coef (n + d) n k) w →
      d = u * r → #u.primeFactors < w → d ≤ C * r ^ order w := by
  obtain ⟨C,hC⟩ := ContactWidth.uniform hk w
  refine ⟨C * Nat.lcmUpto k ^ order w,fun n d u r hd he hv hf ht => ?_⟩
  have ha := Period.strict hk (by omega) he
  have hb := Nat.le_of_dvd (Nat.lcmUpto_pos _) (period_dvd hk hd n)
  obtain ⟨S,hs,hl,hu⟩ := pack (by omega : 0 < d) (dvd_of_mul_right_eq r hf.symm)
    ((exact_ratio ..).mp he)
  have hp := Nat.pos_of_dvd_of_pos (WindowValuation.carrier_dvd d (fun i => n+i) S)
    (by omega : 0 < d)
  have hr : d ≤ covered n d S * (Nat.lcmUpto k * r) := by
    nth_rw 1 [hf]
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.le_of_dvd
      (Nat.mul_pos hp (Nat.sub_pos_of_lt ha)) hu).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le _ _ |>.trans hb)))
  have h := hC n d _ hd he hv S hs (hl.trans_lt ht) hr
  rwa [mul_pow,← mul_assoc] at h

theorem uniform (hk : 0 < k) (hw : admissible k w) :
    ∃ C : ℕ, ∀ n d u r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      d = u * r → #u.primeFactors < w → d ≤ C * r ^ order w := by
  obtain ⟨C,hC⟩ := joint hk w
  exact ⟨C,fun n d u r hd he => hC n d u r hd he
    (valuation hw (coef_pos ..) (Period.strict hk (by omega) he) (period_dvd hk hd n))⟩

theorem stop (hk : 0 < k) (hw : admissible k w) :
    ∃ H : ℕ, ∀ n d u r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      d = u * r → #u.primeFactors < w → r ^ (2 * order w) ≤ d →
      d ≤ H ∧ n + d + n + k + 1 ≤ 2 * Nat.lcmUpto k * k * H := by
  obtain ⟨C,hC⟩ := uniform hk hw
  refine ⟨C^2,fun n d u r hd he hf ht hs => ?_⟩
  have hv := Nat.pow_le_pow_left (hC n d u r hd he hf ht) 2
  rw [mul_pow,← pow_mul,mul_comm (order w) 2,sq d] at hv
  have hu := Nat.le_of_mul_le_mul_right (hv.trans (Nat.mul_le_mul_left _ hs))
    (by omega : 0 < d)
  exact ⟨hu,(Recurrence.height_gap rfl hk hd le_rfl he.dvd).trans
    (Nat.mul_le_mul_left _ hu)⟩

theorem prime_length (hk : k.Prime) :
    ∃ H : ℕ, ∀ n d, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      #d.primeFactors < k → n + d ≤ H := by
  obtain ⟨H,hH⟩ := stop hk.pos (wide hk)
  refine ⟨2 * Nat.lcmUpto k * k * H,fun n d hd he ht => ?_⟩
  have hh := (hH n d d 1 hd he (mul_one _).symm ht (by rw [one_pow]; exact hk.pos.trans_le hd)).2
  omega

theorem all_lengths (hk : 0 < k) :
    ∃ H : ℕ, ∀ n d, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      #d.primeFactors * Nat.log 2 k < k → n + d ≤ H := by
  by_cases hp : k = 1
  · subst k
    exact ⟨0,fun n d hd he => (erdos_677_k_one (m := n+d) (n := n) (by omega) he).elim⟩
  have hl : 0 < Nat.log 2 k := Nat.log_pos (by decide) (by omega)
  let w := (k - 1) / Nat.log 2 k + 1
  have hw : admissible k w := short (by
    unfold w
    rw [Nat.add_sub_cancel]
    exact (Nat.div_mul_le_self _ _).trans_lt (by omega))
  obtain ⟨H,hH⟩ := stop hk hw
  refine ⟨2 * Nat.lcmUpto k * k * H,fun n d hd he ht => ?_⟩
  have hv : #d.primeFactors < w := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hl).mpr (by omega))
  have hh := (hH n d d 1 hd he (mul_one _).symm hv (by rw [one_pow]; exact hk.trans_le hd)).2
  omega

end
end Erdos677.ContactFactors
