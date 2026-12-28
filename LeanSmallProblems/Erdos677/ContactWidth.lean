module

public import LeanSmallProblems.Erdos677.ContactStop
public import LeanSmallProblems.Erdos677.ContactInfinity
public import LeanSmallProblems.Erdos677.QuotientGap

/-!
# 不用曲线不可约性时可无条件覆盖的位置数

宽度 w 是保留的第二变量幂次数目。对短于 w 的位置集先构造辅助式，
再用真实方向的次数排除高处的公共零点。
-/

@[expose] public section
namespace Erdos677.ContactWidth
open Finset ContactInfinity ContactCover Eliminate Period
noncomputable section

variable {A B k w d n r : ℕ} {S : Finset ℕ}

def admissible (k w : ℕ) : Prop :=
  ∀ e v : ℕ, 0 < e → e < w → 0 < v → v ≤ Nat.log 2 k → ¬k ∣ e * v

lemma short (h : (w - 1) * Nat.log 2 k < k) : admissible k w := by
  intro e v he hw hv hl hd
  exact h.not_ge ((Nat.le_of_dvd (Nat.mul_pos he hv) hd).trans
    (Nat.mul_le_mul (by omega) hl))

lemma wide (hk : k.Prime) : admissible k k := by
  intro e v he hw hv hl hd
  rcases hk.dvd_mul.mp hd with h|h
  · exact hw.not_ge (Nat.le_of_dvd he h)
  exact (Nat.log_lt_self 2 hk.ne_zero).not_ge ((Nat.le_of_dvd hv h).trans hl)

lemma valuation (h : admissible k w) (ha : 0 < A) (hab : A < B)
    (hb : B ∣ Nat.lcmUpto k) : separates k A B w := by
  obtain ⟨p,hp,hh,hu⟩ := PeakSlope.witness ha hab hb
  exact fun e he hw => ⟨p,hp,Or.inl (h e _ he hw (by omega) (by omega))⟩

def controls (k w A B : ℕ) (S : Finset ℕ) (C : ℕ) :=
  ∀ n d r, k ≤ d → lcmInterval (n+d) k = lcmInterval n k →
    prodI (n+d) k * A = prodI n k * B → d ≤ covered n d S * r →
    d ≤ C * r ^ order w

lemma basic (hk : 0 < k) (ha : 0 < A) (hb : 0 < B) (hc : A.Coprime B)
    (hw : separates k A B w) (hs : S ⊆ Ioc 0 k) (ht : #S < w) :
    ∃ C : ℕ, controls k w A B S C := by
  obtain ⟨G,hg,hl,hd,hj⟩ := construct hb hc hs ht
  obtain ⟨H,hH⟩ := bounded hk ha hb hw hg hl
  let R := price k ^ order w * size G * (2 * Nat.lcmUpto k * k) ^ (order w - 1)
  refine ⟨max H R,fun n d r hkd he hf hr => ?_⟩
  by_cases hz : atPair (n+d) n G = 0
  · have hu := hH _ _ (by omega) (by omega) hf hz
    have hpos : 0 < r := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hr; omega)
    exact (show d ≤ max H R by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have ht' := Recurrence.height_gap (m := n+d) rfl hk hkd le_rfl he.dvd
  have hx : n+d ≤ 2 * Nat.lcmUpto k * k * d := by omega
  have hh := estimate (n := n) (by omega) hx (by omega) hd
  have hp := price_pos k
  have hz' := Int.natAbs_pos.mpr hz
  apply le_trans _ (Nat.mul_le_mul_right _ (le_max_right H R))
  apply ContactStop.cancel (by omega) (show 0 < order w by unfold order; omega) hr
  refine (Nat.le_of_dvd (by positivity) (hj n d (by omega) hf)).trans ?_
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  unfold R
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- 先给 k、w 统一选择一个界，容许周期、位置集、起点、间距及余量共同变化。 -/
theorem uniform (hk : 0 < k) (w : ℕ) :
    ∃ C : ℕ, ∀ n d r, k ≤ d → lcmInterval (n+d) k = lcmInterval n k →
      separates k (coef n (n+d) k) (coef (n+d) n k) w →
      ∀ S ⊆ Ioc 0 k, #S < w → d ≤ covered n d S * r → d ≤ C * r ^ order w := by
  let T := (Ioc 0 k).powerset ×ˢ ((Ioc 0 (Nat.lcmUpto k)) ×ˢ (Ioc 0 (Nat.lcmUpto k)))
  have get (x : ↥T) : ∃ C : ℕ, #x.val.1 < w → x.val.2.1.Coprime x.val.2.2 →
      separates k x.val.2.1 x.val.2.2 w → controls k w x.val.2.1 x.val.2.2 x.val.1 C := by
    obtain ⟨⟨S,A,B⟩,hx⟩ := x
    simp only [T,mem_product,mem_powerset,mem_Ioc] at hx
    dsimp
    by_cases h : #S < w ∧ A.Coprime B ∧ separates k A B w
    · obtain ⟨C,hC⟩ := basic hk hx.2.1.1 hx.2.2.1 h.2.1 h.2.2 hx.1 h.1
      exact ⟨C,fun _ _ _ => hC⟩
    exact ⟨0,fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose f hf using get
  refine ⟨univ.sup f,fun n d r hd he hv S hs ht hr => ?_⟩
  have hl := QuotientGap.allocation hk hd (one_dvd d) n
  have hb := Nat.le_of_dvd (Nat.lcmUpto_pos _) ((dvd_mul_left _ _).trans hl)
  have ha := Period.strict hk (by omega) he
  let x : ↥T := ⟨(S,coef n (n+d) k,coef (n+d) n k),mem_product.mpr ⟨mem_powerset.mpr hs,
    mem_product.mpr ⟨mem_Ioc.mpr ⟨coef_pos ..,ha.le.trans hb⟩,mem_Ioc.mpr ⟨coef_pos ..,hb⟩⟩⟩⟩
  exact (hf x ht (Period.coprime ..) hv n d r hd he ((exact_ratio ..).mp he) hr).trans
    (Nat.mul_le_mul_right _ (le_sup (f := f) (mem_univ x)))

end
end Erdos677.ContactWidth
