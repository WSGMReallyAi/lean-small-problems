module

public import LeanSmallProblems.Erdos677.ContactCover
public import LeanSmallProblems.Erdos677.Strip

/-!
# 任意真子集覆盖的整除与高度二择一

结式为零时保留例外，另给出曲线不可约假设下的统一终止界。
-/

@[expose] public section
namespace Erdos677.ContactStop
open Finset Polynomial ContactCover Eliminate
noncomputable section

variable {A B k d n r : ℕ} {S : Finset ℕ} {G : Bi}

lemma vertical (hk : 0 < k) (hb : 0 < B) :
    (curve k A B).natDegree = k := by
  have hu : (Path.block k X).natDegree = k := by
    unfold Path.block
    rw [natDegree_prod _ _ (fun i _ => X_add_C_ne_zero _)]
    simp only [natDegree_X_add_C, sum_const, Nat.card_Ioc, Nat.sub_zero, smul_eq_mul, mul_one]
  have hf : ((Path.block k X * C (B : ℤ)).map C).natDegree = k := by
    rw [natDegree_map_eq_of_injective C_injective,natDegree_mul_C (by positivity),hu]
  rw [curve,natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_C,hf]; exact hk),hf]

def bound (k : ℕ) (G : Bi) :=
  price k ^ order k * size G * (2 * Nat.lcmUpto k * k) ^ (order k - 1)

def exceptional (k A B : ℕ) (G : Bi) :=
  ((curve k A B).resultant G).trailingCoeff.natAbs

lemma cancel {h x y : ℕ} (hd : 0 < d) (hh : 0 < h)
    (he : d ≤ x * r) (hw : x ^ h ≤ y * d ^ (h - 1)) :
    d ≤ y * r ^ h := by
  have hu : d ^ h ≤ y * d^(h - 1) * r ^ h := (Nat.pow_le_pow_left he h).trans (by
    rw [mul_pow]
    exact Nat.mul_le_mul_right (r^h) hw)
  rw [mul_right_comm y,show d^h = d * d^(h - 1) by
    rw [← pow_succ',Nat.sub_add_cancel hh]] at hu
  exact Nat.le_of_mul_le_mul_right hu (by positivity)

lemma height (hk : 0 < k) (hd : k ≤ d) (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hg : degreeBound G (order k - 1)) (hn : atPair (n + d) n G ≠ 0)
    (hw : covered n d S ^ order k ∣ price k ^ order k * (atPair (n + d) n G).natAbs)
    (hr : d ≤ covered n d S * r) : d ≤ bound k G * r ^ order k := by
  have ht := Recurrence.height_gap (m := n+d) rfl hk hd le_rfl hc.dvd
  have hx : n+d ≤ 2 * Nat.lcmUpto k * k * d := by omega
  have hh := estimate (n := n) (by omega) hx (by omega) hg
  have hp := price_pos k
  have hz := Int.natAbs_pos.mpr hn
  apply cancel (by omega) (show 0 < order k by unfold order; omega) hr
  refine (Nat.le_of_dvd (by positivity) hw).trans ?_
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  unfold bound
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- 先固定多项式，再对任意起点、间距和覆盖余量作出判定。 -/
theorem alternative (hb : 0 < B) (hc : A.Coprime B) (hs : S ⊆ Ioc 0 k) (ht : #S < k) :
    ∃ G : Bi, G ≠ 0 ∧ G.natDegree < k ∧ degreeBound G (order k - 1) ∧
      ∀ n d r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
        prodI (n + d) k * A = prodI n k * B → d ≤ covered n d S * r →
        n + d ∣ exceptional k A B G ∨ d ≤ bound k G * r ^ order k := by
  obtain ⟨G,hg,hl,hd,hw⟩ := construct hb hc hs ht
  refine ⟨G,hg,hl,hd,fun n d r hkd he hf hr => ?_⟩
  by_cases h : atPair (n + d) n G = 0
  · have hv : atPair (n + d) n (curve k A B) = 0 := by
      rw [value,sub_eq_zero]
      exact_mod_cast hf
    left
    exact Path.root_dvd (by omega) (obstruction hv h (by rw [vertical (by omega) hb]; omega))
  exact Or.inr (height (by omega) hkd he hd h (hw n d (by omega) hf) hr)

theorem uniform (hb : 0 < B) (hc : A.Coprime B) (hs : S ⊆ Ioc 0 k) (ht : #S < k)
    (hir : Irreducible ((curve k A B).map embed)) :
    ∃ C : ℕ, ∀ n d r, k ≤ d → lcmInterval (n + d) k = lcmInterval n k →
      prodI (n + d) k * A = prodI n k * B → d ≤ covered n d S * r →
      d ≤ C * r ^ order k := by
  obtain ⟨G,hg,hl,_,h⟩ := alternative hb hc hs ht
  refine ⟨max (exceptional k A B G) (bound k G),fun n d r hkd he hf hr => ?_⟩
  rcases h n d r hkd he hf hr with h₁|h₂
  · have hp : 0 < exceptional k A B G := Int.natAbs_pos.mpr
      (trailingCoeff_ne_zero.mpr (res_ne hir hg (by rw [vertical (by omega) hb]; exact hl)))
    have hu := Nat.le_of_dvd hp h₁
    have hpos : 0 < r := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hr; omega)
    exact (show d ≤ max (exceptional k A B G) (bound k G) by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact h₂.trans (Nat.mul_le_mul_right _ (le_max_right _ _))

end
end Erdos677.ContactStop
