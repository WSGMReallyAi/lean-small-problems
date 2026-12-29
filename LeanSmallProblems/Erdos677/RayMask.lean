module

public import LeanSmallProblems.Erdos677.RayBind

/-!
# 删去中心后，逐方向的同余命中何时仍然全部存在

中心的两个坐标都是 q 的倍数。对称矩形的两个半径为 h 和 t。
允许各方向各自换格时，分界恰是 (h + 1)(t + 1)。允许的方向可以任意集中。
-/

@[expose] public section
namespace Erdos677.RayMask
open Finset RationalRead RationalFive RayBind

variable {I J h t q u v p e : ℕ} {l r : ℝ}

def hole (I J h t : ℕ) :=
  (Icc (I - h) (I + h) ×ˢ Icc (J - t) (J + t)).erase (I,J)

def survives (I J h t q u v : ℕ) :=
  ∃ z ∈ hole I J h t, align q u v z.1 z.2

/-- 两点同色，作差后平移到中心。这里不需要模数是素数幂。 -/
theorem small (hi : h ≤ I) (hj : t ≤ J) (hI : q ∣ I) (hJ : q ∣ J)
    (hq : 0 < q) (hs : q < (h + 1) * (t + 1)) (u v : ℕ) :
    survives I J h t q u v := by
  let f (z : ℕ × ℕ) := (u * z.1 + v * z.2) % q
  let F := range (h + 1) ×ˢ range (t + 1)
  have hf : Set.MapsTo f ↑F ↑(range q) := fun z _ => mem_range.mpr (Nat.mod_lt _ hq)
  obtain ⟨z,hz,w,hw,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (range q).card < F.card by simpa [F] using hs) hf
  change z ∈ F at hz
  change w ∈ F at hw
  simp only [F,mem_product,mem_range] at hz hw
  let i := I + z.1 - w.1
  let j := J + w.2 - z.2
  have ha : i + w.1 = I + z.1 := by unfold i; omega
  have hb : j + z.2 = J + w.2 := by unfold j; omega
  refine ⟨(i,j),?_,?_⟩
  · simp only [hole,mem_erase,mem_product,mem_Icc]
    refine ⟨fun hh => hn (Prod.ext ?_ ?_),by omega,by omega⟩ <;> simp at hh <;> omega
  have hc : u * I ≡ v * J [MOD q] :=
    (dvd_mul_of_dvd_right hI u).modEq_zero_nat.trans (dvd_mul_of_dvd_right hJ v).zero_modEq_nat
  have hd : u * z.1 + v * z.2 ≡ u * w.1 + v * w.2 [MOD q] := he
  apply Nat.ModEq.add_right_cancel' (u * w.1 + v * z.2)
  change u * i + _ ≡ v * j + _ [MOD q]
  rw [← add_assoc,← mul_add,ha,mul_add,add_assoc,add_comm (u * w.1),
    ← add_assoc (v * j),← mul_add,hb,mul_add,add_assoc (v * J),add_comm (v * w.2)]
  exact hc.add hd

lemma large (hI : q ∣ I) (hJ : q ∣ J) (hs : (h + 1) * (t + 1) ≤ q) :
    ¬ survives I J h t q 1 (h + 1) := by
  rintro ⟨⟨i,j⟩,hz,he⟩
  simp only [hole,mem_erase,mem_product,mem_Icc] at hz
  simp only [align,one_mul] at he
  have hc : i + (h + 1) * J ≡ I + (h + 1) * j [MOD q] := by
    rw [add_comm I]
    exact he.add ((dvd_mul_of_dvd_right hJ (h + 1)).modEq_zero_nat.trans hI.zero_modEq_nat)
  have hf : i + (h + 1) * J = I + (h + 1) * j := by
    have hl := Nat.mul_le_mul_left (h + 1) (show J ≤ j + t by omega)
    have hr := Nat.mul_le_mul_left (h + 1) (show j ≤ J + t by omega)
    rw [mul_add] at hl hr hs
    exact le_antisymm (hc.le_of_lt_add (by omega)) (hc.symm.le_of_lt_add (by omega))
  rcases lt_trichotomy j J with h'|h'|h'
  · have ht := Nat.mul_le_mul_left (h + 1) (show j + 1 ≤ J from h')
    rw [mul_add,mul_one] at ht
    omega
  · subst j
    exact hz.1 (Prod.ext (Nat.add_right_cancel hf) rfl)
  have ht := Nat.mul_le_mul_left (h + 1) (show J + 1 ≤ j from h')
  rw [mul_add,mul_one] at ht
  omega

theorem sharp (hi : h ≤ I) (hj : t ≤ J) (hI : q ∣ I) (hJ : q ∣ J)
    (hq : 0 < q) (hl : 0 ≤ l) (hr : l < r) :
    (∀ u v, valid l r (u,v) → survives I J h t q u v) ↔ q < (h + 1) * (t + 1) := by
  refine ⟨?_,fun hs u v _ => small hi hj hI hJ hq hs u v⟩
  intro ha
  by_contra! hs
  have hc : Nat.Coprime 1 (h + 1) := by simp
  obtain ⟨u,v,huv,he⟩ := RationalProfile.lift hc one_pos (Nat.succ_pos _) hq hl hr
  obtain ⟨z,hz,hf⟩ := ha u v huv
  apply large hI hJ hs
  exact ⟨z,hz,((RationalProfile.complete hc huv.2.2.1).mp he q (dvd_refl _) _ _).mpr hf⟩

lemma only (hI : q ∣ I) (hi : q ∣ u) (hh : h < q) (hu : u ∈ Icc (I - h) (I + h)) :
    u = I := by
  have ht := hi.modEq_zero_nat.trans hI.zero_modEq_nat
  rw [mem_Icc] at hu
  exact le_antisymm (ht.le_of_lt_add (by omega)) (ht.symm.le_of_lt_add (by omega))

/-- 若该层只由中心承载，同格合并任意一对行列式为单位的方向即能检出删除。 -/
theorem detect (hp : p.Prime) (he : 0 < e)
    (hI : p ^ e ∣ I) (hJ : p ^ e ∣ J) (hh : h < p ^ e) (ht : t < p ^ e)
    {s d : ℕ} (det : v * s = u * d + 1) :
    ¬ p ^ e ∣ (hole I J h t).lcm (pair 1 1 u v s d) := by
  intro hd
  obtain ⟨z,hz,ha⟩ := witness hp he hd
  rw [cell 1 1 det,one_mul,one_mul,Nat.dvd_gcd_iff] at ha
  rw [hole,mem_erase,mem_product] at hz
  exact hz.1 (Prod.ext (only hI ha.1 hh hz.2.1) (only hJ ha.2 ht hz.2.2))

end Erdos677.RayMask
