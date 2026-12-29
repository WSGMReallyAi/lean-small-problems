module

public import LeanSmallProblems.Erdos677.Matrix
public import LeanSmallProblems.Erdos677.MirrorCost

/-!
# 任意行列对任意供给格集的精确缺额

用位置坐标。保留公共低层以后，实际区间本身的缺额和未选中的入射格子
完全分开。结论允许两段的最小公倍数不等。
-/

@[expose] public section
namespace Erdos677.PayGraph
open Finset Packets Overlap MatrixLaw
open MirrorCost (debt iff_mul)

variable {x y k a b c : ℕ} {S T : Finset (ℕ × ℕ)} {I J : Finset ℕ}

def supply (x y k : ℕ) (T : Finset (ℕ × ℕ)) := Nat.lcmUpto k * mass x y k T

lemma positive (x y : ℕ) (ht : T ⊆ grid k) : 0 < supply x y k T :=
  Nat.mul_pos (Nat.lcmUpto_pos k) (prod_pos fun _ hz => packet_pos x y k (ht hz))

lemma inside (x y : ℕ) (ht : T ⊆ grid k) :
    supply x y k T ∣ (lcmInterval x k).gcd (lcmInterval y k) := by
  rw [← Signal.full_mass]
  exact Nat.mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ _ ht)

lemma lcm (x y : ℕ) (ht : T ⊆ grid k) :
    supply x y k T = (Nat.lcmUpto k).lcm (T.lcm (cell x y)) := by
  have he : mass x y k T = debt (T.lcm (cell x y)) (Nat.lcmUpto k) :=
    exact_product le_rfl ht (fun _ hz => Finset.dvd_lcm hz) (fun _ h => Finset.lcm_dvd h)
  rw [supply,he,debt,Nat.lcm_comm]
  apply Nat.mul_left_cancel (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos k))
  rw [Nat.gcd_mul_lcm,mul_left_comm,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),mul_comm]

lemma tower (a : ℕ) (hb : 0 < b) (hc : c ∣ b) :
    debt a c = debt a b * debt (a.gcd b) c := by
  have he : (a.gcd b).gcd c = a.gcd c := by rw [Nat.gcd_assoc,Nat.gcd_eq_right hc]
  unfold debt
  apply Nat.mul_right_cancel (Nat.gcd_pos_of_pos_right a (Nat.pos_of_dvd_of_pos hc hb))
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),mul_assoc,← he,
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

lemma complement (x y : ℕ) (hs : S ⊆ grid k) (ht : T ⊆ grid k) (r : ℕ) :
    mass x y k S ∣ mass x y k T * r ↔ mass x y k (S \ T) ∣ r := by
  constructor
  · intro h
    have hc : (mass x y k (S \ T)).Coprime (mass x y k T) := by
      apply Nat.Coprime.prod_left
      intro z hz
      apply Nat.Coprime.prod_right
      intro w hw
      obtain ⟨hz,hn⟩ := mem_sdiff.mp hz
      exact Packets.coprime x y le_rfl (hs hz) (ht hw) (by rintro rfl; contradiction)
    exact hc.dvd_of_dvd_mul_left ((prod_dvd_prod_of_subset _ _ _ sdiff_subset).trans h)
  intro h
  apply product_dvd le_rfl hs
  intro z hz
  by_cases he : z ∈ T
  · exact dvd_mul_of_dvd_left (dvd_prod_of_mem _ he) _
  exact dvd_mul_of_dvd_right ((dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hz,he⟩)).trans h) _

lemma account (hb : 0 < b) (hs : S ⊆ grid k) (ht : T ⊆ grid k)
    (hd : supply x y k T ∣ b) (he : mass x y k S = Readout.outside (a.gcd b) k) :
    debt a (supply x y k T) = debt a b * mass x y k (S \ T) := by
  rw [tower a hb hd]
  congr 1
  have h (r : ℕ) : debt (a.gcd b) (supply x y k T) ∣ r ↔ mass x y k (S \ T) ∣ r := by
    rw [iff_mul (positive x y ht),supply,mul_assoc,← outside_iff (Nat.lcmUpto_pos k),
      ← complement x y hs ht,he]
    rfl
  exact Nat.dvd_antisymm ((h _).mpr dvd_rfl) ((h _).mp dvd_rfl)

theorem rows (x y : ℕ) (hi : I ⊆ Ioc 0 k) (ht : T ⊆ grid k) :
    debt (block x I) (supply x y k T) =
      debt (block x I) (lcmInterval y k) * mass x y k ((I ×ˢ Ioc 0 k) \ T) := by
  apply account (lcmInterval_pos y k) (product_subset_product hi (Subset.refl _)) ht
    ((inside x y ht).trans (Nat.gcd_dvd_right _ _))
  rw [mass_rect x y hi (Subset.refl _),full]

theorem columns (x y : ℕ) (hj : J ⊆ Ioc 0 k) (ht : T ⊆ grid k) :
    debt (block y J) (supply x y k T) =
      debt (block y J) (lcmInterval x k) * mass x y k ((Ioc 0 k ×ˢ J) \ T) := by
  apply account (lcmInterval_pos x k) (product_subset_product (Subset.refl _) hj) ht
    ((inside x y ht).trans (Nat.gcd_dvd_left _ _))
  rw [mass_rect x y (Subset.refl _) hj,full,Nat.gcd_comm]

end Erdos677.PayGraph
