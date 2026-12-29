module

public import LeanSmallProblems.Erdos677.RayBalance

/-!
# 先合并配对再除去低层时的误差

精确刻画漏格之外的另一项误差。它整除已覆盖部分，又整除截断后的交积，
因而只含小素数。正反两侧的误差相同。
-/

@[expose] public section
namespace Erdos677.RayOrder
open Finset RayFamily RayBalance RayInterval
open RaySort (Match paired)
open RayCost (cost clip)
open Overlap (mass)
open Packets (grid)

variable {k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

def meet (X Y : Fin k → ℕ) (f : ι → Match k) := univ.gcd (fun t => cost X Y (f t))

def joint (X Y : Fin k → ℕ) (f : ι → Match k) :=
  univ.lcm (fun t => ∏ i, paired X Y (f t) i)

def capped (x k : ℕ) := clip (Nat.lcmUpto k) (block x k)

def correction (x y : ℕ) (f : ι → Match k) :=
  joint (capped x k) (capped y k) f * mass x y k (covered f) /
    joint (block x k) (block y k) f

lemma account (X Y : Fin k → ℕ) (hy : ∀ i, 0 < Y i) (f : ι → Match k) :
    meet X Y f * joint X Y f = ∏ i, Y i :=
  RayCost.dual _ _ (prod_pos fun i _ => hy i) (fun t => RayCost.complement X Y (f t))

omit [Nonempty ι] in
lemma positive (X Y : Fin k → ℕ) (hx : ∀ i, 0 < X i) (f : ι → Match k) :
    0 < joint X Y f := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun t _ =>
      (prod_pos (fun i _ => RaySort.pos hx Y (f t) i)).ne')

omit [Nonempty ι] in
lemma bounds (x y : ℕ) (f : ι → Match k) :
    let D := joint (block x k) (block y k) f
    let C := joint (capped x k) (capped y k) f
    let W := mass x y k (covered f)
    D ∣ C * W ∧ C ∣ D ∧ W ∣ D := by
  intro D C W
  have he (t : ι) :
      (∏ i, paired (capped x k) (capped y k) (f t) i) * mass x y k (edges (f t)) ∣ D :=
    (edge_product x y (f t)).dvd.trans (Finset.dvd_lcm (mem_univ t))
  constructor
  · apply Finset.lcm_dvd
    intro t ht
    rw [← edge_product x y (f t)]
    exact Nat.mul_dvd_mul (Finset.dvd_lcm ht)
      (prod_dvd_prod_of_subset _ _ _ (fun _ hz => mem_biUnion.mpr ⟨t,ht,hz⟩))
  constructor
  · exact Finset.lcm_dvd fun t _ => (dvd_mul_right _ _).trans (he t)
  unfold W
  rw [← packets]
  exact Finset.lcm_dvd fun t _ => (dvd_mul_left _ _).trans (he t)

omit [Nonempty ι] in
theorem small (x y : ℕ) (f : ι → Match k) :
    correction x y f ∣ (joint (capped x k) (capped y k) f).gcd (mass x y k (covered f)) := by
  obtain ⟨ha,hb,hc⟩ := bounds x y f
  have hp := positive (block x k) (block y k) (pos x k) f
  have he := Nat.mul_div_cancel' ha
  apply Nat.dvd_gcd
  · rw [← Nat.mul_dvd_mul_iff_left hp,correction,he,mul_comm (joint (capped x k) _ _)]
    exact Nat.mul_dvd_mul hc (dvd_refl _)
  rw [← Nat.mul_dvd_mul_iff_left hp,correction,he]
  exact Nat.mul_dvd_mul hb (dvd_refl _)

theorem exact (x y : ℕ) (f : ι → Match k) :
    meet (block x k) (block y k) f =
      meet (capped x k) (capped y k) f * value x y f * correction x y f := by
  have hp := positive (block x k) (block y k) (pos x k) f
  have ha : mass x y k (grid k \ covered f) * mass x y k (covered f) =
      mass x y k (grid k) := prod_sdiff (inside f)
  have he : correction x y f * joint (block x k) (block y k) f =
      joint (capped x k) (capped y k) f * mass x y k (covered f) :=
    Nat.div_mul_cancel (bounds x y f).1
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [account _ _ (pos y k),mul_assoc _ (correction x y f),he,formula,total x y,← ha]
  have ht := account (capped x k) (capped y k) (RayCost.positive (pos y k) _) f
  change (∏ i, capped y k i) * _ = _
  rw [← ht]
  ring

omit [Nonempty ι] in
lemma symmetric (X Y : Fin k → ℕ) (f : ι → Match k) :
    joint Y X (back f) = joint X Y f := by
  simp only [joint,paired,back,Prod.fst_swap,Prod.snd_swap,Nat.gcd_comm (Y _)]

omit [Nonempty ι] in
theorem same (x y : ℕ) (f : ι → Match k) :
    correction y x (back f) = correction x y f := by
  have he : mass y x k (covered (back f)) = mass x y k (covered f) := by
    symm
    apply prod_bij (fun z _ => z.swap)
    · exact fun z hz => (RayBalance.swap f z).mpr hz
    · exact fun _ _ _ _ hz => Prod.swap_inj.mp hz
    · exact fun z hz => ⟨z.swap,(RayBalance.swap f z.swap).mp hz,rfl⟩
    intro z _
    simp only [Packets.packet,Packets.cell,Prod.fst_swap,Prod.snd_swap,Nat.gcd_comm (x + z.1)]
  rw [correction,he,symmetric,symmetric]
  rfl

end Erdos677.RayOrder
