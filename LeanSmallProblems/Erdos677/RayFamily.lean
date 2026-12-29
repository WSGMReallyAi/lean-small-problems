module

public import LeanSmallProblems.Erdos677.RayInterval

/-!
# 先逐配对除去低层，再合并任意一族配对

所得公因数等于单侧缺额乘以所有漏格的高层因子。该式不要求预先给定
两侧最小公倍数或共同部分。允许重复配对，也允许配对之间有交集。
-/

@[expose] public section
namespace Erdos677.RayFamily
open Finset RayCost RayInterval Overlap
open RaySort (Match paired)
open Packets (grid packet cell packet_pos)

variable {k : ℕ} {ι : Type*} [Fintype ι]

def edge (m : Match k) (i : Fin k) := ((m.1 i).val + 1,(m.2 i).val + 1)
def edges (m : Match k) := univ.image (edge m)
def covered (f : ι → Match k) := univ.biUnion fun t => edges (f t)

def high (x y : ℕ) (m : Match k) :=
  cost (block x k) (block y k) m /
    cost (clip (Nat.lcmUpto k) (block x k)) (clip (Nat.lcmUpto k) (block y k)) m

def value (x y : ℕ) (f : ι → Match k) := univ.gcd fun t => high x y (f t)

lemma subset (m : Match k) : edges m ⊆ grid k := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  simp only [edge,grid,mem_product,mem_Ioc]
  omega

lemma inside (f : ι → Match k) : covered f ⊆ grid k := by
  intro z hz
  obtain ⟨t,_,ht⟩ := mem_biUnion.mp hz
  exact subset (f t) ht

lemma packets (x y : ℕ) (f : ι → Match k) :
    univ.lcm (fun t => mass x y k (edges (f t))) = mass x y k (covered f) := by
  apply Nat.dvd_antisymm
  · exact Finset.lcm_dvd fun t ht =>
      prod_dvd_prod_of_subset _ _ _ (fun _ hz => mem_biUnion.mpr ⟨t,ht,hz⟩)
  apply Packets.product_dvd le_rfl (inside f)
  intro z hz
  obtain ⟨t,ht,hs⟩ := mem_biUnion.mp hz
  exact (dvd_prod_of_mem _ hs).trans (Finset.dvd_lcm ht)

lemma edge_product (x y : ℕ) (m : Match k) :
    (∏ i, paired (clip (Nat.lcmUpto k) (block x k)) (clip (Nat.lcmUpto k) (block y k)) m i) *
      mass x y k (edges m) = ∏ i, paired (block x k) (block y k) m i := by
  have hi : Set.InjOn (edge m) ↑(univ : Finset (Fin k)) := by
    intro i _ j _ he
    exact m.1.injective (Fin.ext (Nat.add_right_cancel (congrArg Prod.fst he)))
  rw [mass,edges,prod_image hi,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  simp only [paired,clip,packet,cell,edge,block,← add_assoc]
  rw [← Nat.gcd_assoc, Nat.gcd_right_comm _ (Nat.lcmUpto k),Nat.gcd_assoc,
    Nat.gcd_self,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]

lemma total (x y k : ℕ) :
    (∏ i, block y k i) = (∏ i, clip (Nat.lcmUpto k) (block y k) i) *
      (JetDefect.defect y x k * mass x y k (grid k)) := by
  have hs := RepeatBase.split_above univ (block y k) (fun i _ => RayInterval.pos y k i)
    (Nat.lcmUpto_pos k) (repeated y k)
  rw [whole,Nat.gcd_eq_right (Signal.base_dvd y k)] at hs
  have he := JetDefect.split y x k
  rw [JetDefect.common,Nat.gcd_comm,← Signal.full_mass,mul_left_comm] at he
  rw [hs] at he
  rw [Nat.eq_of_mul_eq_mul_left (Nat.lcmUpto_pos k) he,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

theorem split (x y : ℕ) (m : Match k) :
    cost (block x k) (block y k) m =
      cost (clip (Nat.lcmUpto k) (block x k)) (clip (Nat.lcmUpto k) (block y k)) m *
        (JetDefect.defect y x k * mass x y k (grid k \ edges m)) := by
  have hp := prod_pos (s := univ) (f := paired (block x k) (block y k) m)
    (fun i _ => RaySort.pos (RayInterval.pos x k) _ m i)
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [complement,← edge_product x y m,total x y,← complement
    (clip (Nat.lcmUpto k) (block x k)) (clip (Nat.lcmUpto k) (block y k)) m]
  have he : mass x y k (grid k \ edges m) * mass x y k (edges m) = mass x y k (grid k) :=
    prod_sdiff (subset m)
  rw [← he]
  ring

theorem single (x y : ℕ) (m : Match k) :
    high x y m = JetDefect.defect y x k * mass x y k (grid k \ edges m) := by
  apply Nat.div_eq_of_eq_mul_right _ (split x y m)
  refine prod_pos fun i _ => ?_
  have h := positive (RayInterval.pos y k) (Nat.lcmUpto k) (m.2 i)
  exact Nat.div_pos (Nat.gcd_le_left _ h) (Nat.gcd_pos_of_pos_left _ h)

theorem formula [Nonempty ι] (x y : ℕ) (f : ι → Match k) :
    value x y f = JetDefect.defect y x k * mass x y k (grid k \ covered f) := by
  have he (s : Finset (ℕ × ℕ)) (hs : s ⊆ grid k) :
      JetDefect.defect y x k * mass x y k (grid k \ s) * mass x y k s =
        JetDefect.defect y x k * mass x y k (grid k) := by
    rw [mul_assoc,mass,mass,prod_sdiff hs]
    rfl
  have ht := dual (fun t => high x y (f t)) (fun t => mass x y k (edges (f t)))
    (Nat.mul_pos (JetDefect.defect_pos y x k) (prod_pos fun z hz => packet_pos x y k hz))
    (fun t => by rw [single]; exact he _ (subset _))
  rw [packets] at ht
  exact Nat.eq_of_mul_eq_mul_right (prod_pos fun z hz => packet_pos x y k (inside f hz))
    (ht.trans (he _ (inside f)).symm)

theorem recover [Nonempty ι] (x y : ℕ) {f : ι → Match k} (hf : covered f = grid k) :
    value x y f = JetDefect.defect y x k := by
  rw [formula,hf]
  simp [mass]

end Erdos677.RayFamily
