module

public import LeanSmallProblems.Erdos677.RayFamily

/-!
# 不依赖起点的配对族

预先选定的配对族对所有合法区间都能精确恢复单侧缺额，当且仅当它覆盖每一格。
这个特定读法恰需 k 组。只用循环平移即可达到。
-/

@[expose] public section
namespace Erdos677.RayCover
open Finset RayFamily JetDefect
open Packets (grid packet cell)
open RaySort (Match)

variable {k : ℕ} {ι : Type*} [Fintype ι] {f : ι → Match k}

lemma price (hf : covered f = grid k) (hk : 0 < k) : k ≤ Fintype.card ι := by
  have hs (t : ι) : (edges (f t)).card ≤ k :=
    card_image_le.trans_eq (by simp)
  have hl : (covered f).card ≤ Fintype.card ι * k :=
    card_biUnion_le.trans ((sum_le_sum (fun t _ => hs t)).trans_eq (by simp))
  rw [hf,grid,card_product,Nat.card_Ioc,Nat.sub_zero] at hl
  exact le_of_mul_le_mul_right hl hk

def cyclic [NeZero k] (t : Fin k) : Match k := (Equiv.refl _,Equiv.addRight t)

theorem full [NeZero k] : covered (cyclic (k := k)) = grid k := by
  apply Subset.antisymm (inside _)
  rintro ⟨i,j⟩ hz
  simp only [grid,mem_product,mem_Ioc] at hz
  let a : Fin k := ⟨i - 1,by omega⟩
  let b : Fin k := ⟨j - 1,by omega⟩
  refine mem_biUnion.mpr ⟨b - a,mem_univ _,mem_image.mpr ⟨a,mem_univ _,?_⟩⟩
  change (a.val + 1,(a + (b - a)).val + 1) = (i,j)
  rw [add_comm a,sub_add_cancel]
  simp only [a,b,Prod.mk.injEq]
  omega

theorem exact [NeZero k] (x y : ℕ) :
    value x y (cyclic (k := k)) = defect y x k := recover x y full

lemma place {z : ℕ × ℕ} (hz : z ∈ grid k) (H : ℕ) :
    ∃ x y, H ≤ x ∧ x + k ≤ y ∧ 1 < packet x y k z := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2 * k + H + 1)
  have ht : ¬ p ∣ Nat.lcmUpto k := by
    rw [← lcmInterval_zero_eq_lcmUpto]
    intro hd
    obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hprime one_pos
      (show p ^ 1 ∣ lcmInterval 0 k by simpa using hd)
    rw [pow_one] at hi'
    rw [mem_Ioc] at hi
    have := Nat.le_of_dvd hi.1 hi'
    omega
  simp only [grid,mem_product,mem_Ioc] at hz
  let x := p - z.1
  let y := 2 * p - z.2
  refine ⟨x,y,by unfold x; omega,by unfold x y; omega,?_⟩
  have hg : cell x y z = p := by
    rw [cell,show x + z.1 = p by unfold x; omega,show y + z.2 = 2 * p by unfold y; omega]
    exact Nat.gcd_eq_left (dvd_mul_left _ _)
  rw [packet,hg,(hprime.coprime_iff_not_dvd.mpr ht).gcd_eq_one,Nat.div_one]
  exact hprime.one_lt

theorem missed [Nonempty ι] (hn : covered f ≠ grid k) (H : ℕ) :
    ∃ x y, H ≤ x ∧ x + k ≤ y ∧ defect y x k < value x y f := by
  have ht : ¬ grid k ⊆ covered f := fun h => hn (Subset.antisymm (inside f) h)
  obtain ⟨z,hz,hnz⟩ := not_subset.mp ht
  obtain ⟨x,y,hx,hy,ha⟩ := place hz H
  have hp : 0 < Overlap.mass x y k (grid k \ covered f) :=
    prod_pos fun w hw => Packets.packet_pos x y k (mem_sdiff.mp hw).1
  have hd : packet x y k z ∣ Overlap.mass x y k (grid k \ covered f) :=
    dvd_prod_of_mem _ (mem_sdiff.mpr ⟨hz,hnz⟩)
  refine ⟨x,y,hx,hy,?_⟩
  rw [formula]
  exact lt_mul_of_one_lt_right (defect_pos _ _ _) (ha.trans_le (Nat.le_of_dvd hp hd))

theorem uniform [Nonempty ι] (H : ℕ) :
    (∀ x y, H ≤ x → x + k ≤ y → value x y f = defect y x k) ↔ covered f = grid k := by
  refine ⟨?_,fun h x y _ _ => recover x y h⟩
  intro he
  by_contra hn
  obtain ⟨x,y,hx,hy,ht⟩ := missed hn H
  exact ht.ne (he x y hx hy).symm

end Erdos677.RayCover
