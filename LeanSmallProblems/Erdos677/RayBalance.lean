module

public import LeanSmallProblems.Erdos677.RayFamily

/-!
# 同一配对的两侧共用漏格因子

单侧直接恢复需要覆盖，双侧约分时任意一组配对已经足够。
-/

@[expose] public section
namespace Erdos677.RayBalance
open Finset JetDefect RayFamily
open RaySort (Match)
open Packets (grid packet cell)
open Overlap (mass)

variable {k : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]

def back (f : ι → Match k) (i : ι) : Match k := (f i).swap

omit [Nonempty ι] in
lemma swap (f : ι → Match k) (z : ℕ × ℕ) :
    z.swap ∈ covered (back f) ↔ z ∈ covered f := by
  simp only [covered,edges,mem_biUnion,mem_image,mem_univ,true_and]
  have he (t : ι) (i : Fin k) : edge (back f t) i = (edge (f t) i).swap := rfl
  simp_rw [he,Prod.swap_inj]

omit [Nonempty ι] in
lemma same (x y : ℕ) (f : ι → Match k) :
    mass x y k (grid k \ covered f) = mass y x k (grid k \ covered (back f)) := by
  have hs (z : ℕ × ℕ) :
      z.swap ∈ grid k \ covered (back f) ↔ z ∈ grid k \ covered f := by
    rw [mem_sdiff,mem_sdiff,swap,grid,mem_product,mem_product]
    exact and_congr and_comm Iff.rfl
  apply prod_bij (fun z _ => z.swap)
  · exact fun z hz => (hs z).mpr hz
  · exact fun _ _ _ _ he => Prod.swap_inj.mp he
  · exact fun z hz => ⟨z.swap,(hs z.swap).mp hz,rfl⟩
  intro z _
  simp only [packet,cell,Prod.fst_swap,Prod.snd_swap,Nat.gcd_comm (x + z.1)]

theorem common_factor (x y : ℕ) (f : ι → Match k) :
    (value x y f).gcd (value y x (back f)) = mass x y k (grid k \ covered f) := by
  rw [formula,formula,← same x y f,Nat.gcd_mul_right,(coprime y x k).gcd_eq_one,one_mul]

theorem recover (x y : ℕ) (f : ι → Match k) :
    MirrorCost.debt (value x y f) (value y x (back f)) = defect y x k := by
  have hp : 0 < mass x y k (grid k \ covered f) :=
    prod_pos fun z hz => Packets.packet_pos x y k (mem_sdiff.mp hz).1
  rw [MirrorCost.debt,common_factor,formula,Nat.mul_div_cancel _ hp]

theorem single (x y : ℕ) (m : Match k) :
    MirrorCost.debt (high x y m) (high y x m.swap) = defect y x k := by
  simpa [value,back] using recover x y (fun _ : Unit => m)

theorem criterion (x y : ℕ) (m : Match k) :
    high x y m = high y x m.swap ↔ lcmInterval x k = lcmInterval y k := by
  have hf : high x y m ∣ high y x m.swap ↔ lcmInterval y k ∣ lcmInterval x k := by
    have hp : 0 < high y x m.swap := by
      rw [RayFamily.single]
      exact Nat.mul_pos (defect_pos _ _ _)
        (prod_pos fun z hz => Packets.packet_pos _ _ _ (mem_sdiff.mp hz).1)
    rw [← MirrorCost.one hp,single]
    exact MirrorCost.one (lcmInterval_pos x k)
  have hg : high y x m.swap ∣ high x y m ↔ lcmInterval x k ∣ lcmInterval y k := by
    have hp : 0 < high x y m := by
      rw [RayFamily.single]
      exact Nat.mul_pos (defect_pos _ _ _)
        (prod_pos fun z hz => Packets.packet_pos _ _ _ (mem_sdiff.mp hz).1)
    rw [← MirrorCost.one hp,show MirrorCost.debt (high y x m.swap) (high x y m) = defect x y k from
      single y x m.swap]
    exact MirrorCost.one (lcmInterval_pos y k)
  exact ⟨fun h => Nat.dvd_antisymm (hg.mp h.symm.dvd) (hf.mp h.dvd),
    fun h => Nat.dvd_antisymm (hf.mpr h.symm.dvd) (hg.mpr h.dvd)⟩

end Erdos677.RayBalance
