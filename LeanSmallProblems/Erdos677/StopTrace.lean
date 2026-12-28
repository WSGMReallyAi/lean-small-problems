module

public import LeanSmallProblems.Erdos677.StopSlice
public import LeanSmallProblems.Erdos677.SymbolDense
public import LeanSmallProblems.Erdos677.ShiftShadow

/-!
# 一致的有限记录

把任意一次放大前后的信息联系起来。起点、各格和各项的大素数部分
保留同一份模记录，损耗及小素数部分完全不变。
-/

@[expose] public section
namespace Erdos677.StopTrace
open Finset Period Packets RoughGrid SymbolMargins SymbolRay SymbolTrace SymbolRepeat
  SymbolInflate SymbolKeep SymbolWitness SymbolDense

variable {m n u v x y k s t p T Q q H : ℕ}

def Same (u v m n k q : ℕ) :=
  Trace u m k q ∧ Trace v n k q ∧
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, Z m n k i j ≡ Z u v k i j [MOD q]

lemma trans (h : Trace u m k q) (h' : Trace m x k q) : Trace u x k q := by
  refine ⟨h'.1.trans h.1, fun i hi => ?_⟩
  exact ⟨(h'.2 i hi).1.trans (h.2 i hi).1, (h'.2 i hi).2.trans (h.2 i hi).2⟩

lemma origin (hk : 0 < k) (h : Trace u m k q) : m ≡ u [MOD q] := by
  have hi : 1 ∈ Ioc 0 k := mem_Ioc.mpr ⟨one_pos,hk⟩
  apply Nat.ModEq.add_right_cancel' 1
  rw [(entry m hi).1, (entry u hi).1, (h.2 _ hi).1]
  exact (h.2 _ hi).2.mul_left _

lemma lcm_read (hk : 0 < k) (h : Trace u m k Q) (hd : loss u k * q ∣ Q) :
    lcmInterval m k ≡ lcmInterval u k [MOD q] := by
  have ha := (ShiftShadow.translate (origin hk h) k).of_dvd hd
  rw [← recover, ← recover, h.1] at ha
  exact Nat.ModEq.mul_left_cancel' (loss_pos u k).ne' ha

lemma lower (hd : q ∣ Q) (h : Same u v m n k Q) : Same u v m n k q :=
  ⟨shrink hd h.1, shrink hd h.2.1, fun _ hi _ hj => (h.2.2 _ hi _ hj).of_dvd hd⟩

lemma of_repeat (h : Repeat u v m n k q) : Same u v m n k q := by
  refine ⟨h.1,h.2.1, fun i hi j hj => ?_⟩
  have he := h.2.2.1 (i,j) (mem_product.mpr ⟨hi,hj⟩)
  rw [Z, Z, packet, packet, he]

lemma shift (h : Same u v m n k q)
    (hd : stride m n k s t (boost m n k q) ∣ T) :
    Same u v (m + s*T) (n + t*T) k q := by
  have hq : q ∣ boost m n k q :=
    ((dvd_mul_right _ _).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
  have hl := basic m n k q
  have hx := record hl ((Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)).trans (base hd)) s
  have hy := record hl ((Nat.mul_dvd_mul_left _ (dvd_mul_left _ _)).trans (base hd)) t
  exact ⟨trans h.1 (shrink hq hx),trans h.2.1 (shrink hq hy),
    fun i hi j hj => ((more hl hd hi hj).2.of_dvd hq).trans (h.2.2 i hi j hj)⟩

/-- 每次只指定一个新格子，同时传递此前已确定的全部记录。 -/
theorem inflate (hk : 2 ≤ k) (hq : 0 < q) (hm : n + k ≤ m) (ha : Pass m n k p q)
    (hv : Same u v m n k q) (H : ℕ) {S : Finset (ℕ × ℕ)} (hS : S ⊆ grid k) :
    ∃ x y, y + k ≤ x ∧ Pass x y k p q ∧ Same u v x y k q ∧ Large x y k H S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨m,n,hm,ha,hv,by simp [Large]⟩
  | @insert z S _ ih =>
    obtain ⟨x,y,hg,hh,hu,hs⟩ := ih (Subset.trans (subset_insert ..) hS)
    obtain ⟨hi,hj⟩ := mem_product.mp (hS (mem_insert_self z S))
    let s := x + z.1
    let t := y + z.2
    have ht : t ≤ s := by have := mem_Ioc.mp hj; unfold t s; omega
    let M := boost x y k q
    let T := stride x y k s t M * (H+1)
    have hM : 0 < M := Nat.mul_pos (by decide) (positive_mod _ _ _ hq)
    have hd : stride x y k s t M ∣ T := dvd_mul_right _ _
    have hb : H < T := Nat.le_mul_of_pos_left _ (SymbolInflate.positive _ _ _ _ _ hM)
    have := Nat.mul_le_mul_right T ht
    refine ⟨x + s*T, y + t*T, by omega, keep hk hg hh hd, shift hu hd, ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · have hd' : M ∣ T := (dvd_mul_right _ _).trans (base hd)
      exact hb.trans (chosen (basic ..) hd' hi hj)
    obtain ⟨hi',hj'⟩ := mem_product.mp (hS (mem_insert_of_mem hw))
    exact (hs w hw).trans_le (more (basic ..) hd hi' hj').1

end Erdos677.StopTrace
