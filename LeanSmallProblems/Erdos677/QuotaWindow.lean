module

public import LeanSmallProblems.Erdos677.QuotaMix
public import LeanSmallProblems.Erdos677.SpectrumMirror

/-!
# 从距离窗口选一列因子，不需要预先固定低层相位
-/

@[expose] public section
namespace Erdos677.QuotaWindow
open Finset SpectrumMirror

variable {k d i x : ℕ} {a : ℕ → ℕ}

def mass (k x : ℕ) := ∏ i ∈ Ioc 0 k, (x + i)

def volume (k : ℕ) (a : ℕ → ℕ) := ∏ i ∈ Ioc 0 k, a i

lemma shift (hd : k ≤ d) (hi : i ∈ Ioc 0 k) :
    x + i ∣ block d k i ↔ x + i ∣ lcmInterval (x + d) k := by
  have := mem_Ioc.mp hi
  rw [← SpectrumBlock.convert,forward (by omega : x + i < x + d + 1),
    show x + d + 1 - (x + i) = d + 1 - i by omega,
    show x + d + k - (x + i) = d + k - i by omega]
  rfl

lemma same (h : mass k x = volume k a) (hd : ∀ i ∈ Ioc 0 k, a i ∣ x + i) :
    ∀ i ∈ Ioc 0 k, a i = x + i := by
  have hp (i) (hi : i ∈ Ioc 0 k) : 0 < x + i := by have := mem_Ioc.mp hi; omega
  have ha (i) (hi : i ∈ Ioc 0 k) := Nat.pos_of_dvd_of_pos (hd i hi) (hp i hi)
  have hl (i) (hi : i ∈ Ioc 0 k) := Nat.le_of_dvd (hp i hi) (hd i hi)
  intro i hi
  by_contra he
  exact (prod_lt_prod₀ ha hl ⟨i,hi,lt_of_le_of_ne (hl i hi) he⟩).ne h.symm

theorem gather (hk : 0 < k) {P : ℕ → Prop}
    (h : ∀ i ∈ Ioc 0 k, ∃ x, (P x ∧ volume k a ≤ mass k x ∧ mass k x < 2 * volume k a) ∧
      a i ∣ x + i) : ∃ x, P x ∧ ∀ i ∈ Ioc 0 k, a i = x + i := by
  let B := fun x => P x ∧ volume k a ≤ mass k x ∧ mass k x < 2 * volume k a
  have hs : (Ioc 0 k).Nonempty := ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
  have hp (i) (hi : i ∈ Ioc 0 k) (x) (_ : B x) : 0 < x + i := by
    have := mem_Ioc.mp hi
    omega
  have hm (i) (_ : i ∈ Ioc 0 k) : StrictMonoOn (fun x => x + i) {x | B x} :=
    fun _ _ _ _ hxy => Nat.add_lt_add_right hxy _
  obtain ⟨x,hx,he,ha⟩ := QuotaMix.gather (P := B) (v := fun i x => x + i) (r := 1)
    (a := a) hs hp hm (fun x hb => ⟨by rw [one_mul]; exact hb.2.1,hb.2.2⟩)
    (fun i x => a i ∣ x + i) (fun _ _ _ hu => hu) h
  rw [one_mul] at he
  exact ⟨x,hx.1,same he ha⟩

def small (k d x : ℕ) :=
  Period.loss x k * prodI (x + d) k < 2 * (Period.loss (x + d) k * prodI x k)

lemma small_iff : small k d x ↔ lcmInterval (x + d) k < 2 * lcmInterval x k := by
  rw [small,← Period.recover,← Period.recover,← mul_assoc,← mul_assoc (Period.loss (x + d) k),
    mul_comm (Period.loss (x + d) k),mul_left_comm 2,
    mul_lt_mul_iff_right₀ (Nat.mul_pos (Period.loss_pos _ _) (Period.loss_pos _ _))]

theorem criterion (hk : 0 < k) (hd : k ≤ d) (P : ℕ → Prop) :
    (∃ x, P x ∧ lcmInterval x k = lcmInterval (x + d) k) ↔
    ∃ a : ℕ → ℕ, ∀ i ∈ Ioc 0 k, a i ∣ block d k i ∧
      ∃ x, ((P x ∧ small k d x) ∧ volume k a ≤ mass k x ∧ mass k x < 2 * volume k a) ∧
        a i ∣ x + i := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hs : small k d x := by
      rw [small_iff,he]
      have := lcmInterval_pos (x + d) k
      omega
    have hp : 0 < mass k x := prod_pos fun i hi => by have := mem_Ioc.mp hi; omega
    refine ⟨fun i => x + i,fun i hi => ⟨?_,x,⟨⟨hx,hs⟩,le_rfl,?_⟩,dvd_rfl⟩⟩
    · rw [shift hd hi,← he]
      have := mem_Ioc.mp hi
      exact dvd_lcmInterval (by omega) (by omega)
    change mass k x < 2 * mass k x
    omega
  rintro ⟨a,ha⟩
  obtain ⟨x,⟨hx,hs⟩,he⟩ := gather (a := a) (P := fun x => P x ∧ small k d x)
    hk (fun i hi => (ha i hi).2)
  have hv : lcmInterval x k ∣ lcmInterval (x + d) k := by
    rw [← SpectrumBlock.convert]
    apply SpectrumBlock.all_dvd.mpr
    intro t ht ht'
    have hi : t - x ∈ Ioc 0 k := mem_Ioc.mpr ⟨by omega,by omega⟩
    have hu := (ha _ hi).1
    rw [he _ hi,shift hd hi,Nat.add_sub_of_le (by omega : x ≤ t)] at hu
    exact hu
  exact ⟨x,hx,(Nat.eq_of_dvd_of_lt_two_mul (lcmInterval_pos _ _).ne' hv (small_iff.mp hs)).symm⟩

end Erdos677.QuotaWindow
