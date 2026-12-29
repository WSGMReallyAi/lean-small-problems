module

public import LeanSmallProblems.Erdos677.QuotaWindow

/-!
# 每个窗口要选一个因子，合计整除自动成为取等
-/

@[expose] public section
namespace Erdos677.QuotaChoice
open Finset QuotaWindow SpectrumMirror

variable {k d A q : ℕ} {P : ℕ → Prop}

def allowed (k d A : ℕ) (P : ℕ → Prop) (i a : ℕ) :=
  a ∣ block d k i ∧ ∃ x, (P x ∧ small k d x ∧ A ≤ mass k x ∧ mass k x < 2 * A) ∧ a ∣ x + i

def covers (k d A : ℕ) (P : ℕ → Prop) :=
  ∃ a : ℕ → ℕ, (∀ i ∈ Ioc 0 k, allowed k d A P i (a i)) ∧ A ∣ volume k a

theorem saturate (hk : 0 < k) (h : covers k d A P) :
    ∃ x, P x ∧ small k d x ∧ mass k x = A ∧ ∀ i ∈ Ioc 0 k, x + i ∣ block d k i := by
  obtain ⟨a,ha,hd⟩ := h
  let B := fun x => P x ∧ small k d x ∧ A ≤ mass k x ∧ mass k x < 2 * A
  have hs : (Ioc 0 k).Nonempty := ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
  have hp (i) (hi : i ∈ Ioc 0 k) (x) (_ : B x) : 0 < x + i := by
    have := mem_Ioc.mp hi
    omega
  have hm (i) (_ : i ∈ Ioc 0 k) : StrictMonoOn (fun x => x + i) {x | B x} :=
    fun _ _ _ _ hxy => Nat.add_lt_add_right hxy _
  have ht (i) (hi : i ∈ Ioc 0 k) : ∃ x, B x ∧ a i ∣ x + i := (ha i hi).2
  choose! f hf hv using ht
  obtain ⟨x,hx,he,hu⟩ := QuotaMix.force (P := B) (v := fun i x => x + i) (r := 1)
    (A := A) hs hp hm (fun _ hb => ⟨by rw [one_mul]; exact hb.2.2.1,hb.2.2.2⟩)
    f hf (hd.trans (prod_dvd_prod_of_dvd _ _ hv))
  rw [one_mul] at he
  have hh (i) (hi : i ∈ Ioc 0 k) : a i ∣ x + i := hu i hi ▸ hv i hi
  have hu' : volume k a ∣ mass k x := prod_dvd_prod_of_dvd _ _ hh
  have he' : mass k x = volume k a := Nat.dvd_antisymm (he.dvd.trans hd) hu'
  refine ⟨x,hx.1,hx.2.1,he,fun i hi => ?_⟩
  rw [← same he' hh i hi]
  exact (ha i hi).1

theorem fixed (hk : 0 < k) (hd : k ≤ d) : covers k d A P ↔
    ∃ x, P x ∧ mass k x = A ∧ lcmInterval x k = lcmInterval (x + d) k := by
  constructor
  · intro h
    obtain ⟨x,hx,hs,he,hv⟩ := saturate hk h
    have hh : lcmInterval x k ∣ lcmInterval (x + d) k := by
      rw [← SpectrumBlock.convert]
      apply SpectrumBlock.all_dvd.mpr
      intro t ht ht'
      have hi : t - x ∈ Ioc 0 k := mem_Ioc.mpr ⟨by omega,by omega⟩
      have hu := (shift hd hi).mp (hv _ hi)
      rwa [Nat.add_sub_of_le (by omega : x ≤ t)] at hu
    exact ⟨x,hx,he,(Nat.eq_of_dvd_of_lt_two_mul (lcmInterval_pos _ _).ne' hh
      (QuotaWindow.small_iff.mp hs)).symm⟩
  rintro ⟨x,hx,rfl,he⟩
  have hs : small k d x := by
    rw [QuotaWindow.small_iff,he]
    have := lcmInterval_pos (x + d) k
    omega
  have hp : 0 < mass k x := prod_pos fun i hi => by have := mem_Ioc.mp hi; omega
  refine ⟨fun i => x + i,fun i hi => ⟨?_,x,⟨hx,hs,le_rfl,by omega⟩,dvd_rfl⟩,dvd_rfl⟩
  rw [shift hd hi,← he]
  have := mem_Ioc.mp hi
  exact dvd_lcmInterval (by omega) (by omega)

def poly (k : ℕ) (x : ZMod q) := ∏ i ∈ Ioc 0 k, (x + i)

theorem missing (hk : 2 ≤ k) (hq : 2 ≤ q) :
    ∃ z : ZMod q, z ≠ 0 ∧ ∀ x, poly k x ≠ z := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq⟩
  have hz (i : ℕ) (hi : i ∈ Ioc 0 k) : poly k (-(i : ZMod q)) = 0 :=
    prod_eq_zero hi (neg_add_cancel _)
  have h₁ := hz 1 (mem_Ioc.mpr ⟨by decide,by omega⟩)
  have h₂ := hz 2 (mem_Ioc.mpr ⟨by decide,hk⟩)
  by_contra! hn
  have hs : Function.Surjective (poly (q := q) k) := by
    intro z
    by_cases h : z = 0
    · exact ⟨_,h₁.trans h.symm⟩
    exact hn z h
  have he := neg_injective (Finite.injective_iff_surjective.mpr hs (h₁.trans h₂.symm))
  have hh : (1 : ZMod q) = 1 + 1 := by simpa [one_add_one_eq_two] using he
  exact one_ne_zero (add_left_cancel (hh.symm.trans (add_zero _).symm))

theorem exclude (hk : 0 < k) (h : ∀ x : ZMod q, poly k x ≠ (A : ZMod q)) :
    ¬ covers k d A P := by
  intro hc
  obtain ⟨x,_,_,he,_⟩ := saturate hk hc
  apply h x
  rw [← he,mass,Nat.cast_prod]
  simp only [poly,Nat.cast_add]

end Erdos677.QuotaChoice
