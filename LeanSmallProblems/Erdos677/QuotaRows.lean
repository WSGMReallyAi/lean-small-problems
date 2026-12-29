module

public import LeanSmallProblems.Erdos677.QuotaAxis

/-!
# 任意长度、间距和起点范围的逐行拼接
-/

@[expose] public section
namespace Erdos677.QuotaRows
open Packets (grid packet)
open Finset QuotaGap QuotaRow QuotaStrong QuotaOriginal QuotaAxis

variable {k r d l G : ℕ} {u : Cell → ℕ} {P : ℕ → Prop}

def band (k r G x : ℕ) := r * G ≤ lcmInterval x k ∧ lcmInterval x k < (r + 1) * G

lemma scale {x : ℕ} (h : band k r (target k u) x) :
    r * (∏ i ∈ Ioc 0 k, need k u i) ≤ (∏ i ∈ Ioc 0 k, value k i x) ∧
      (∏ i ∈ Ioc 0 k, value k i x) < (r + 1) * (∏ i ∈ Ioc 0 k, need k u i) := by
  have hl := Nat.lcmUpto_pos k
  rw [band,← product,← total,mul_left_comm r,mul_left_comm (r + 1)] at h
  exact ⟨Nat.le_of_mul_le_mul_left h.1 hl,Nat.lt_of_mul_lt_mul_left h.2⟩

theorem glue (hk : 0 < k) (hu : (grid k : Set Cell).Pairwise fun i j => (u i).Coprime (u j))
    (h : ∀ i ∈ Ioc 0 k, ∃ x, P x ∧ band k r (target k u) x ∧ check k d l u (row k i) x) :
    ∃ x, P x ∧ lcmInterval x k = r * target k u ∧ check k d l u (grid k) x := by
  let B := fun x => P x ∧ band k r (target k u) x ∧ Nat.lcmUpto k ∣ x + l
  have hi : k ∈ Ioc 0 k := mem_Ioc.mpr ⟨hk,le_rfl⟩
  have hm (i) (_ : i ∈ Ioc 0 k) : StrictMonoOn (value k i) {x | B x} :=
    fun _ hx _ hy hxy => grow hx.2.2 hy.2.2 hxy i
  have ht (i) (hi : i ∈ Ioc 0 k) : ∃ x, B x ∧ check k d l u (row k i) x := by
    obtain ⟨x,hx,hb,hc⟩ := h i hi
    exact ⟨x,⟨hx,hb,hc.1⟩,hc⟩
  obtain ⟨x,hx,he,ha⟩ := QuotaMix.gather (P := B) ⟨k,hi⟩
    (fun _ hi x _ => positive hi x) hm (fun _ hb => scale hb.2.1)
    (fun i => check k d l u (row k i)) (fun _ hi _ => single hu hi) ht
  refine ⟨x,hx.1,?_,hx.2.2,fun z hz => ?_⟩
  · rw [← total,he,← product,mul_left_comm]
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  exact (ha z.1 hz₁).2 z (mem_product.mpr ⟨mem_singleton_self _,hz₂⟩)

def localTest (k d l : ℕ) (u : Cell → ℕ) (P : ℕ → Prop) (S : Finset Cell) :=
  ∃ x, (P x ∧ cap k (target k u) (x + d)) ∧
    band k 1 (target k u) x ∧ check k d l u S x

theorem recover (hk : 0 < k) (hu : (grid k : Set Cell).Pairwise fun i j => (u i).Coprime (u j))
    (h : ∀ i ∈ Ioc 0 k, localTest k d l u P (row k i)) :
    ∃ x, P x ∧ check k d l u (grid k) x ∧
      lcmInterval x k = target k u ∧ lcmInterval (x + d) k = target k u := by
  obtain ⟨x,⟨hx,hc⟩,he,ha⟩ := glue hk hu (P := fun x => P x ∧ cap k (target k u) (x + d))
    (r := 1) (l := l) (d := d) h
  rw [one_mul] at he
  have hd := (Nat.dvd_gcd_iff.mp (total_dvd ha)).2
  exact ⟨x,hx,ha,he,Nat.eq_of_dvd_of_lt_two_mul (lcmInterval_pos _ _).ne' hd (cap_iff.mp hc)⟩

theorem criterion (hk : 0 < k) (d l : ℕ) (P : ℕ → Prop) :
    (∃ x, P x ∧ Nat.lcmUpto k ∣ x + l ∧ lcmInterval x k = lcmInterval (x + d) k) ↔
    ∃ u : Cell → ℕ, ((grid k : Set Cell).Pairwise fun i j => (u i).Coprime (u j)) ∧
      ∀ i ∈ Ioc 0 k, localTest k d l u P (row k i) := by
  constructor
  · rintro ⟨x,hx,hl,he⟩
    have ht : target k (packet x (x + d) k) = lcmInterval (x + d) k := by
      change Nat.lcmUpto k * Overlap.mass x (x + d) k (grid k) = _
      rw [Signal.full_mass,he,Nat.gcd_self]
    refine ⟨packet x (x + d) k,fun _ hz _ hw h => Packets.coprime _ _ le_rfl hz hw h,
      fun i hi => ⟨x,⟨hx,?_⟩,?_,hl,fun _ _ => dvd_rfl⟩⟩
    · rw [cap_iff,ht]
      have := lcmInterval_pos (x + d) k
      omega
    rw [band,ht,he,one_mul]
    have := lcmInterval_pos (x + d) k
    omega
  rintro ⟨u,hu,h⟩
  obtain ⟨x,hx,ha,h₁,h₂⟩ := recover hk hu h
  exact ⟨x,hx,ha.1,h₁.trans h₂.symm⟩

end Erdos677.QuotaRows
