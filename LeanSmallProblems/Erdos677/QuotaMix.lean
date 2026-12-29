module

public import LeanSmallProblems.Erdos677.QuotaOriginal

/-!
# 分别选取各坐标的参数，乘积若夹在相邻倍数间，所有参数必相同
-/

@[expose] public section
namespace Erdos677.QuotaMix
open Finset

variable {ι α : Type*} [LinearOrder α] {S : Finset ι}
  {v : ι → α → ℕ} {a : ι → ℕ} {P : α → Prop} {r : ℕ}

lemma between {A t : ℕ} (h₁ : r * A ≤ t) (h₂ : t < (r + 1) * A) (hd : A ∣ t) :
    t = r * A := by
  obtain ⟨b,rfl⟩ := hd
  rw [mul_comm A] at h₁ h₂ ⊢
  have hb := Nat.lt_of_mul_lt_mul_right h₂
  exact le_antisymm (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hb)) h₁

theorem force {A : ℕ} (hs : S.Nonempty) (hp : ∀ i ∈ S, ∀ x, P x → 0 < v i x)
    (hm : ∀ i ∈ S, StrictMonoOn (v i) {x | P x})
    (hb : ∀ x, P x → r * A ≤ (∏ i ∈ S, v i x) ∧
      (∏ i ∈ S, v i x) < (r + 1) * A)
    (f : ι → α) (hf : ∀ i ∈ S, P (f i)) (hd : A ∣ ∏ i ∈ S, v i (f i)) :
    ∃ x, P x ∧ (∏ i ∈ S, v i x) = r * A ∧ ∀ i ∈ S, f i = x := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image S f hs
  obtain ⟨k,hk,hmax⟩ := exists_max_image S f hs
  have hlo (i) (hi : i ∈ S) : v i (f j) ≤ v i (f i) :=
    (hm i hi).monotoneOn (hf j hj) (hf i hi) (hmin i hi)
  have hhi (i) (hi : i ∈ S) : v i (f i) ≤ v i (f k) :=
    (hm i hi).monotoneOn (hf i hi) (hf k hk) (hmax i hi)
  have hu := (hb _ (hf j hj)).1
  have he := between (hu.trans (prod_le_prod hlo))
    ((prod_le_prod hhi).trans_lt (hb _ (hf k hk)).2) hd
  have ha := le_antisymm ((prod_le_prod hlo).trans he.le) hu
  refine ⟨f j,hf j hj,ha,fun i hi => ?_⟩
  by_contra h
  have hw := (hm i hi) (hf j hj) (hf i hi) (lt_of_le_of_ne (hmin i hi) (Ne.symm h))
  exact (prod_lt_prod₀ (fun i hi => hp i hi _ (hf j hj)) hlo ⟨i,hi,hw⟩).ne (ha.trans he.symm)

theorem agree (hs : S.Nonempty) (hp : ∀ i ∈ S, ∀ x, P x → 0 < v i x)
    (hm : ∀ i ∈ S, StrictMonoOn (v i) {x | P x})
    (hb : ∀ x, P x → r * (∏ i ∈ S, a i) ≤ (∏ i ∈ S, v i x) ∧
      (∏ i ∈ S, v i x) < (r + 1) * (∏ i ∈ S, a i))
    (f : ι → α) (hf : ∀ i ∈ S, P (f i)) (hd : ∀ i ∈ S, a i ∣ v i (f i)) :
    ∃ x, P x ∧ (∏ i ∈ S, v i x) = r * (∏ i ∈ S, a i) ∧ ∀ i ∈ S, f i = x := by
  exact force hs hp hm hb f hf (prod_dvd_prod_of_dvd _ _ hd)

theorem gather (hs : S.Nonempty) (hp : ∀ i ∈ S, ∀ x, P x → 0 < v i x)
    (hm : ∀ i ∈ S, StrictMonoOn (v i) {x | P x})
    (hb : ∀ x, P x → r * (∏ i ∈ S, a i) ≤ (∏ i ∈ S, v i x) ∧
      (∏ i ∈ S, v i x) < (r + 1) * (∏ i ∈ S, a i))
    (test : ι → α → Prop) (hd : ∀ i ∈ S, ∀ x, test i x → a i ∣ v i x)
    (ht : ∀ i ∈ S, ∃ x, P x ∧ test i x) :
    ∃ x, P x ∧ (∏ i ∈ S, v i x) = r * (∏ i ∈ S, a i) ∧ ∀ i ∈ S, test i x := by
  obtain ⟨i,hi⟩ := hs
  have : Nonempty α := ⟨(ht i hi).choose⟩
  choose! f hf he using ht
  obtain ⟨x,hx,hx',ha⟩ := agree ⟨i,hi⟩ hp hm hb f hf (fun j hj => hd j hj _ (he j hj))
  exact ⟨x,hx,hx',fun j hj => ha j hj ▸ he j hj⟩

end Erdos677.QuotaMix
