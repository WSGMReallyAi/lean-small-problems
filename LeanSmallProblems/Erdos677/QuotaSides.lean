module

public import LeanSmallProblems.Erdos677.QuotaMix
public import LeanSmallProblems.Erdos677.Literature

/-!
# 两侧独立选取各项，只共享一个整数

同侧只固定乘积损耗，允许相位不同。整除只检查各自的混合乘积。
-/

@[expose] public section
namespace Erdos677.QuotaSides
open Finset Period

def eligible (k r G e : ℕ) (P : ℕ → Prop) (x : ℕ) :=
  P x ∧ loss x k = e ∧ r * (e * G) ≤ prodI x k ∧ prodI x k < (r + 1) * (e * G)

def possible (k r G : ℕ) (P : ℕ → Prop) :=
  ∃ (e : ℕ) (f : ℕ → ℕ), (∀ i ∈ Ioc 0 k, eligible k r G e P (f i)) ∧
    e * G ∣ ∏ i ∈ Ioc 0 k, (f i + i)

variable {k r G e : ℕ} {P T : ℕ → Prop}

theorem force (hk : 0 < k) (f : ℕ → ℕ)
    (hf : ∀ i ∈ Ioc 0 k, eligible k r G e P (f i))
    (hd : e * G ∣ ∏ i ∈ Ioc 0 k, (f i + i)) :
    ∃ x, P x ∧ lcmInterval x k = r * G ∧ ∀ i ∈ Ioc 0 k, f i = x := by
  let B := eligible k r G e P
  have hs : (Ioc 0 k).Nonempty := ⟨k,mem_Ioc.mpr ⟨hk,le_rfl⟩⟩
  have hp (i) (hi : i ∈ Ioc 0 k) (x) (_ : B x) : 0 < x + i := by
    have := mem_Ioc.mp hi
    omega
  have hm (i) (_ : i ∈ Ioc 0 k) : StrictMonoOn (fun x => x + i) {x | B x} :=
    fun _ _ _ _ hxy => Nat.add_lt_add_right hxy _
  have hb (x) (hx : B x) : r * (e * G) ≤ (∏ i ∈ Ioc 0 k, (x + i)) ∧
      (∏ i ∈ Ioc 0 k, (x + i)) < (r + 1) * (e * G) := by
    rw [Literature.consecutive]
    exact hx.2.2
  obtain ⟨x,hx,he,ha⟩ := QuotaMix.force (P := B) (v := fun i x => x + i)
    hs hp hm hb f hf hd
  rw [Literature.consecutive,← Period.recover,← hx.2.1,mul_left_comm r] at he
  exact ⟨x,hx.1,Nat.eq_of_mul_eq_mul_left (loss_pos _ _) he,ha⟩

theorem criterion (hk : 0 < k) :
    possible k r G P ↔ ∃ x, P x ∧ lcmInterval x k = r * G := by
  constructor
  · rintro ⟨e,f,hf,hd⟩
    obtain ⟨x,hx,he,_⟩ := force hk f hf hd
    exact ⟨x,hx,he⟩
  rintro ⟨x,hx,he⟩
  have hw : prodI x k = r * (loss x k * G) := by
    rw [← Period.recover,he,mul_left_comm]
  have hg : 0 < G := Nat.pos_of_mul_pos_left (he ▸ lcmInterval_pos x k : 0 < r * G)
  refine ⟨loss x k,fun _ => x,fun i hi => ⟨hx,rfl,hw.ge,?_⟩,?_⟩
  · rw [hw]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos (loss_pos _ _) hg)
  rw [Literature.consecutive,hw]
  exact dvd_mul_left _ _

theorem separate (hk : 0 < k) (P T : ℕ → Prop) :
    (∃ G, possible k 1 G P ∧ possible k 1 G T) ↔
      ∃ x y, P x ∧ T y ∧ lcmInterval x k = lcmInterval y k := by
  simp only [criterion hk,one_mul]
  constructor
  · rintro ⟨G,⟨x,hx,he⟩,y,hy,ht⟩
    exact ⟨x,y,hx,hy,he.trans ht.symm⟩
  rintro ⟨x,y,hx,hy,he⟩
  exact ⟨_,⟨x,hx,he⟩,y,hy,rfl⟩

theorem original (hk : 0 < k) :
    (∃ x y, x + k ≤ y ∧ lcmInterval x k = lcmInterval y k) ↔
    ∃ b G, possible k 1 G (fun x => x + k ≤ b) ∧ possible k 1 G (fun y => b ≤ y) := by
  simp only [separate hk]
  constructor
  · rintro ⟨x,y,h,h'⟩
    exact ⟨y,x,y,h,le_rfl,h'⟩
  rintro ⟨b,x,y,hx,hy,h⟩
  exact ⟨x,y,hx.trans hy,h⟩

end Erdos677.QuotaSides
