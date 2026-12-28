module

public import LeanSmallProblems.Erdos677.StopTrace
public import LeanSmallProblems.Erdos677.StopSupport

/-!
# 同一个重叠区间对的每份有限记录都有分离的实现

初始记录的间距为一。实现记录的区间可以同时在任意高度以上，间距任意大，
真实最小公倍数不等。结论只针对文中指定的联合检验。
-/

@[expose] public section
namespace Erdos677.StopCoherent
open Finset Period Packets RoughGrid EscapeTerminal SymbolRay SymbolRepeat SymbolInflate
  SymbolKeep SymbolWitness SymbolDense StopSlice StopTrace
variable {m n u k p Q q H : ℕ}

lemma free (m n k : ℕ) : Free m n k (m + k + 3) 1 := by
  rintro ⟨i,j⟩ hz
  simp only [grid,mem_product,mem_Ioc] at hz
  simp only [weight,det,Int.natAbs_pos,sub_ne_zero,Nat.cast_one,one_mul]
  norm_cast
  have := Nat.le_mul_of_pos_right (m + k + 3) (show 0 < n + j by omega)
  omega

lemma inside {d : ℕ} (hh : m + k < 2 * d) : lcmInterval m k ∣ cap d := by
  apply Finset.lcm_dvd
  intro x hx
  have := mem_Ioc.mp hx
  exact Cross.upto (by simp only [id]; omega) (by simp only [id]; omega)

lemma wide (hk : 2 ≤ k) (hm : n + k ≤ m) (hw : m + k < 2 * (m - n))
    (ha : Pass m n k p Q) (hd : q ∣ Q) : Check m n k q := by
  obtain ⟨_,_,_,_,hh,hs,hr,hc,hx⟩ := ha
  exact weaken hd ⟨hk,hm,inside hw,inside (by omega),hh,hs,hr,hc,hx⟩

lemma full (hb : Large m n k H (grid k)) : StopSupport.dense m n k H :=
  fun z hz => (hb z hz).trans_le
    (Nat.le_of_dvd (packet_pos m n k hz) (divide k (packet_pos m n k hz)))

def Seed (u k p : ℕ) :=
  p.Prime ∧ p < k ∧ k < 2*p ∧ u + 1+k = 2*p ∧
  lcmInterval (u + 1) k = lcmInterval u k ∧
  coef u (u + 1) k < coef (u + 1) u k ∧ p ∣ coef (u + 1) u k

lemma initial (hk : 4 ≤ k) (hu : Seed u k p) (hq : 0 < Q) :
    ∃ m n, n + k ≤ m ∧ Pass m n k p Q ∧ Same (u + 1) u m n k Q := by
  obtain ⟨hp,hl,hb,_,he,hc,hd⟩ := hu
  let s := (u + 1)+k+3
  let e := SymbolRay.period (u + 1) u k s 1 (modulus (u + 1) u k Q)
  let T := e*k
  have hT : k ≤ T := Nat.le_mul_of_pos_left _ (SymbolRay.positive
    (free _ _ _) (positive_mod _ _ _ hq))
  have hx := Nat.mul_le_mul_right T (show 2 ≤ s by unfold s; omega)
  have hr := retain (by omega : 2 ≤ k) (show e ∣ T from dvd_mul_right _ _)
  exact ⟨_,_,by omega,transport (by omega) (by omega) he hp hl hb hd hc hr,of_repeat hr⟩

lemma steps_dvd {s t M T i : ℕ} (hd : stride m n k s t M ∣ T) (hi : i ∈ Ioc 0 k) :
    m + i ∣ m + s * T + i ∧ n + i ∣ n + t * T + i := by
  have div (a : ℕ) : a + i ∣ prodI a k :=
    (dvd_mul_right _ _).trans (CrossCenter.remove a hi).symm.dvd
  have hx := (dvd_mul_left _ M).trans (base hd)
  rw [add_right_comm m, add_right_comm n]
  exact ⟨dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ((dvd_mul_of_dvd_left (div m) _).trans hx) _),
    dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ((dvd_mul_of_dvd_right (div n) _).trans hx) _)⟩

lemma separate_dvd (hk : 2 ≤ k) (hq : 0 < Q) (hm : n + k ≤ m) (ha : Pass m n k p Q)
    (hv : Same (u + 1) u m n k Q) (hb : Large m n k H (grid k)) (N : ℕ) :
    ∃ x y, N < y ∧ N < x - y ∧ y+k ≤ x ∧ x+k < 2 * (x - y) ∧ Pass x y k p Q ∧
      Same (u + 1) u x y k Q ∧ Large x y k H (grid k) ∧
      lcmInterval x k ≠ lcmInterval y k ∧
      ∀ i ∈ Ioc 0 k, m+i ∣ x+i ∧ n+i ∣ y+i := by
  let s := m + k + 3
  let M := boost m n k Q
  let f := stride m n k s 1 M
  let e := SymbolRay.period m n k s 1 M
  let B := Nat.lcmUpto k * Height.rows m n k 1
  let T := f * e * (N + n + B + 1)
  have hd : stride m n k s 1 M ∣ T := (dvd_mul_right _ e).trans (dvd_mul_right _ _)
  have he : SymbolRay.period m n k s 1 M ∣ T := (dvd_mul_left _ f).trans (dvd_mul_right _ _)
  have hp : 0 < M := Nat.mul_pos (by decide) (positive_mod _ _ _ hq)
  have ht : N + n + B + 1 ≤ T := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (SymbolInflate.positive _ _ _ _ _ hp) (SymbolRay.positive (free m n k) hp))
  have hs : 3 ≤ s := by unfold s; omega
  have := Nat.mul_le_mul_right T hs
  refine ⟨m + s * T,n + 1 * T,by omega,by omega,by omega,by omega,keep hk hm ha hd,
    shift hv hd,?_,misses (by omega) (by omega) he (by unfold B at ht; omega),
    fun _ hi => steps_dvd hd hi⟩
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  exact (hb z hz).trans_le (more (basic ..) hd hi hj).1

lemma separate (hk : 2 ≤ k) (hq : 0 < Q) (hm : n + k ≤ m) (ha : Pass m n k p Q)
    (hv : Same (u + 1) u m n k Q) (hb : Large m n k H (grid k)) (N : ℕ) :
    ∃ x y, N < y ∧ N < x - y ∧ y+k ≤ x ∧ x+k < 2 * (x - y) ∧ Pass x y k p Q ∧
      Same (u + 1) u x y k Q ∧ Large x y k H (grid k) ∧
      lcmInterval x k ≠ lcmInterval y k := by
  obtain ⟨x,y,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := separate_dvd hk hq hm ha hv hb N
  exact ⟨x,y,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩

/-- 所有精度共用同一份种子，不能交换起点与精度的量词。 -/
theorem realize (hk : 4 ≤ k) (hu : Seed u k p) (hq : 0 < q) (N H : ℕ) :
    ∃ m n, N < n ∧ N < m - n ∧ Check m n k q ∧ Same (u + 1) u m n k q ∧
      lcmInterval m k ≡ lcmInterval u k [MOD q] ∧
      lcmInterval n k ≡ lcmInterval u k [MOD q] ∧
      StopSupport.dense m n k H ∧ Large m n k H (grid k) ∧
      lcmInterval m k ≠ lcmInterval n k := by
  let Q := loss (u + 1) k * loss u k * q
  have hd : q ∣ Q := dvd_mul_left _ _
  have he : 0 < Q := Nat.mul_pos (Nat.mul_pos (loss_pos ..) (loss_pos ..)) hq
  obtain ⟨a,b,hg,hs,ht⟩ := initial hk hu he
  obtain ⟨x,y,hg,hs,ht,hb⟩ := inflate (by omega) he hg hs ht H (Subset.refl (grid k))
  obtain ⟨m,n,hn,hd',hm,hw,ha,hv,hb,hne⟩ := separate (by omega) he hg hs ht hb N
  refine ⟨m,n,hn,hd',wide (by omega) hm hw ha hd,lower hd hv,?_,?_,full hb,hb,hne⟩
  · rw [← hu.2.2.2.2.1]
    exact lcm_read (by omega) hv.1 (Nat.mul_dvd_mul_right (dvd_mul_right _ _) q)
  exact lcm_read (by omega) hv.2.1 (Nat.mul_dvd_mul_right (dvd_mul_left _ _) q)

end Erdos677.StopCoherent
