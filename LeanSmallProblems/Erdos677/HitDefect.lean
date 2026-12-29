module

public import LeanSmallProblems.Erdos677.HitCount
public import LeanSmallProblems.Erdos677.MirrorTotal
public import LeanSmallProblems.Erdos677.JetDefect

/-!
# 局部缺额与两向共线

只考虑已经在对侧出现的大素数幂。其他素数幂可以完全未匹配。
早段靠跨度，晚段靠约分后的分母。两者共用同一个行列式。
-/

@[expose] public section
namespace Erdos677.HitDefect
open Finset HitSlope

variable {x y k A B C m n l D H Q w : ℕ}

def shared (y k Q A : ℕ) : Prop := ∃ q, block A q ∧ Q ≤ q ∧ q ∣ lcmInterval y k

lemma share (ha : shared y k Q A) :
    ∃ q m, m ∈ Ioc y (y + k) ∧ q ∣ A ∧ q ∣ m ∧ Q ≤ q := by
  obtain ⟨q,⟨hd,p,e,hp,he,rfl⟩,hq,h⟩ := ha
  obtain ⟨m,hm,ht⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he h
  exact ⟨_,m,hm,hd,ht,hq⟩

theorem joint (ht : (k - 1) * (x + k + (y + k)) < Q * Q)
    (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc x (x + k)) (hc : C ∈ Ioc x (x + k))
    (ha' : shared y k Q A) (hb' : shared y k Q B) (hc' : shared y k Q C) :
    ∃ m n l, m ∈ Ioc y (y + k) ∧ n ∈ Ioc y (y + k) ∧ l ∈ Ioc y (y + k) ∧
      B * m = A * n ∧ C * m = A * l ∧ C * n = B * l := by
  obtain ⟨q,m,hm,hA,hq,hq'⟩ := share ha'
  obtain ⟨r,n,hn,hB,hr,hr'⟩ := share hb'
  obtain ⟨s,l,hl,hC,hs,hs'⟩ := share hc'
  exact ⟨m,n,l,hm,hn,hl,
    align ha hb hm hn hA hB hq hr (ht.trans_le (Nat.mul_le_mul hq' hr')),
    align ha hc hm hl hA hC hq hs (ht.trans_le (Nat.mul_le_mul hq' hs')),
    align hb hc hn hl hB hC hr hs (ht.trans_le (Nat.mul_le_mul hr' hs'))⟩

/-- 晚段映到早段时，分母必须同时整除位置 C 和距离 B-A。 -/
theorem reverse (hy : y + k ≤ x) (ht : (k - 1) * (x + k + (y + k)) < Q * Q)
    (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc x (x + k)) (hc : C ∈ Ioc x (x + k))
    (ha' : shared y k Q A) (hb' : shared y k Q B) (hc' : shared y k Q C) :
    ¬ C.Coprime (B - A) := by
  obtain ⟨_,_,l,_,_,hl,_,h₁,h₂⟩ := joint ht ha hb hc ha' hb' hc'
  intro h
  have hd : C ∣ (B - A) * l := by
    rw [Nat.sub_mul, ← h₂, ← h₁]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  rw [mem_Ioc] at hc hl
  have := Nat.le_of_dvd (by omega : 0 < l) (h.dvd_of_dvd_mul_left hd)
  omega

/-- 两翼宽 w。若第一翼能留下相距至多 D 的两个位置，则第二翼必须全失。 -/
theorem wings (hy : x + k ≤ y) (ht : (k - 1) * (x + k + (y + k)) < Q * Q)
    (hw : 2 * (D + 1) * w ≤ k) (ha : A ∈ Ioc x (x + w)) (hb : B ∈ Ioc x (x + w))
    (hab : A < B) (hd : B - A ≤ D) (ha' : shared y k Q A) (hb' : shared y k Q B)
    (hc : C ∈ Ioc (x + k - w) (x + k)) : ¬shared y k Q C := by
  intro hc'
  have hw' : 2 * w ≤ k :=
    (Nat.mul_le_mul_right w (by omega : 2 ≤ 2 * (D + 1))).trans hw
  rw [mem_Ioc] at ha hb hc
  obtain ⟨m,n,l,hm,_,hl,h₁,h₂,_⟩ := joint (A := A) (B := B) (C := C) ht
    (mem_Ioc.mpr ⟨by omega,by omega⟩) (mem_Ioc.mpr ⟨by omega,by omega⟩)
    (mem_Ioc.mpr ⟨by omega,by omega⟩) ha' hb' hc'
  rw [mem_Ioc] at hm hl
  have he := span (by omega : 0 < A) hab (by omega : A < m) h₁ h₂
    (by omega : l ≤ m + (k - 1))
  have hp : 2 * (B - A + 1) * w ≤ k :=
    (Nat.mul_le_mul_right w (by omega : 2 * (B - A + 1) ≤ 2 * (D + 1))).trans hw
  have hq : k ≤ C - A + 2 * w := by omega
  have : k ≤ k - 1 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B - A)
    nlinarith only [Nat.mul_le_mul_left (B - A + 1) hq, he, hp]
  omega


open MirrorCost JetDefect

def marked (Q A : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ Q ≤ p ∧ p ∣ A

open Classical in
noncomputable def lost (x y k Q : ℕ) :=
  (Icc 1 k).filter fun i => marked Q (x + i) ∧ ¬shared y k Q (x + i)

lemma debt_pos (h : 0 < A) (B : ℕ) : 0 < debt A B :=
  Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left A B)) (Nat.gcd_pos_of_pos_left B h)

/-- 这里用素数本身。若只缺一个素数幂的最高层，代价可能只有一个素数。 -/
lemma single (ha : 0 < A) (hm : marked Q A) (hn : ¬shared y k Q A) :
    Q ≤ debt A (lcmInterval y k) := by
  obtain ⟨p,hp,hq,hpA⟩ := hm
  have hc : ¬p ∣ lcmInterval y k :=
    fun hd => hn ⟨p,⟨hpA,p,1,hp,by omega,(pow_one _).symm⟩,hq,hd⟩
  have hv := (MirrorCost.iff_mul (x := A) (lcmInterval_pos y k)).mp
    (dvd_refl (debt A (lcmInterval y k)))
  exact hq.trans (Nat.le_of_dvd (debt_pos ha _) ((hp.dvd_mul.mp (hpA.trans hv)).resolve_left hc))

theorem price (x y k Q : ℕ) : Q ^ (lost x y k Q).card ≤ defect x y k := by
  classical
  change _ ≤ debt (lcmInterval x k) (lcmInterval y k)
  rw [← MirrorTotal.directed, ← prod_const, lost, prod_filter]
  apply prod_le_prod
  intro i hi
  have hi' := mem_Icc.mp hi
  split
  · next h => exact single (by omega) h.1 h.2
  · exact debt_pos (by omega) _

theorem exchange (hk : 0 < k) (hy : x + k ≤ y) :
    defect x y k ≤ Nat.lcmUpto k * defect y x k := by
  obtain ⟨a,b,ha,_,_,hb,he⟩ := scaled_ratio y x hk
  have hp : 0 < prodI x k := lt_of_lt_of_le (by positivity) (pow_le_prodI x k)
  have hh : defect x y k * prodI x k ≤ defect y x k * b * prodI x k := by
    rw [← he]
    apply Nat.mul_le_mul (by simpa using Nat.mul_le_mul_left (defect x y k) ha)
    exact prodI_mono (by omega) k
  have hd := Nat.le_of_mul_le_mul_right hh hp
  rw [Nat.mul_comm (defect y x k) b] at hd
  exact hd.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.lcmUpto_pos _) hb))

end Erdos677.HitDefect
