module

public import LeanSmallProblems.Erdos677.ReturnFirst

/-!
# 三个早段位置强迫同一斜率

这里只用早段的最小公倍数整除晚段的最小公倍数。超过面积界的两块
素数幂迫使两次命中严格共线。短距离给出斜率的下界，长距离给出上界。
-/

@[expose] public section
namespace Erdos677.HitSlope
open Finset

variable {x y k A B C m n l q r s : ℕ}

def block (A q : ℕ) : Prop := q ∣ A ∧ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ q = p ^ e

lemma transport (ha : A ∈ Ioc x (x + k)) (hq : block A q)
    (hd : lcmInterval x k ∣ lcmInterval y k) :
    ∃ m ∈ Ioc y (y + k), q ∣ m := by
  obtain ⟨hq, p, e, hp, he, rfl⟩ := hq
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ha
  exact exists_pow_dvd_of_pow_dvd_lcmInterval hp he
    (hq.trans ((dvd_lcmInterval h₁ h₂).trans hd))

lemma side (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc x (x + k))
    (hm : m ∈ Ioc y (y + k)) (hn : n ∈ Ioc y (y + k)) :
    B * m ≤ A * n + (k - 1) * (x + k + (y + k)) := by
  rw [mem_Ioc] at ha hb hm hn
  have h₁ : B ≤ A + (k - 1) := by omega
  have h₂ : m ≤ n + (k - 1) := by omega
  nlinarith only [Nat.mul_le_mul_right m h₁, Nat.mul_le_mul_left A h₂,
    Nat.mul_le_mul_left (k - 1) ha.2, Nat.mul_le_mul_left (k - 1) hm.2]

lemma align (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc x (x + k))
    (hm : m ∈ Ioc y (y + k)) (hn : n ∈ Ioc y (y + k))
    (haq : q ∣ A) (hbr : r ∣ B) (hmq : q ∣ m) (hnr : r ∣ n)
    (ht : (k - 1) * (x + k + (y + k)) < q * r) : B * m = A * n := by
  have hd : q * r ∣ B * m := by rw [Nat.mul_comm B]; exact Nat.mul_dvd_mul hmq hbr
  have he : q * r ∣ A * n := Nat.mul_dvd_mul haq hnr
  rcases lt_trichotomy (B * m) (A * n) with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub he hd)
    have := side hb ha hn hm
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hd he)
    have := side ha hb hm hn
    omega

lemma expand (hb : A < B) (hm : A < m) (he : B * m = A * n) :
    A * ((B - A) + 1) ≤ (B - A) * m := by
  have hg : (B - A) * m = A * (n - m) := by
    rw [Nat.sub_mul, he, Nat.mul_sub]
  have hl : B - A < n - m := Nat.lt_of_mul_lt_mul_left (a := A) (by
    rw [← hg, Nat.mul_comm A]
    exact Nat.mul_lt_mul_of_pos_left hm (by omega))
  rw [hg]
  exact Nat.mul_le_mul_left _ hl

lemma span (ha : 0 < A) (hb : A < B) (hm : A < m)
    (he : B * m = A * n) (hf : C * m = A * l) (hw : l ≤ m + s) :
    ((B - A) + 1) * (C - A) ≤ (B - A) * s := by
  have h₁ := expand hb hm he
  have h₂ : (C - A) * m ≤ A * s := by
    rw [Nat.sub_mul, hf, ← Nat.mul_sub]
    exact Nat.mul_le_mul_left _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = A * ((B - A) + 1) * (C - A) := by ring
    _ ≤ (B - A) * m * (C - A) := Nat.mul_le_mul_right _ h₁
    _ = (B - A) * ((C - A) * m) := by ring
    _ ≤ (B - A) * (A * s) := Nat.mul_le_mul_left _ h₂
    _ = _ := by ring

theorem three (hy : x + k ≤ y) (hd : lcmInterval x k ∣ lcmInterval y k)
    (ha : A ∈ Ioc x (x + k)) (hb : B ∈ Ioc x (x + k)) (hc : C ∈ Ioc x (x + k))
    (hab : A < B) (hq : block A q) (hr : block B r) (hs : block C s)
    (ht : (k - 1) * (x + k + (y + k)) < q * r) (hu : (k - 1) * (x + k + (y + k)) < q * s) :
    ((B - A) + 1) * (C - A) ≤ (B - A) * (k - 1) := by
  obtain ⟨m,hm,hmq⟩ := transport ha hq hd
  obtain ⟨n,hn,hnr⟩ := transport hb hr hd
  obtain ⟨l,hl,hls⟩ := transport hc hs hd
  have he := align ha hb hm hn hq.1 hr.1 hmq hnr ht
  have hf := align ha hc hm hl hq.1 hs.1 hmq hls hu
  rw [mem_Ioc] at ha hm hl
  exact span (by omega) hab (by omega) he hf (by omega)


variable {D H Q z : ℕ}

def close (D H Q x : ℕ) : Prop :=
  ∃ A B q r, A ∈ Ioc x (x + H) ∧ B ∈ Ioc x (x + H) ∧ A < B ∧ B - A ≤ D ∧
    block A q ∧ block B r ∧ Q ≤ q ∧ Q ≤ r

/-- 前端一个短窗中有邻近两点时，后端整片区域都不能再有这样一个短窗。 -/
theorem tail (hp : close D H Q x) (hy : x + k ≤ y)
    (hd : lcmInterval x k ∣ lcmInterval y k)
    (ht : (k - 1) * (x + k + (y + k)) < Q * Q)
    (hz : x ≤ z) (he : z + H ≤ x + k)
    (hw : (D + 1) * (x + k - z + H) ≤ k) : ¬close D H Q z := by
  obtain ⟨A,B,q,r,hA,hB,hab,hdist,hq,hr,hq₀,hr₀⟩ := hp
  rintro ⟨C,_,s,_,hC,_,_,_,hs,_,hs₀,_⟩
  rw [mem_Ioc] at hA hB hC
  have hv := three (A := A) (B := B) (C := C) hy hd (mem_Ioc.mpr ⟨by omega, by omega⟩)
    (mem_Ioc.mpr ⟨by omega, by omega⟩)
    (mem_Ioc.mpr ⟨by omega, by omega⟩) hab hq hr hs
    (ht.trans_le (Nat.mul_le_mul hq₀ hr₀)) (ht.trans_le (Nat.mul_le_mul hq₀ hs₀))
  have hu : k ≤ (C - A) + (x + k - z + H) := by omega
  have hm : (B - A + 1) * (x + k - z + H) ≤ k :=
    (Nat.mul_le_mul_right _ (by omega : B - A + 1 ≤ D + 1)).trans hw
  have : k ≤ k - 1 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < B - A)
    nlinarith only [Nat.mul_le_mul_left (B - A + 1) hu, hv, hm]
  omega

open scoped Classical in
/-- 允许从每个坏起点选取自己的长度和晚段。只需在这段中找到一定比例的坏短窗。 -/
theorem many (hH : 0 < H) (hk : 4 * (D + 1) * H ≤ k)
    (hy : x + k ≤ y) (hd : lcmInterval x k ∣ lcmInterval y k)
    (ht : (k - 1) * (x + k + (y + k)) < Q * Q) :
    ∃ t, x < t ∧ t ≤ x + k ∧
      t - x ≤ 4 * (D + 1) * ((Ico x t).filter fun z => ¬close D H Q z).card := by
  classical
  let R := 4 * (D + 1)
  have hR : 0 < R := by unfold R; omega
  have hL : R * H ≤ k := hk
  have hkk : 0 < k := lt_of_lt_of_le (by positivity) hL
  by_cases hp : close D H Q x
  swap
  · refine ⟨x + 1,by omega,by omega,?_⟩
    have hh : 1 ≤ ((Ico x (x + 1)).filter fun z => ¬close D H Q z).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,hp⟩⟩
    rw [Nat.add_sub_cancel_left]
    exact Nat.mul_pos hR hh
  let w := k / R
  have hn : H ≤ w := (Nat.le_div_iff_mul_le hR).mpr (by rw [mul_comm]; exact hL)
  have hw : R * w ≤ k := Nat.mul_div_le _ _
  have hu : 4 * w ≤ k := (Nat.mul_le_mul_right w (by unfold R; omega : 4 ≤ R)).trans hw
  have hj : k < R * (w + 1) := (Nat.div_lt_iff_lt_mul hR).mp (by simp [w]) |>.trans_eq
    (Nat.mul_comm _ _)
  let t := x + k - H + 1
  let u := x + k - H - w
  have hx : x ≤ u := by unfold u; omega
  have hu' : t - u = w + 1 := by unfold u t; omega
  refine ⟨t,by omega,by unfold t; omega,?_⟩
  have hs : Ico u t ⊆ (Ico x t).filter fun z => ¬close D H Q z := by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hz
    have hz' := hx.trans h₁
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hz',h₂⟩,tail hp hy hd ht hz'
      (by unfold t at h₂; omega) ?_⟩
    have hh : x + k - z + H ≤ 4 * w := by unfold u at h₁; omega
    apply (Nat.mul_le_mul_left (D + 1) hh).trans
    rw [← mul_assoc, mul_comm (D + 1)]
    exact hw
  have hi := card_le_card hs
  rw [Nat.card_Ico,hu'] at hi
  exact le_trans (by unfold t; omega : t - x ≤ R * (w + 1)) (Nat.mul_le_mul_left R hi)

end Erdos677.HitSlope
