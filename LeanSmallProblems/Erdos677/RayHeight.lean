module

public import LeanSmallProblems.Erdos677.RayBind
public import LeanSmallProblems.Erdos677.DirectionHeight

/-!
# 真实比例与独立缩放系数的联合高度等式

对齐线固定为 a i = b j，读数取 gcd(u i,v j)。非对齐部分只需支付
同时满足 u ∣ a T 和 v ∣ b T 的 T。检验碰撞时固定一条线，所有缩放后的
高度等式可归并为一项明确的整除条件。
-/

@[expose] public section
namespace Erdos677.RayHeight
open Finset RayScale ExactRay

variable {x y k a b u v T H : ℕ}

lemma outside (hs : Alignment.spans x y k b a H) (hu : u ∣ a * T) (hv : v ∣ b * T)
    {i j : ℕ} (hi : i ∈ Ioc x (x + k)) (hj : j ∈ Ioc y (y + k)) (hn : a * i ≠ b * j) :
    (u * i).gcd (v * j) ∣ T * Nat.lcmUpto H := by
  have hd := (Nat.gcd_dvd_left (u * i) (v * j)).trans (Nat.mul_dvd_mul hu (dvd_refl _))
  have he := (Nat.gcd_dvd_right (u * i) (v * j)).trans (Nat.mul_dvd_mul hv (dvd_refl _))
  rw [mul_comm a T,mul_assoc] at hd
  rw [mul_comm b T,mul_assoc] at he
  have h₁ := Nat.mul_le_mul_left a (show x + 1 ≤ i from (mem_Ioc.mp hi).1)
  have h₂ := Nat.mul_le_mul_left a (mem_Ioc.mp hi).2
  have h₃ := Nat.mul_le_mul_left b (show y + 1 ≤ j from (mem_Ioc.mp hj).1)
  have h₄ := Nat.mul_le_mul_left b (mem_Ioc.mp hj).2
  obtain ⟨h₅,h₆⟩ := hs
  rcases lt_or_gt_of_ne hn with h|h
  · have ht := Nat.dvd_sub he hd
    rw [← Nat.mul_sub] at ht
    exact ht.trans (Nat.mul_dvd_mul_left T (Cross.upto (by omega) (by omega)))
  have ht := Nat.dvd_sub hd he
  rw [← Nat.mul_sub] at ht
  exact ht.trans (Nat.mul_dvd_mul_left T (Cross.upto (by omega) (by omega)))

lemma inside (ha : 0 < a) (hb : 0 < b) (hl : 0 < len x y k a b) (u v : ℕ) :
    weight b a u v * part x y k a b ∣ weight (lcmInterval x k) (lcmInterval y k) u v := by
  have all (r : ℕ) (hr : r ∈ Ioc (base x y a b) (base x y a b + len x y k a b)) :
      weight b a u v * r ∣ weight (lcmInterval x k) (lcmInterval y k) u v := by
    obtain ⟨hi,hj⟩ := (segment ha hb).mp hr
    rw [weight,← Nat.gcd_mul_right,mul_assoc,mul_assoc]
    exact Nat.dvd_gcd
      ((Nat.gcd_dvd_left _ _).trans (Nat.mul_dvd_mul_left u
        (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)))
      ((Nat.gcd_dvd_right _ _).trans (Nat.mul_dvd_mul_left v
        (dvd_lcmInterval (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2)))
  have hd := (dvd_mul_right _ _).trans (all (base x y a b + 1) (mem_Ioc.mpr (by omega)))
  obtain ⟨d,hd⟩ := hd
  rw [hd]
  by_cases hz : weight b a u v = 0
  · simp [hz]
  rw [Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hz)]
  unfold part lcmInterval
  apply Finset.lcm_dvd
  intro r hr
  have ht := all r hr
  rw [hd,Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hz)] at ht
  exact ht

theorem joint (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hl : 0 < len x y k a b) (hs : Alignment.spans x y k b a H)
    (hu : u ∣ a * T) (hv : v ∣ b * T) :
    let W := weight (lcmInterval x k) (lcmInterval y k) u v
    W = (weight b a u v * part x y k a b).lcm (W.gcd (T * Nat.lcmUpto H)) := by
  intro W
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (inside ha hb hl u v) (Nat.gcd_dvd_left _ _))
  have hk : 0 < k := by
    by_contra! h
    simp [len,base,show k = 0 by omega] at hl
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  obtain ⟨hi,hj⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨i,hi,hi'⟩ := RayBind.scaled (X := Ioc x (x + k))
    ⟨x + 1,mem_Ioc.mpr (by omega)⟩ hp hi
  obtain ⟨j,hj,hj'⟩ := RayBind.scaled (X := Ioc y (y + k))
    ⟨y + 1,mem_Ioc.mpr (by omega)⟩ hp hj
  have hh := Nat.dvd_gcd hi' hj'
  by_cases h : a * i = b * j
  · obtain ⟨r,rfl⟩ := hc.symm.dvd_of_dvd_mul_left (show b ∣ a * i from ⟨j,h⟩)
    rw [mul_left_comm] at h
    obtain rfl := Nat.eq_of_mul_eq_mul_left hb h
    have ht := mem_Ioc.mp ((segment ha hb).mpr ⟨hi,hj⟩)
    rw [← mul_assoc,← mul_assoc,Nat.gcd_mul_right] at hh
    exact (hh.trans (Nat.mul_dvd_mul (dvd_refl _) (dvd_lcmInterval ht.1 ht.2))).trans
      (Nat.dvd_lcm_left _ _)
  exact (Nat.dvd_gcd hd (hh.trans (outside hs hu hv hi hj h))).trans (Nat.dvd_lcm_right _ _)

/-- 在碰撞假设下，把全部 W 都替换为 G。对一条给定的实际比例，要求所有
这类高度等式成立，与要求 a b C 整除 G 完全等价。 -/
theorem collapse (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (hl : 0 < len x y k a b) (hs : Alignment.spans x y k b a H) :
    let G := (lcmInterval x k).gcd (lcmInterval y k)
    (∀ u v T : ℕ, 0 < u → 0 < v → u.Coprime v → u ∣ a * T → v ∣ b * T →
      G = (weight b a u v * part x y k a b).lcm (G.gcd (T * Nat.lcmUpto H))) ↔
        a * b * part x y k a b ∣ G := by
  intro G
  constructor
  · intro h
    have ht := h a b 1 ha hb hc (by simp) (by simp)
    rw [weight,mul_comm b a,Nat.gcd_self] at ht
    exact (Nat.dvd_lcm_left _ _).trans ht.symm.dvd
  intro hd u v T _ _ huv _ _
  have h₁ : weight b a u v ∣ a * b :=
    (bounds huv hb).2.trans (by rw [hc.symm.lcm_eq_mul,mul_comm])
  have ht := joint ha hb hc hl hs (one_dvd (a * 1)) (one_dvd (b * 1))
  simp only [weight,one_mul,hc.symm.gcd_eq_one] at ht
  apply Nat.dvd_antisymm
  · exact ht.dvd.trans (Nat.lcm_dvd
      ((dvd_mul_left _ _).trans (Nat.dvd_lcm_left _ _))
      ((Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))).trans
        (Nat.dvd_lcm_right _ _)))
  exact Nat.lcm_dvd ((Nat.mul_dvd_mul h₁ (dvd_refl _)).trans hd) (Nat.gcd_dvd_left _ _)

/-- 假定两侧相等后，这条实际比例的全部缩放高度检验。 -/
def tests (x y k a b : ℕ) : Prop :=
  let G := (lcmInterval x k).gcd (lcmInterval y k)
  ∀ H, Alignment.spans x y k b a H →
    ∀ u v T : ℕ, 0 < u → 0 < v → u.Coprime v → u ∣ a * T → v ∣ b * T →
      G = (weight b a u v * part x y k a b).lcm (G.gcd (T * Nat.lcmUpto H))

lemma tests_iff (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (hl : 0 < len x y k a b) :
    tests x y k a b ↔ a * b * part x y k a b ∣ (lcmInterval x k).gcd (lcmInterval y k) := by
  have hs : Alignment.spans x y k b a (a * (x + k) + b * (y + k)) := by
    unfold Alignment.spans
    omega
  exact ⟨fun h => (collapse ha hb hc hl hs).mp (h _ hs),
    fun h _ hH => (collapse ha hb hc hl hH).mpr h⟩

/-- 对每条实际直线一并要求这些等式，恰好又回到原来的相等命题。 -/
theorem all_iff (x y : ℕ) (hk : 0 < k) :
    (∀ a b, 0 < a → 0 < b → Nat.Coprime a b → 0 < len x y k a b → tests x y k a b) ↔
      lcmInterval x k = lcmInterval y k := by
  constructor
  · intro h
    have hcell (i j : ℕ) (hi : i ∈ Ioc x (x + k)) (hj : j ∈ Ioc y (y + k)) :
        i.lcm j ∣ (lcmInterval x k).gcd (lcmInterval y k) := by
      let z := (i,j)
      have hg : 0 < RayPairing.g z := Nat.gcd_pos_of_pos_right _
        (lt_of_le_of_lt (Nat.zero_le x) (mem_Ioc.mp hi).1)
      have ha : 0 < RayPairing.top z := Nat.div_pos
        (Nat.gcd_le_left _ (lt_of_le_of_lt (Nat.zero_le y) (mem_Ioc.mp hj).1)) hg
      have hb : 0 < RayPairing.bot z := Nat.div_pos
        (Nat.gcd_le_right _ (lt_of_le_of_lt (Nat.zero_le x) (mem_Ioc.mp hi).1)) hg
      have hc := Nat.coprime_div_gcd_div_gcd hg
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp ((segment (x := x) (y := y) (k := k)
        (r := RayPairing.g z) ha hb).mpr (by
          rw [RayPairing.first,RayPairing.second]
          exact ⟨hi,hj⟩))
      have hl : 0 < len x y k (RayPairing.top z) (RayPairing.bot z) := by omega
      have hd := (tests_iff ha hb hc hl).mp (h _ _ ha hb hc hl)
      refine dvd_trans ?_ hd
      have he : RayPairing.g z ∣ part x y k (RayPairing.top z) (RayPairing.bot z) :=
        dvd_lcmInterval h₁ h₂
      apply Nat.lcm_dvd
      · exact (RayPairing.first z).symm.dvd.trans (Nat.mul_dvd_mul (dvd_mul_left _ _) he)
      exact (RayPairing.second z).symm.dvd.trans (Nat.mul_dvd_mul (dvd_mul_right _ _) he)
    have h₁ : x + 1 ∈ Ioc x (x + k) := mem_Ioc.mpr (by omega)
    have h₂ : y + 1 ∈ Ioc y (y + k) := mem_Ioc.mpr (by omega)
    exact Nat.dvd_antisymm
      (Finset.lcm_dvd fun i hi => ((Nat.dvd_lcm_left _ _).trans (hcell i _ hi h₂)).trans
        (Nat.gcd_dvd_right _ _))
      (Finset.lcm_dvd fun j hj => ((Nat.dvd_lcm_right _ _).trans (hcell _ j h₁ hj)).trans
        (Nat.gcd_dvd_left _ _))
  intro he a b ha hb hc hl
  apply (tests_iff ha hb hc hl).mpr
  have hi := inside ha hb hl a b
  rw [weight,mul_comm b a,Nat.gcd_self] at hi
  refine hi.trans ((bounds hc (lcmInterval_pos _ _)).2.trans ?_)
  rw [he,Nat.gcd_self]
  exact Nat.lcm_dvd (dvd_refl _) (dvd_refl _)

/-- 一条固定的二倍方向，允许所有跨度和缩放，仍可在任意高处误判。
早段为 2n+1, 2n+2，晚段为 4n+2, 4n+3。 -/
theorem one_ray (n : ℕ) (hn : 0 < n) :
    2 * n + 2 ≤ 4 * n + 1 ∧ 0 < len (2 * n) (4 * n + 1) 2 2 1 ∧
    tests (2 * n) (4 * n + 1) 2 2 1 ∧ lcmInterval (2 * n) 2 ≠ lcmInterval (4 * n + 1) 2 := by
  have hl : len (2 * n) (4 * n + 1) 2 2 1 = 1 := by unfold len base; omega
  refine ⟨by omega,by omega,?_,lcmInterval_two_injective.ne (by omega)⟩
  apply (tests_iff (by decide : 0 < 2) one_pos (by simp) (by omega :
    0 < len (2 * n) (4 * n + 1) 2 2 1)).mpr
  rw [part,hl,show base (2 * n) (4 * n + 1) 2 1 = 2 * n by unfold base; omega]
  have hu : lcmInterval (2 * n) 1 = 2 * n + 1 := by
    rw [lcmInterval,show Ioc (2 * n) (2 * n + 1) = {2 * n + 1} by
      ext i; rw [mem_Ioc,mem_singleton]; omega]
    simp
  rw [hu,lcmInterval_two,lcmInterval_two]
  exact Nat.dvd_gcd ⟨n + 1,by ring⟩ ⟨4 * n + 1 + 2,by ring⟩

end Erdos677.RayHeight
