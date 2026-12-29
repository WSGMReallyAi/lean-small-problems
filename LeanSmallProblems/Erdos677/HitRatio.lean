module

public import LeanSmallProblems.Erdos677.RatioGap
public import LeanSmallProblems.Erdos677.JetDefect

/-!
# 固定连续积之比时，一个高度带中的整数编码

这里只用精确乘积比与中心分数的严格单调性。不用任何曲线整点高度定理。
-/

@[expose] public section
namespace Erdos677.HitRatio
open Finset RatioGap JetDefect

variable {a b x y u v U V k X : ℕ}

def point (a b k x y : ℕ) : Prop := x + k ≤ y ∧ a * prodI y k = b * prodI x k

def code (k x y u v : ℕ) := center v k * center x k - center y k * center u k

lemma positive (x k : ℕ) : 0 < prodI x k :=
  lt_of_lt_of_le (by positivity) (pow_le_prodI x k)

lemma cross (ha : 0 < a) (hp : point a b k x y) (hq : point a b k u v) :
    prodI y k * prodI u k = prodI v k * prodI x k := by
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [← mul_assoc, ← mul_assoc, hp.2, hq.2, mul_right_comm]

lemma radius {t : ℕ} (ha : 0 < a) (ht : b ≤ a * t ^ k) (hk : 0 < k)
    (hp : point a b k x y) : center y k ≤ t * center x k := by
  have hx : x ≤ y := by have := hp.1; omega
  apply (Nat.pow_le_pow_iff_left hk.ne').mp
  apply Nat.le_of_mul_le_mul_left _ ha
  apply Nat.le_of_mul_le_mul_right _ (positive x k)
  calc
    _ = a * (center y k ^ k * prodI x k) := by ring
    _ ≤ a * (center x k ^ k * prodI y k) := Nat.mul_le_mul_left _ (center_power k hx)
    _ = b * (center x k ^ k * prodI x k) := by
      rw [← mul_assoc, mul_right_comm a, hp.2]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ ht
    _ = _ := by rw [mul_pow]; ring

lemma grow (hk : 2 ≤ k) (ha : 0 < a) (hp : point a b k x y)
    (hq : point a b k u v) (hr : point a b k U V) (hu : x ≤ u) (hU : u < U) :
    code k x y u v < code k x y U V := by
  have ht := RatioGap.strict hk hp.1 hr.1 (hu.trans_lt hU) (cross ha hp hr)
  have hs := RatioGap.strict hk hq.1 hr.1 hU (cross ha hq hr)
  have hx : 0 < center x k := by unfold center; omega
  have h₁ : center V k * center x k + center y k * center u k >
      center v k * center x k + center y k * center U k := by
    apply Nat.lt_of_mul_lt_mul_left (a := center U k)
    have hh := Nat.mul_le_mul_right (center U k - center u k) ht.le
    rw [Nat.mul_sub, Nat.mul_sub] at hh
    have hv : center u k ≤ center U k := by unfold center; omega
    have hq₁ := Nat.mul_le_mul_left (center y k * center U k) hv
    have hq₂ := Nat.mul_le_mul_left (center V k * center x k) hv
    have hi : center y k * center U k * center U k + center V k * center x k * center u k ≤
        center V k * center x k * center U k + center y k * center U k * center u k := by omega
    nlinarith only [hi, Nat.mul_lt_mul_of_pos_right hs hx]
  unfold code
  omega

lemma limit {t : ℕ} (hk : 2 ≤ k) (ha : 0 < a) (ht : b ≤ a * t ^ k) (hp : point a b k x y)
    (hq : point a b k u v) (hx : k ≤ x) (hu : x < u) (hh : u ≤ 2 * x) :
    code k x y u v ≤ 2 * t * (k - 1) ^ 2 := by
  have hs := radius ha ht (by omega) hp
  have hd := (strong_gap hk hp.1 hq.1 hu (cross ha hp hq)).2
  have hY : center u k ≤ 2 * center x k := by unfold center; omega
  have hb : 2 * (k - 1) ≤ center x k := by unfold center; omega
  have hc : center x k ^ 2 ≤ 2 * (center x k ^ 2 - (k - 1) ^ 2) := by
    have ht : 2 * (k - 1) ^ 2 ≤ center x k ^ 2 := by nlinarith only [hb]
    omega
  have hz : code k x y u v * center x k ^ 2 ≤ center y k * center u k * (k - 1) ^ 2 := by
    apply (Nat.mul_le_mul_left _ hc).trans
    rw [← mul_assoc, mul_comm _ 2]
    exact hd.le
  have hx' : 0 < center x k := by unfold center; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hx' 2)
  calc
    _ ≤ _ := hz
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hs hY)
    _ = _ := by ring


lemma unique (ha : 0 < a) (hk : 0 < k) (hp : point a b k x y) (hq : point a b k x v) :
    y = v := by
  have hm : StrictMono fun i => prodI i k := by
    intro r s h
    change prodI r k < prodI s k
    cases k with
    | zero => omega
    | succ j =>
      rw [prodI,prodI]
      exact (Nat.mul_lt_mul_of_pos_right (show r + j + 1 < s + j + 1 by omega)
        (positive r j)).trans_le (Nat.mul_le_mul_left _ (prodI_mono h.le j))
  exact hm.injective (Nat.eq_of_mul_eq_mul_left ha (hp.2.trans hq.2.symm))

/-- 固定 a,b，且晚早连续积之比至多 t^k。早起点限于一倍到两倍高度。
晚起点无额外假设。 -/
theorem band {t : ℕ} (F : Finset (ℕ × ℕ)) (hk : 2 ≤ k) (hX : k ≤ X)
    (ha : 0 < a) (ht : b ≤ a * t ^ k)
    (h : ∀ p ∈ F, point a b k p.1 p.2 ∧ X ≤ p.1 ∧ p.1 ≤ 2 * X) :
    F.card ≤ 2 * t * (k - 1) ^ 2 + 1 := by
  by_cases hf : F.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hf]
  let x := (F.image Prod.fst).min' (hf.image _)
  have hx : x ∈ F.image Prod.fst := min'_mem _ _
  obtain ⟨⟨x₀,y⟩,hp,he⟩ := mem_image.mp hx
  change x₀ = x at he
  let f := fun p : ℕ × ℕ => code k x₀ y p.1 p.2
  have hlo (p) (hb : p ∈ F) : x₀ ≤ p.1 := he.trans_le
    (min'_le _ _ (mem_image_of_mem Prod.fst hb))
  obtain ⟨hp',hx',_⟩ := h _ hp
  change point a b k x₀ y at hp'
  change X ≤ x₀ at hx'
  have hl (p) (q) (h₁ : p ∈ F) (h₂ : q ∈ F) (hpq : p.1 < q.1) : f p < f q :=
    grow hk ha hp' (h p h₁).1 (h q h₂).1 (hlo _ h₁) hpq
  rw [← card_range (2 * t * (k - 1) ^ 2 + 1)]
  apply card_le_card_of_injOn f
  · rintro ⟨u,v⟩ hv
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    obtain ⟨hq,_,hu⟩ := h _ hv
    change point a b k u v at hq
    change u ≤ 2 * X at hu
    rcases (hlo (u,v) hv).eq_or_lt with hs | hs
    · change x₀ = u at hs
      subst u
      have := unique ha (by omega) hp' hq
      subst v
      simp [f, code]
    exact limit hk ha ht hp' hq (by omega) hs (by omega)
  intro p hp₁ q hq₁ heq
  rcases lt_trichotomy p.1 q.1 with h₁|h₁|h₁
  · exact ((hl p q hp₁ hq₁ h₁).ne heq).elim
  · have hp₂ := (h p hp₁).1
    rw [h₁] at hp₂
    exact Prod.ext h₁ (unique ha (by omega) hp₂ (h q hq₁).1)
  exact ((hl q p hq₁ hp₁ h₁).ne heq.symm).elim

end Erdos677.HitRatio
