module

public import LeanSmallProblems.Erdos677.SquareTail

/-!
# 补集权重的平方类与前缀整除

W 是权重比的整数平方类代表。三个代表的乘积恢复整段之比的平方类。
-/

@[expose] public section
namespace Erdos677.SquareWeight
open PascalClose Period SquareKernel

variable {a b A B D r s z u v f g c d : ℕ}

def W (A B s z : ℕ) := A * B * (s * z)

theorem complement (hf : 0 < f) (hg : 0 < g) (hs : 0 < s) (hz : 0 < z)
    (hB : 0 < B) (ha : c * s = f * A) (hb : d * z = g * B) :
    IsSquare (((c : ℚ) / f) / (d / (g : ℚ))) ↔ IsSquare (W A B s z) := by
  have h₁ : (c : ℚ) / f = (A : ℚ) / s := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (A : ℚ)]
    exact_mod_cast ha
  have h₂ : (d : ℚ) / g = (B : ℚ) / z := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm (B : ℚ)]
    exact_mod_cast hb
  rw [h₁,h₂,show (A : ℚ) / s / (B / (z : ℚ)) = ((A * z : ℕ) : ℚ) / (s * B : ℕ) by
    push_cast; field_simp,ratio (by positivity)]
  rw [show A * z * (s * B) = W A B s z by unfold W; ring]

theorem total (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v) :
    IsSquare (W A B s z * W A B u v * W A B (s * u) (z * v)) ↔ IsSquare (A * B) := by
  unfold W
  rw [show A * B * (s * z) * (A * B * (u * v)) * (A * B * (s * u * (z * v))) =
      (A * B * s * z * u * v) ^ 2 * (A * B) by ring]
  exact cancel (by positivity)

theorem translate (hA : 0 < A) (hB : 0 < B) (ht : IsSquare (A * B)) :
    IsSquare (W A B s z) ↔ IsSquare (s * z) := by
  constructor
  · intro h
    exact (cancel (Nat.mul_pos hA hB)).mp (by rw [sq,mul_assoc]; exact ht.mul h)
  · exact ht.mul

def sign (A B s z : ℕ) := B * (z + 1) * s < A * (s + 1) * z
def beyond (A B s z D : ℕ) := B * (z + 1) * s + D * s * z < A * (s + 1) * z

theorem lower (hb : 0 < B) (hs : 0 < s) (ha : D ∣ A) (hd : D ∣ B)
    (hle : A ≤ D * s) (h : sign A B s z) : B ≤ A := by
  by_contra! hl
  have h₁ := Nat.mul_le_mul_right (s * z) (spacing ha hd hl)
  have h₂ := Nat.mul_le_mul_right z hle
  unfold sign at h
  nlinarith only [h,h₁,h₂,Nat.mul_pos hb hs]

theorem upper (hb : 0 < B) (hs : s < z) (ha : D ∣ A) (hd : D ∣ B)
    (hl : B < A) : beyond A B s z D := by
  have h₁ := Nat.mul_le_mul_right (s * z) (spacing hd ha hl)
  have h₂ := (Nat.mul_lt_mul_of_pos_left hs hb).trans_le (Nat.mul_le_mul_right _ hl.le)
  unfold beyond
  nlinarith only [h₁,h₂]

theorem controls (a r : ℕ) : lcmInterval a r ∣ lcmInterval a (r + 4) ∧
    lcmInterval a (r + 4) ≤ lcmInterval a r * prodI (a + r) 4 := by
  refine ⟨Packets.prefix_dvd (Nat.le_add_right r 4) dvd_rfl,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (loss_pos a (r + 4))
  rw [recover,expand,← mul_assoc]
  exact Nat.mul_le_mul_right _ (prefix_bound _ _ _)

/-- 较早段末四项分成两对，每对及并集均可作权重检验。 -/
def blocks (a b r s z : ℕ) :=
  (s = prodI (a + r) 2 ∧ z = prodI (b + r) 2) ∨
  (s = prodI (a + (r + 2)) 2 ∧ z = prodI (b + (r + 2)) 2) ∨
  (s = prodI (a + r) 4 ∧ z = prodI (b + r) 4)

theorem ordered (hab : a < b) (hc : lcmInterval b (r + 4) ≤ lcmInterval a (r + 4))
    (h : blocks a b r s z) : ¬ IsSquare (s * z) := by
  have ht := SquareTail.of_order (by omega) hc
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact SquareTail.previous hab ht
  · exact SquareTail.last hab ht
  · exact SquareTail.four hab ht

theorem criterion (hab : a < b) (hd : lcmInterval a r ∣ lcmInterval b (r + 4))
    (hy : sign (lcmInterval a (r + 4)) (lcmInterval b (r + 4))
      (prodI (a + r) 4) (prodI (b + r) 4)) (h : blocks a b r s z) :
    ¬ IsSquare (s * z) ∧
    (IsSquare (W (lcmInterval a (r + 4)) (lcmInterval b (r + 4)) s z) →
      beyond (lcmInterval a (r + 4)) (lcmInterval b (r + 4))
        (prodI (a + r) 4) (prodI (b + r) 4) (lcmInterval a r)) := by
  obtain ⟨ha,hle⟩ := controls a r
  have hB := lcmInterval_pos b (r + 4)
  have hc := lower hB (prod_pos _ _) ha hd hle hy
  have hn := ordered hab hc h
  refine ⟨hn,fun hw => upper hB (inc (by omega) (by omega)) ha hd (lt_of_le_of_ne hc ?_)⟩
  intro he
  exact hn ((translate (lcmInterval_pos _ _) hB ⟨_,by rw [he]⟩).mp hw)

end Erdos677.SquareWeight
