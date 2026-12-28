module

public import LeanSmallProblems.Erdos677.PascalPeak

/-!
# 将共同因子用作离散步长

较早一段的前缀只须单向整除较晚整段。对删去的非空尾段作相同的
正向修正后，一个严格开区间即可判断是否相等。删去四项时修正为整数平方。
-/

@[expose] public section
namespace Erdos677.PascalClose
open Period

variable {a b r t A B D F U V s z : ℕ}

theorem spacing (ha : D ∣ A) (hb : D ∣ B) (h : A < B) : A + D ≤ B := by
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hb ha)
  omega

/-- 修正 U,V 分别乘回 s,z 就是两边真实值。只要求较早一侧的修正
不超过一个公共步长。 -/
theorem gap (hv : 0 < V) (hs : s < z)
    (hu : U * s = F * A) (hz : V * z = F * B) (hc : U ≤ F * D)
    (ha : D ∣ A) (hb : D ∣ B) :
    A = B ↔ F * B + V < F * A + U ∧ F * A + U < F * B + V + F * D := by
  have order (h : B ≤ A) : V < U := by
    by_contra! he
    have hh := (Nat.mul_le_mul_right s he).trans_lt (Nat.mul_lt_mul_of_pos_left hs hv)
    rw [hu,hz] at hh
    exact hh.not_ge (Nat.mul_le_mul_left _ h)
  constructor
  · intro h
    have := order h.ge
    rw [h]
    omega
  · intro h
    rcases lt_trichotomy A B with hl|he|hl
    · have ht := Nat.mul_le_mul_left F (spacing ha hb hl)
      rw [mul_add] at ht
      omega
    · exact he
    · have ht := Nat.mul_le_mul_left F (spacing hb ha hl)
      rw [mul_add] at ht
      have := order hl.le
      omega

theorem prod_pos (a r : ℕ) : 0 < prodI a r := by
  rw [← recover]
  exact Nat.mul_pos (loss_pos _ _) (lcmInterval_pos _ _)

theorem expand (a r t : ℕ) : prodI a (r + t) = prodI a r * prodI (a + r) t := by
  induction t with
  | zero => simp [prodI]
  | succ t ih =>
    rw [← add_assoc,prodI,ih,prodI,← add_assoc a r t]
    ring

theorem inc (hab : a < b) (ht : 0 < t) : prodI a t < prodI b t := by
  cases t with
  | zero => omega
  | succ t =>
    simp only [prodI]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) (prodI_mono hab.le _) (prod_pos _ _)

theorem prefix_bound (a r t : ℕ) :
    prodI a r ≤ loss a (r + t) * lcmInterval a r := by
  have hd : loss a r ∣ loss a (r + t) := by
    induction t with
    | zero => exact dvd_rfl
    | succ t ih =>
      conv_rhs => rw [← add_assoc,loss]
      exact dvd_mul_of_dvd_right ih _
  rw [← recover]
  exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (loss_pos _ _) hd)

def raised (a r t : ℕ) := prodI a r * (prodI (a + r) t + 1)

def band (a b r t D : ℕ) :=
  loss a (r + t) * raised b r t < loss b (r + t) * raised a r t ∧
    loss b (r + t) * raised a r t <
      loss a (r + t) * raised b r t + loss a (r + t) * loss b (r + t) * D

theorem compare (hab : a < b) (ht : 0 < t)
    (hc : prodI a r ≤ loss a (r + t) * D)
    (ha : D ∣ lcmInterval a (r + t)) (hb : D ∣ lcmInterval b (r + t)) :
    lcmInterval a (r + t) = lcmInterval b (r + t) ↔ band a b r t D := by
  let F := loss a (r + t) * loss b (r + t)
  let U := loss b (r + t) * prodI a r
  let V := loss a (r + t) * prodI b r
  have hu : U * prodI (a + r) t = F * lcmInterval a (r + t) := by
    unfold U F
    rw [mul_assoc,← expand,← recover]
    ring
  have hv : V * prodI (b + r) t = F * lcmInterval b (r + t) := by
    unfold V F
    rw [mul_assoc,← expand,← recover]
    ring
  have h₁ : loss b (r + t) * raised a r t = F * lcmInterval a (r + t) + U := by
    rw [← hu,raised,← mul_assoc,mul_add,mul_one]
  have h₂ : loss a (r + t) * raised b r t = F * lcmInterval b (r + t) + V := by
    rw [← hv,raised,← mul_assoc,mul_add,mul_one]
  have h₃ : U ≤ F * D := by
    unfold F U
    rw [mul_comm (loss a _),mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  rw [band,h₁,h₂]
  exact gap
    (Nat.mul_pos (loss_pos _ _) (prod_pos _ _)) (inc (by omega) ht) hu hv h₃ ha hb

/-- 任意非空尾段，一侧的前缀整除和修正后的带宽检验恰好足够。 -/
theorem criterion (hab : a < b) (ht : 0 < t) :
    lcmInterval a (r + t) = lcmInterval b (r + t) ↔
    lcmInterval a r ∣ lcmInterval b (r + t) ∧ band a b r t (lcmInterval a r) := by
  have ha : lcmInterval a r ∣ lcmInterval a (r + t) :=
    Packets.prefix_dvd (Nat.le_add_right _ _) dvd_rfl
  constructor
  · intro h
    have hb := ha.trans h.dvd
    exact ⟨hb,(compare hab ht (prefix_bound a r t) ha hb).mp h⟩
  · exact fun h => (compare hab ht (prefix_bound a r t) ha h.1).mpr h.2

def square (a r : ℕ) := prodI a r * ((a + r + 1) * (a + r + 4) + 1)^2

theorem four (a r : ℕ) : raised a r 4 = square a r := by
  simp only [raised,square,prodI]
  ring

theorem square_test (hab : a < b) (r : ℕ) :
    lcmInterval a (r + 4) = lcmInterval b (r + 4) ↔
      lcmInterval a r ∣ lcmInterval b (r + 4) ∧
      loss a (r + 4) * square b r < loss b (r + 4) * square a r ∧
      loss b (r + 4) * square a r <
        loss a (r + 4) * square b r + loss a (r + 4) * loss b (r + 4) * lcmInterval a r := by
  rw [criterion hab (by omega : 0 < 4),band,four,four]

end Erdos677.PascalClose
