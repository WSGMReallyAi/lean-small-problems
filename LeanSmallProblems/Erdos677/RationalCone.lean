module

public import LeanSmallProblems.Erdos677.RationalFan
public import LeanSmallProblems.Erdos677.RayNeighbors

/-!
# 任意正长度的实区间内，都有统一的读取方向

位置和精度只影响系数大小。方向条数和恢复公式不依赖起点。
-/

@[expose] public section
namespace Erdos677.RationalCone
open Finset RationalRead Alignment.Sieve

variable {l h : ℝ} {T k a b c d n : ℕ}

def inside (l h : ℝ) (a b : ℕ) := l * b < (a : ℝ) ∧ (a : ℝ) < h * b

lemma bracket (hl : 0 ≤ l) (hw : 2 < (h - l) * T) :
    ∃ a b c d : ℕ, 0 < b ∧ b < 2 * T ∧ 0 < d ∧ d < 2 * T ∧ b * c = a * d + 1 ∧
      inside l h a b ∧ inside l h c d := by
  have ht : 0 < T := Nat.pos_of_ne_zero fun he => by norm_num [he] at hw
  have hh : l < h := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (Nat.cast_nonneg (α := ℝ) T)]
  obtain ⟨a,b,c,d,z⟩ := Ray.exists_neighbors (r := (l + h) / 2) (by linarith) ht
  refine ⟨a,b,c,d,z.hb,z.hbt,z.hd,z.hdt,z.det,?_⟩
  have hb : (0 : ℝ) < b := by exact_mod_cast z.hb
  have hd : (0 : ℝ) < d := by exact_mod_cast z.hd
  have hbd : T ≤ b * d := by nlinarith [z.hs,z.hb,z.hd]
  have hm : 2 < (h - l) * ((b : ℝ) * d) :=
    hw.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hbd) (sub_nonneg.mpr hh.le))
  have det : (b : ℝ) * c = (a : ℝ) * d + 1 := by exact_mod_cast z.det
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hd.le
    nlinarith [mul_lt_mul_of_pos_left z.right hb]
  · nlinarith [z.left,mul_lt_mul_of_pos_right hh hb]
  · nlinarith [z.right,mul_lt_mul_of_pos_right hh hd]
  · apply lt_of_mul_lt_mul_left _ hb.le
    nlinarith [mul_le_mul_of_nonneg_right z.left hd.le]

def good (l h : ℝ) (B : ℕ) (z : ℕ × ℕ) : Prop :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧ z.2 ≤ B ∧ inside l h z.1 z.2

lemma combine (hl : 0 ≤ l) (hb : b < 2 * T) (hd : 0 < d) (hd' : d < 2 * T)
    (h₁ : inside l h a b) (h₂ : inside l h c d) (hn : n ≤ 8 * k ^ 2)
    (hc : (mix a c n).Coprime (mix b d n)) :
    good l h (2 * T * (8 * k ^ 2 + 1)) (mix a c n,mix b d n) := by
  have hm : inside l h (mix a c n) (mix b d n) := by
    unfold inside mix
    push_cast
    have hn' := Nat.cast_nonneg (α := ℝ) n
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right h₁.1.le hn',h₂.1]
    · nlinarith [mul_le_mul_of_nonneg_right h₁.2.le hn',h₂.2]
  have ha : (0 : ℝ) < mix a c n :=
    (mul_nonneg hl (Nat.cast_nonneg _)).trans_lt hm.1
  exact ⟨by exact_mod_cast ha,by simp only [mix]; omega,hc,by
    simp only [mix,mul_add,mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul hb.le hn) hd'.le,hm⟩

/-- 同一组方向适用于所有起点，甚至不要求两个区间不交。 -/
theorem uniform (hk : 0 < k) (hl : 0 ≤ l) (hw : 2 < (h - l) * T) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ 16 * k ^ 2 ∧
      (∀ z ∈ F, good l h (2 * T * (8 * k ^ 2 + 1)) z) ∧
      ∀ x y, F.gcd (fun z => line x y k z.1 z.2) = common x y k := by
  obtain ⟨a,b,c,d,hb,hbt,hd,hdt,det,h₁,h₂⟩ := bracket hl hw
  let S := Ioc 0 (8 * k ^ 2)
  let f := fun n => (mix a c n,mix b d n)
  let g := fun n => (mix c a n,mix d b n)
  refine ⟨S.image f ∪ S.image g,?_,?_,?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    simp only [S,Nat.card_Ioc,Nat.sub_zero]
    omega
  · intro z hz
    rcases mem_union.mp hz with h₃|h₃
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp h₃
      exact combine hl hbt hd hdt h₁ h₂ (mem_Ioc.mp hn).2 (primitive det n).1
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h₃
    exact combine hl hdt hb hbt h₂ h₁ (mem_Ioc.mp hn).2 (primitive det n).2
  · intro x y
    rw [gcd_union,gcd_image,gcd_image]
    exact RationalFan.exactMeet hk det x y

end Erdos677.RationalCone
