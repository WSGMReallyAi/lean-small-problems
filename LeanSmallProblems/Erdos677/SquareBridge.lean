module

public import LeanSmallProblems.Erdos677.SquareStep

/-!
# 三个补集权重与省略两个位置的充要判据

两两比较会消去共同平移。三者相乘则精确保留整段的平方类。
-/

@[expose] public section
namespace Erdos677.SquareBridge
open PascalClose SquareKernel SquareWeight SquareStep SquareOmit

variable {a b r A B s u z v : ℕ}

theorem distinct (hA : 0 < A) (hB : 0 < B) (hs : 0 < s) (hz : 0 < z)
    (hu : 0 < u) (hv : 0 < v) (hi : ¬ IsSquare (s * z)) (hj : ¬ IsSquare (u * v))
    (ht : ¬ IsSquare (s * u * (z * v))) :
    ¬ IsSquare (W A B s z * W A B u v) ∧
    ¬ IsSquare (W A B s z * W A B (s * u) (z * v)) ∧
    ¬ IsSquare (W A B u v * W A B (s * u) (z * v)) := by
  unfold W
  refine ⟨?_,?_,?_⟩
  · rw [show A * B * (s * z) * (A * B * (u * v)) =
      (A * B) ^ 2 * (s * u * (z * v)) by ring,cancel (by positivity)]
    exact ht
  · rw [show A * B * (s * z) * (A * B * (s * u * (z * v))) =
      (A * B * s * z) ^ 2 * (u * v) by ring,cancel (by positivity)]
    exact hj
  · rw [show A * B * (u * v) * (A * B * (s * u * (z * v))) =
      (A * B * u * v) ^ 2 * (s * z) by ring,cancel (by positivity)]
    exact hi

def triple (a b r : ℕ) :=
  let A := lcmInterval a (r + 4)
  let B := lcmInterval b (r + 4)
  W A B (prodI (a + r) 2) (prodI (b + r) 2) *
    W A B (prodI (a + (r + 2)) 2) (prodI (b + (r + 2)) 2) *
    W A B (prodI (a + r) 4) (prodI (b + r) 4)

theorem split (a r : ℕ) :
    prodI (a + r) 4 = prodI (a + r) 2 * prodI (a + (r + 2)) 2 := by
  rw [show 4 = 2 + 2 by rfl,expand,add_assoc]

theorem joint (a b r : ℕ) : IsSquare (triple a b r) ↔
    IsSquare (lcmInterval a (r + 4) * lcmInterval b (r + 4)) := by
  unfold triple
  rw [split,split]
  exact total (lcmInterval_pos _ _) (lcmInterval_pos _ _) (prod_pos _ _) (prod_pos _ _)
    (prod_pos _ _) (prod_pos _ _)

theorem two (a r : ℕ) :
    ∃ S : Finset ℕ, S.card = 2 ∧ S ⊆ Finset.Ioc a (a + (r + 4)) ∧ ∀ b, a + (r + 4) ≤ b →
      (lcmInterval a (r + 4) = lcmInterval b (r + 4) ↔
        step a b (r + 4) ∧ IsSquare (triple a b r) ∧
          covered a (r + 4) S (lcmInterval b (r + 4))) := by
  obtain ⟨S,hs,hi,h⟩ := exact_test a (by omega : 0 < 2) (by omega : 2 ≤ r + 4)
  refine ⟨S,hs,hi,fun b hb => ?_⟩
  rw [joint]
  constructor
  · intro he
    have ⟨hy,_,hc⟩ := (h b hb).mp he
    exact ⟨hy,⟨_,by rw [he]⟩,hc⟩
  · rintro ⟨hy,hp,hc⟩
    exact (h b hb).mpr ⟨hy,of_square (lcmInterval_pos _ _) (lcmInterval_pos _ _) hp,hc⟩

end Erdos677.SquareBridge
