module

public import LeanSmallProblems.Erdos677.RationalCone
public import LeanSmallProblems.Erdos677.RationalGrowth

/-!
# 在给定区间对的相交带中实现无零差的精确恢复
-/

@[expose] public section
namespace Erdos677.RationalStrip
open Finset RationalRead RationalCone RationalHeight Alignment.Sieve

variable {x y k u v : ℕ}

/-- 位于带内的一条窄缝。真实的所有差都严格同号。 -/
def strip (x y k u v : ℕ) :=
  v * y < u * (x + k) ∧ u * (x + k) < v * (y + 1)

lemma bandOf (hk : 0 < k) (h : strip x y k u v) : band x y k u v := by
  exact ⟨(Nat.mul_le_mul_left _ (Nat.le_add_right x k)).trans
    (h.2.le.trans (Nat.mul_le_mul_left _ (by omega))),h.1.le⟩

lemma positive (h : strip x y k u v) : 0 < line x y k u v := by
  apply Nat.pos_of_ne_zero
  rw [line,ne_eq,Finset.lcm_eq_zero_iff]
  rintro ⟨⟨i,j⟩,hz,hd⟩
  have hi := (mem_Ioc.mp (mem_product.mp hz).1).2
  have hj := (mem_Ioc.mp (mem_product.mp hz).2).1
  have ht : u * i < v * j :=
    (Nat.mul_le_mul_left u hi).trans_lt (h.2.trans_le (Nat.mul_le_mul_left v hj))
  have he : (↑(v * j) : ℤ) - ↑(u * i) = 0 := Int.natAbs_eq_zero.mp hd
  omega

theorem realize (hk : 0 < k) (x y : ℕ) :
    ∃ F : Finset (ℕ × ℕ), F.card ≤ 16 * k ^ 2 ∧
      (∀ z ∈ F, 0 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧
        z.2 ≤ 2 * (2 * (x + k) + 1) * (8 * k ^ 2 + 1) ∧
        strip x y k z.1 z.2 ∧ band x y k z.1 z.2 ∧ 0 < line x y k z.1 z.2) ∧
      ∀ s t, F.gcd (fun z => line s t k z.1 z.2) = common s t k := by
  let X : ℝ := ↑(x + k)
  have hX : 0 < X := by unfold X; positivity
  have hw : 2 < (((y : ℝ) + 1) / X - y / X) * (↑(2 * (x + k) + 1 : ℕ) : ℝ) := by
    rw [← sub_div, div_mul_eq_mul_div,lt_div_iff₀ hX]
    unfold X
    push_cast
    linarith
  obtain ⟨F,hf,hg,he⟩ := uniform hk (by positivity) hw
  refine ⟨F,hf,?_,he⟩
  rintro ⟨u,v⟩ hz
  obtain ⟨hu,hv,hc,hb,h₁,h₂⟩ := hg (u,v) hz
  change (y : ℝ) / X * v < u at h₁
  change (u : ℝ) < ((y : ℝ) + 1) / X * v at h₂
  rw [div_mul_eq_mul_div,div_lt_iff₀ hX,mul_comm (y : ℝ)] at h₁
  rw [div_mul_eq_mul_div,lt_div_iff₀ hX,mul_comm ((y : ℝ) + 1)] at h₂
  unfold X at h₁ h₂
  have hh : strip x y k u v := ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  exact ⟨hu,hv,hc,hb,hh,bandOf hk hh,positive hh⟩

/-- 每个缺失的整除量都能在严格同号的有理倍带内被发现。 -/
theorem witness (hk : 0 < k) (x y N : ℕ) :
    ¬ N ∣ common x y k ↔
      ∃ u v, 0 < u ∧ 0 < v ∧ u.Coprime v ∧ v ≤ 2 * (2 * (x + k) + 1) * (8 * k ^ 2 + 1) ∧
        strip x y k u v ∧ band x y k u v ∧ 0 < line x y k u v ∧ ¬ N ∣ line x y k u v := by
  constructor
  · obtain ⟨F,_,hf,he⟩ := realize hk x y
    intro hn
    by_contra h
    apply hn
    rw [← he x y]
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨hu,hv,hc,hb,hs,hw,hp⟩ := hf z hz
    exact Classical.byContradiction fun h₀ => h ⟨z.1,z.2,hu,hv,hc,hb,hs,hw,hp,h₀⟩
  rintro ⟨u,v,_,_,_,_,_,_,_,hd⟩ hn
  exact hd (hn.trans (lower _ _ _ _ _))

end Erdos677.RationalStrip
