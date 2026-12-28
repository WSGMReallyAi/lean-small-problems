module

public import LeanSmallProblems.Erdos677.SquareWeight

/-!
# 任意长度下预选任意数目的可省略位置

选择第 i 个位置时取一个尚未使用的 ⌊k/i⌋ 的倍数。
把留下的因子与相反次序配对，控制全部省略位置的代价。
-/

@[expose] public section
namespace Erdos677.SquareOmit
open Finset

variable {a b k r d B : ℕ} {S : Finset ℕ}

def covered (a k : ℕ) (S : Finset ℕ) (B : ℕ) :=
  ∀ x ∈ Ioc a (a + k), x ∉ S → x ∣ B

theorem fresh (a : ℕ) (hd : 0 < d) (hs : S.card = r) (h : (r + 1) * d ≤ k) :
    ∃ u, (a < u * d ∧ u * d ≤ a + k) ∧ u * d ∉ S := by
  let f := fun j => (a / d + 1 + j) * d
  have hi : Function.Injective f := by
    intro i j he
    have := Nat.eq_of_mul_eq_mul_right hd he
    omega
  have hc : S.card < ((range (r + 1)).image f).card := by
    rw [card_image_of_injective _ hi,card_range,hs]; omega
  obtain ⟨y,hy,hny⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hj
  refine ⟨_,⟨?_,?_⟩,hny⟩
  · exact (Nat.div_lt_iff_lt_mul hd).mp (by omega)
  · calc
      _ = a / d * d + (j + 1) * d := by ring
      _ ≤ _ := Nat.add_le_add (Nat.div_mul_le_self _ _) ((Nat.mul_le_mul_right _ hj).trans h)

def oddProduct (r : ℕ) := ∏ i ∈ range r, (2 * i + 1)

theorem paired (r : ℕ) : oddProduct r ≤ r ^ r := by
  apply Nat.mul_self_le_mul_self_iff.mp
  unfold oddProduct
  conv_lhs => rhs; rw [← prod_range_reflect (fun i => 2 * i + 1) r]
  rw [← prod_mul_distrib,← mul_pow]
  have he : (r * r) ^ r = ∏ _ ∈ range r, r * r := by simp
  rw [he]
  apply prod_le_prod
  intro i hi
  rw [mem_range] at hi
  have hh : (2 * i + 1) + (2 * (r - 1 - i) + 1) = 2 * r := by omega
  nlinarith [sq_nonneg ((2 * i + 1 : ℤ) - r)]

theorem select (a : ℕ) (hk : r ≤ k) :
    ∃ S : Finset ℕ, S.card = r ∧ S ⊆ Ioc a (a + k) ∧
    ∃ Q, 0 < Q ∧ k ^ r * Q ≤ oddProduct r * (a + k) ^ r ∧
      ∀ B, Nat.lcmUpto k ∣ B → covered a k S B → lcmInterval a k ∣ Q * B := by
  induction r with
  | zero =>
    refine ⟨∅,rfl,empty_subset _,1,by omega,by simp [oddProduct],?_⟩
    intro B _ hc
    rw [one_mul]
    exact Finset.lcm_dvd fun i hi => hc i hi (notMem_empty _)
  | succ r ih =>
    obtain ⟨S,hs,hi,Q,hq,hc,hd⟩ := ih (by omega)
    let d := k / (r + 1)
    have hp : 0 < d := Nat.div_pos hk (by omega)
    have hl : (r + 1) * d ≤ k := Nat.mul_div_le k _
    have hu : k ≤ (2 * r + 1) * d := by
      have h₁ := Nat.mod_add_div k (r + 1)
      have h₂ := Nat.mod_lt k (by omega : 0 < r + 1)
      change k % (r + 1) + (r + 1) * d = k at h₁
      nlinarith [Nat.le_mul_of_pos_right r hp]
    obtain ⟨u,hx,hn⟩ := fresh a hp hs hl
    have h₁ : 0 < u := Nat.pos_of_ne_zero (by intro he; simp [he] at hx)
    have h₂ : k * u ≤ (2 * r + 1) * (a + k) := by
      exact (Nat.mul_le_mul_right _ hu).trans
        (by rw [mul_assoc,mul_comm d]; exact Nat.mul_le_mul_left _ hx.2)
    refine ⟨insert (u * d) S,by rw [card_insert_of_notMem hn,hs],
      insert_subset (mem_Ioc.mpr hx) hi,Q * u,Nat.mul_pos hq h₁,?_,?_⟩
    · rw [pow_succ,pow_succ,oddProduct,prod_range_succ]
      unfold oddProduct at hc
      exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul hc h₂).trans_eq (by ring))
    · intro B hB he
      have hdB : d ∣ B :=
        (Cross.upto hp (show d ≤ k from (Nat.le_mul_of_pos_left _ (by omega : 0 < r + 1)).trans
          hl)).trans hB
      rw [mul_assoc]
      apply hd (u * B) (dvd_mul_of_dvd_right hB _)
      intro i hi' hn'
      by_cases heq : i = u * d
      · rw [heq]; exact Nat.mul_dvd_mul_left _ hdB
      exact dvd_mul_of_dvd_right (he i hi' (by simp [heq,hn'])) _

theorem bounded (a : ℕ) (hk : r ≤ k) :
    ∃ S : Finset ℕ, S.card = r ∧ S ⊆ Ioc a (a + k) ∧
    ∃ Q, 0 < Q ∧ k ^ r * Q ≤ (r * (a + k)) ^ r ∧
      ∀ B, Nat.lcmUpto k ∣ B → covered a k S B → lcmInterval a k ∣ Q * B := by
  obtain ⟨S,hs,hi,Q,hq,hc,hd⟩ := select a hk
  refine ⟨S,hs,hi,Q,hq,?_,hd⟩
  rw [mul_pow]
  exact hc.trans (Nat.mul_le_mul_right _ (paired _))

end Erdos677.SquareOmit
