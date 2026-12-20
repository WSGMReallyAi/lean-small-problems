module

public import LeanSmallProblems.Erdos677.Erase

/-!
# Erdős 677 从任意区域得到双向判据

只需知道删去部分的上界。删线数较小时可只读剩余区域，
若已经核验全矩阵乘积下界，则允许删去更多直线。
-/

@[expose] public section
namespace Erdos677.Signal
open Finset Packets Readout Period
open scoped Nat

/-- 每个删去格的互素因子都被某个标记整除。 -/
theorem covered {ι : Type*} {m n k : ℕ} {R : Finset (ℕ × ℕ)} (hs : R ⊆ grid k)
    (s : Finset ι) (f : ι → ℕ) (h : ∀ z ∈ R, ∃ i ∈ s, packet m n k z ∣ f i) :
    Overlap.mass m n k R ∣ ∏ i ∈ s, f i := by
  apply product_dvd le_rfl hs
  intro z hz
  obtain ⟨i,hi,hd⟩ := h z hz
  exact hd.trans (dvd_prod_of_mem _ hi)

theorem lines {ι : Type*} {m n k H : ℕ} {R : Finset (ℕ × ℕ)} (hs : R ⊆ grid k)
    (s : Finset ι) (a b c : ι → ℤ)
    (hp : ∀ i ∈ s, 0 < (a i * m + b i * n + c i).natAbs)
    (hu : ∀ i ∈ s, (a i * m + b i * n + c i).natAbs ≤ H)
    (h : ∀ z ∈ R, ∃ i ∈ s, a i * z.1 + b i * z.2 = c i) :
    Overlap.mass m n k R ≤ H ^ #s := by
  let f (i : ι) := (a i * m + b i * n + c i).natAbs
  apply le_trans _ (prod_le_pow_card s f H hu)
  apply Nat.le_of_dvd (prod_pos hp)
  apply covered hs s f
  intro z hz
  obtain ⟨i,hi,he⟩ := h z hz
  have hd := line_dvd (m := m) (n := n) (H := k) (a := a i) (b := b i)
    (c := c i) le_rfl (singleton_subset_iff.mpr (hs hz))
    (by intro w hw; rwa [mem_singleton.mp hw])
  exact ⟨i,hi,by simpa [f] using hd⟩

theorem deletion {m n k t : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m) (ht : 2 * t ≤ k)
    (hd : Overlap.mass m n k (grid k \ S) ≤ (3 * (m + 1)) ^ t)
    (hu : (k - 1)! * (Nat.lcmUpto k) ^ 3 * 3 ^ (2 * t) ≤ (m + 1) ^ (k - 2 * t)) :
    lcmInterval m k = lcmInterval n k ↔ evidence m n k S := by
  apply erase_uniform hs hk hm (fun _ ↦ hd)
  rw [← pow_mul,mul_comm t 2,mul_pow,← mul_assoc]
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [← pow_add,Nat.sub_add_cancel ht]

/-- 已知全矩阵达到必要下界时，删去部分只需支付一次。 -/
theorem region_test {m n k J : ℕ} {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hk : 0 < k) (hm : n + k ≤ m)
    (hd : Overlap.mass m n k (grid k \ S) ≤ J)
    (hu : (k - 1)! * (Nat.lcmUpto k) ^ 3 * J ≤ prodI m k) :
    lcmInterval m k = lcmInterval n k ↔
      large m n k ∧ coef n m k < coef m n k ∧ fits m n k S (coef n m k) (coef m n k) := by
  refine ⟨fun h ↦ ⟨large_of_eq hk h,strict hk hm h,whole hs ((exact_ratio m n k).mp h)⟩,?_⟩
  rintro ⟨hl,hab,hf⟩
  suffices hh : Nat.lcmUpto k * coef m n k ≤ Overlap.mass m n k S from
    (test hs hk hm hh).mpr ⟨hl,hab,hf⟩
  let L := Nat.lcmUpto k
  have hL : 0 < L := Nat.lcmUpto_pos _
  have hJ := (show 0 < Overlap.mass m n k (grid k \ S) from
    prod_pos (fun _ hz ↦ packet_pos _ _ _ (mem_sdiff.mp hz).1)).trans_le hd
  have he : total m n k = Overlap.mass m n k (grid k \ S) * Overlap.mass m n k S := by
    rw [total,← Overlap.apart (t := S),inter_eq_right.mpr hs]
  unfold large at hl
  rw [he] at hl
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos (k - 1)) hL) hJ)
  calc
    _ ≤ (k - 1)! * L * J * (L * L) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (coef_le hk hm))
    _ = (k - 1)! * L ^ 3 * J := by ring
    _ ≤ _ := hu
    _ ≤ _ := hl
    _ ≤ (k - 1)! * (J * Overlap.mass m n k S) * L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd))
    _ = _ := by ring

end Erdos677.Signal
