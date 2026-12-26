module

public import LeanSmallProblems.Erdos677.WindowCover

/-!
# 三列条带恢复一整段反向模数

同一条反对角线的两个相邻格，分母分别整除相邻的两个右侧因子。
将两个整除式乘回后相减即可恢复这条反对角线的完整模数。
-/

@[expose] public section
namespace Erdos677.ThinCover
open Finset

def modulus (m n i j : ℕ) := (m + i + (n + j)) / Nat.gcd (m + i) (n + j)

def strip (k : ℕ) := (Ioc 0 k) ×ˢ (Ioc 0 3)

theorem mem_strip {k : ℕ} {ij : ℕ × ℕ} :
    ij ∈ strip k ↔ ij.1 ∈ Ioc 0 k ∧ ij.2 ∈ Ioc 0 3 := mem_product

theorem subset {k : ℕ} (hk : 3 ≤ k) : strip k ⊆ (Ioc 0 k) ×ˢ (Ioc 0 k) := by
  intro ij h
  obtain ⟨hx,hy⟩ := mem_strip.mp h
  exact mem_product.mpr ⟨hx,mem_Ioc.mpr ⟨(mem_Ioc.mp hy).1,(mem_Ioc.mp hy).2.trans hk⟩⟩

variable {m n k W i j : ℕ}

theorem lift (h : modulus m n i j ∣ W) : m + i + (n + j) ∣ (n + j) * W := by
  have hd := Nat.dvd_add (Nat.gcd_dvd_left (m+i) (n+j)) (Nat.gcd_dvd_right _ _)
  have hu := Nat.mul_dvd_mul (Nat.gcd_dvd_right (m+i) (n+j)) h
  rwa [modulus,Nat.mul_div_cancel' hd] at hu

theorem adjacent (h : modulus m n (i + 1) j ∣ W) (h' : modulus m n i (j + 1) ∣ W) :
    m + i + (n + (j + 1)) ∣ W := by
  have hx := lift h
  rw [show m + (i + 1) + (n + j) = m + i + (n + (j + 1)) by omega] at hx
  have ht := Nat.dvd_sub (lift h') hx
  rwa [← Nat.sub_mul,show n + (j + 1) - (n + j) = 1 by omega,one_mul] at ht

/-- 每条目标反对角线只使用两个相邻格。 -/
theorem recover_two (hk : 3 ≤ k)
    (h : ∀ i ∈ Ioc 0 k, modulus m n i 2 ∣ W)
    (h₁ : ∀ i ∈ Ioc 0 k, i < k → modulus m n (i + 1) 1 ∣ W)
    (h₃ : modulus m n (k - 1) 3 ∣ W) :
    lcmInterval (m + n + 2) k ∣ W := by
  apply Finset.lcm_dvd
  intro t ht
  rw [mem_Ioc] at ht
  change t ∣ W
  let i := t - (m + n + 2)
  have hi : i ∈ Ioc 0 k := mem_Ioc.mpr (by unfold i; omega)
  by_cases hl : i < k
  · have he : t = m + i + (n + (1 + 1)) := by unfold i; omega
    rw [he]
    exact adjacent (h₁ i hi hl) (h i hi)
  · have he : t = m + (k - 1) + (n + (2 + 1)) := by unfold i at hl; omega
    have h₂ := h k (mem_Ioc.mpr (by omega))
    rw [he]
    apply adjacent _ h₃
    rwa [show k - 1 + 1 = k by omega]

theorem recover (hk : 3 ≤ k) (h : ∀ ij ∈ strip k, modulus m n ij.1 ij.2 ∣ W) :
    lcmInterval (m + n + 2) k ∣ W := by
  apply recover_two hk
  · exact fun i hi ↦ h (i,2) (mem_strip.mpr ⟨hi,mem_Ioc.mpr (by dsimp; omega)⟩)
  · exact fun i _ ht ↦ h (i+1,1) (mem_strip.mpr
      ⟨mem_Ioc.mpr (by dsimp; omega),mem_Ioc.mpr (by dsimp; omega)⟩)
  · exact h (k-1,3) (mem_strip.mpr ⟨mem_Ioc.mpr (by dsimp; omega),mem_Ioc.mpr (by dsimp; omega)⟩)

def twin (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 (k - 1)) ×ˢ {2}) ∪ ((Ioc 1 k) ×ˢ {1})

theorem twin_subset : twin k ⊆ (Ioc 0 k) ×ˢ (Ioc 0 2) := by
  rintro ⟨i,j⟩ h
  simp only [twin,mem_union,mem_product,mem_singleton,mem_Ioc] at h ⊢
  omega

theorem twin_recover (hk : 2 ≤ k) (h : ∀ ij ∈ twin k, modulus m n ij.1 ij.2 ∣ W) :
    lcmInterval (m + n + 2) (k - 1) ∣ W := by
  apply Finset.lcm_dvd
  intro t ht
  rw [mem_Ioc] at ht
  let i := t - (m + n + 2)
  have he : t = m + i + (n + (1 + 1)) := by unfold i; omega
  change t ∣ W
  rw [he]
  apply adjacent
  · have hi : i + 1 ∈ Ioc 1 k := mem_Ioc.mpr (by unfold i; omega)
    exact h (i+1,1) (mem_union.mpr (Or.inr (mem_product.mpr ⟨hi,mem_singleton_self _⟩)))
  · have hi : i ∈ Ioc 0 (k-1) := mem_Ioc.mpr (by unfold i; omega)
    exact h (i,2) (mem_union.mpr (Or.inl (mem_product.mpr ⟨hi,mem_singleton_self _⟩)))

def thin (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc 0 k) ×ˢ {2}) ∪ ((Ioc 1 k) ×ˢ {1}) ∪ {(k-1,3)}

theorem thin_subset (hk : 3 ≤ k) : thin k ⊆ strip k := by
  rintro ⟨i,j⟩ h
  simp only [thin,strip,mem_union,mem_product,mem_singleton,mem_Ioc,Prod.mk.injEq] at h ⊢
  omega

theorem thin_recover (hk : 3 ≤ k) (h : ∀ ij ∈ thin k, modulus m n ij.1 ij.2 ∣ W) :
    lcmInterval (m + n + 2) k ∣ W := by
  apply recover_two hk
  · intro i hi
    exact h (i,2) (by
      simp only [thin,mem_union,mem_product,mem_singleton]
      exact Or.inl (Or.inl ⟨hi,trivial⟩))
  · intro i hi hl
    rw [mem_Ioc] at hi
    have hi' : i + 1 ∈ Ioc 1 k := mem_Ioc.mpr (by omega)
    exact h (i+1,1) (by
      simp only [thin,mem_union,mem_product,mem_singleton]
      exact Or.inl (Or.inr ⟨hi',trivial⟩))
  · exact h (k-1,3) (by simp [thin])

theorem modulus_dvd (m n i j : ℕ) : modulus m n i j ∣ m + i + (n + j) :=
  Nat.div_dvd_of_dvd (Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))

theorem twin_lcm (m n : ℕ) (hk : 2 ≤ k) :
    (twin k).lcm (fun ij ↦ modulus m n ij.1 ij.2) = lcmInterval (m + n + 2) (k - 1) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    rintro ⟨i,j⟩ h
    simp only [twin,mem_union,mem_product,mem_Ioc,mem_singleton] at h
    exact (modulus_dvd m n i j).trans (dvd_lcmInterval (by omega) (by omega))
  · exact twin_recover hk (fun _ h ↦ Finset.dvd_lcm h)

theorem thin_lcm (m n : ℕ) (hk : 3 ≤ k) :
    (thin k).lcm (fun ij ↦ modulus m n ij.1 ij.2) = lcmInterval (m + n + 2) k := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    rintro ⟨i,j⟩ h
    simp only [thin,mem_union,mem_product,mem_Ioc,mem_singleton,Prod.mk.injEq] at h
    exact (modulus_dvd m n i j).trans (dvd_lcmInterval (by omega) (by omega))
  · exact thin_recover hk (fun _ h ↦ Finset.dvd_lcm h)

private lemma apart (k h : ℕ) :
    Disjoint ((Ioc 0 h) ×ˢ ({2} : Finset ℕ)) ((Ioc 1 k) ×ˢ {1}) := by
  rw [Finset.disjoint_left]
  rintro ⟨i,j⟩
  simp only [mem_product,mem_singleton]
  omega

theorem twin_card (k : ℕ) : #(twin k) = 2 * (k - 1) := by
  rw [twin,card_union_of_disjoint (apart k (k-1))]
  simp only [card_product,card_singleton,mul_one,Nat.card_Ioc,Nat.sub_zero]
  omega

theorem thin_card (hk : 0 < k) : #(thin k) = 2 * k := by
  have h : Disjoint (((Ioc 0 k) ×ˢ ({2} : Finset ℕ)) ∪ ((Ioc 1 k) ×ˢ {1})) {(k-1,3)} := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j⟩
    simp only [mem_union,mem_product,mem_singleton,Prod.mk.injEq]
    omega
  rw [thin,card_union_of_disjoint h,card_union_of_disjoint (apart k k)]
  simp only [card_product,card_singleton,mul_one,Nat.card_Ioc,Nat.sub_zero]
  omega

end Erdos677.ThinCover
