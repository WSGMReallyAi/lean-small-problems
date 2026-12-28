module

public import LeanSmallProblems.Erdos677.ProjectionCap

/-!
# 直线标号上的抛物线权重

行、列读二阶矩。正反窗口读截断的二次函数。保留离散平方和中的线性项。
-/

@[expose] public section
namespace Erdos677.ParabolicWindow
open Finset Real ProjectionCap Packets
noncomputable section
variable {m n k a b B D N : ℕ}

theorem squares (ha : a ≤ b) (c : ℝ) :
    ∑ i ∈ Ioc a b, ((i : ℝ)-c)^2 =
      ((b:ℝ)-a) * ((((a:ℝ)+b+1)/2-c)^2 + (((b:ℝ)-a)^2-1)/12) := by
  induction b, ha using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [show Ioc a (b+1) = insert (b+1) (Ioc a b) by ext; simp; omega,
      sum_insert (by simp), ih]
    push_cast
    ring

def cap (R c : ℝ) (i : ℕ) := max (R^2 - (i-c)^2) 0

theorem cap_peaked (R c : ℝ) : peaked (cap R c) := by
  intro i j l hij hjl
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  have hjl' : (j:ℝ) ≤ l := by exact_mod_cast hjl
  rcases le_total (j:ℝ) c with h|h
  · refine (min_le_left _ _).trans (max_le_max ?_ le_rfl)
    exact sub_le_sub le_rfl (by nlinarith)
  · refine (min_le_right _ _).trans (max_le_max ?_ le_rfl)
    exact sub_le_sub le_rfl (by nlinarith)

theorem cap_sum (ha : a ≤ b) {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    ∑ i ∈ Ioc a b, cap R c i ≤ 4*R^3/3 + ((b:ℝ)-a)/12 := by
  let t := (Ioc a b).filter fun (i : ℕ) ↦ (0:ℝ) ≤ R^2 - (i-c)^2
  have he : ∃ l v, a ≤ l ∧ l ≤ v ∧ v ≤ b ∧ t = Ioc l v := by
    apply segment (f := fun i ↦ R^2 - (i-c)^2) (a := a) (b := b) _ 0 |>.imp
    · intro u hu
      simpa [max_eq_right ha, t] using hu
    intro i j l hij hjl
    have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
    have hjl' : (j:ℝ) ≤ l := by exact_mod_cast hjl
    rcases le_total (j:ℝ) c with h|h
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  obtain ⟨l,v,hl,hv,hb,ht⟩ := he
  have hs : ∑ i ∈ Ioc a b, cap R c i = ∑ i ∈ Ioc l v, (R^2 - (i-c)^2) := by
    rw [← ht, ← sum_subset (show t ⊆ Ioc a b from filter_subset _ _) (by
      intro i hi hn
      exact max_eq_right (le_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨hi,h⟩)))]
    exact sum_congr rfl fun _ hi ↦ max_eq_left (mem_filter.mp hi).2
  rw [hs, sum_sub_distrib, squares hv, sum_const, nsmul_eq_mul, Nat.card_Ioc,
    Nat.cast_sub hv]
  have h₁ : (a:ℝ) ≤ l := by exact_mod_cast hl
  have h₂ : (l:ℝ) ≤ v := by exact_mod_cast hv
  have h₃ : (v:ℝ) ≤ b := by exact_mod_cast hb
  have h₄ := sub_nonneg.mpr h₂
  have hx := mul_nonneg (sq_nonneg ((v:ℝ)-l-2*R)) (show 0 ≤ (v:ℝ)-l+4*R by linarith)
  have hy := mul_nonneg h₄ (sq_nonneg (((l:ℝ)+v+1)/2-c))
  linarith

theorem cap_bound (hk : 0 < k) (hB : k ≤ B) (ha : a ≤ b) (hb : b ≤ D * B)
    (Y : ℕ → ℕ)
    (hy : ∀ z ∈ N.primeFactors, Y z ∈ Ioc a b ∧ atom N z ∣ Y z)
    {R : ℝ} (hR : 0 ≤ R) (c : ℝ) :
    ∑ z ∈ N.primeFactors, (R^2 - ((Y z:ℝ)-c)^2) * wt N z ≤
      (4*R^3/3 + ((b:ℝ)-a)/12) * height B k + R^2 * (D * (k : ℝ)) := by
  have hlog := height_nonneg hk hB
  have hs := weighted hk (hk.trans_le hB) ha hb Y hy (cap R c)
    (cap_peaked R c) (sq_nonneg R) (fun i _ ↦ ⟨le_max_right _ _,
      max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg _)⟩)
  refine le_trans (sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right (le_max_left _ _)
    (wt_nonneg N hz)) (hs.trans (add_le_add ?_ le_rfl))
  apply mul_le_mul_of_nonneg_right _ hlog
  exact cap_sum ha hR c

theorem row_bound (hk : 0 < k) (hm : k ≤ m) (ha : a ≤ m)
    (Y : ℕ → ℕ) (hy : ∀ z ∈ N.primeFactors, Y z ∈ Ioc a (a + k) ∧ atom N z ∣ Y z) :
    ∑ z ∈ N.primeFactors, ((Y z:ℝ)-(a+((k:ℝ)+1)/2))^2 * wt N z ≤
      ((k:ℝ)^3-k)/12 * height m k + (k:ℝ)^3 := by
  let c := (a:ℝ) + ((k:ℝ)+1)/2
  let f := fun i : ℕ ↦ (max ((i:ℝ)-c) 0)^2
  let g := fun i : ℕ ↦ (max (c-(i:ℝ)) 0)^2
  have hf : peaked f := by
    intro i j l hij _
    refine (min_le_left _ _).trans (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub (by exact_mod_cast hij) le_rfl) le_rfl) _)
  have hg : peaked g := by
    intro i j l _ hjl
    refine (min_le_right _ _).trans (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub le_rfl (by exact_mod_cast hjl)) le_rfl) _)
  have h : ∀ i ∈ Ioc a (a+k), f i ≤ ((k:ℝ)/2)^2 ∧ g i ≤ ((k:ℝ)/2)^2 := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have hp : (a:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt h₁
    have hq : (i:ℝ) ≤ a+(k:ℝ) := by exact_mod_cast h₂
    dsimp only [f,g,c]
    constructor <;> apply pow_le_pow_left₀ (le_max_right _ _) <;>
      exact max_le (by linarith) (by positivity)
  have h₁ := weighted hk (hk.trans_le hm) (Nat.le_add_right a k)
    (show a+k ≤ 2*m by omega) Y hy f hf (sq_nonneg ((k:ℝ)/2))
    (fun i hi ↦ ⟨sq_nonneg _, (h i hi).1⟩)
  have h₂ := weighted hk (hk.trans_le hm) (Nat.le_add_right a k)
    (show a+k ≤ 2*m by omega) Y hy g hg (sq_nonneg ((k:ℝ)/2))
    (fun i hi ↦ ⟨sq_nonneg _, (h i hi).2⟩)
  have e : ∀ i, f i + g i = ((i:ℝ)-c)^2 := by
    intro i
    dsimp only [f,g]
    rcases le_total (i:ℝ) c with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (sub_nonneg.mpr h')]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h'), max_eq_right (sub_nonpos.mpr h')]
      ring
  have h₃ := add_le_add h₁ h₂
  rw [← sum_add_distrib, add_add_add_comm, ← add_mul, ← sum_add_distrib] at h₃
  simp_rw [← add_mul, e] at h₃
  rw [squares (Nat.le_add_right a k) c] at h₃
  push_cast at h₃
  dsimp [c] at h₃
  linarith

end
end Erdos677.ParabolicWindow
