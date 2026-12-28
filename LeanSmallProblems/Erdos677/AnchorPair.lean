module

public import LeanSmallProblems.Erdos677.AnchorShear

/-!
# 两条辅助曲线的公共格点、另一个点和取值公因数

非零结式是几何假设。无需提供消元恒等式、次数估计或简单格点处的整除证明。
-/

@[expose] public section
namespace Erdos677.AnchorPair
open Polynomial Finset Packets AnchorContent AnchorProjection AnchorDivision AnchorShear
open scoped Polynomial.Bivariate
variable {P Q : ℤ[X][Y]} {a b k m n : ℕ} {z : ℕ × ℕ} {S : Finset (ℕ × ℕ)}

noncomputable def elim (P Q : ℤ[X][Y]) (a b : ℕ) : ℤ[X][Y] :=
  resultant (shear P) (shear Q) a b

def hits (P : ℤ[X][Y]) (z : ℕ × ℕ) := P.evalEval (-(z.1 : ℤ)) (-(z.2 : ℤ)) = 0

theorem cell_value (hp : hits P z) (m n : ℕ) :
    cell m n z ∣ (P.evalEval (m : ℤ) (n : ℤ)).natAbs := by
  let d : ℤ := cell m n z
  let x := -(z.1 : ℤ)
  let y := -(z.2 : ℤ)
  have hx : d ∣ (m : ℤ) - x := by
    simp only [x,sub_neg_eq_add,← Nat.cast_add,d]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hy : d ∣ (n : ℤ) - y := by
    simp only [y,sub_neg_eq_add,← Nat.cast_add,d]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have he : C d ∣ C (n : ℤ) - C y := by rw [← map_sub]; exact map_dvd C hy
  have h₁ := hx.trans (sub_dvd_eval_sub _ _ (P.eval (C (n : ℤ))))
  have h₂ := map_dvd (evalRingHom x) (he.trans (sub_dvd_eval_sub _ _ P))
  change P.evalEval x y = 0 at hp
  rw [map_sub] at h₂
  change (C d).eval x ∣ P.evalEval x (n : ℤ) - P.evalEval x y at h₂
  rw [eval_C,hp,sub_zero] at h₂
  have ht : d ∣ P.evalEval (m : ℤ) (n : ℤ) := by
    simpa only [evalEval,sub_add_cancel] using dvd_add h₁ h₂
  simpa [d] using Int.natAbs_dvd_natAbs.mpr ht

theorem root_factor (hp : bound a P) (hq : bound b Q) (hab : a ≠ 0 ∨ b ≠ 0)
    (hpz : hits P z) (hqz : hits Q z) : part z ∣ elim P Q a b := by
  obtain ⟨A,B,he⟩ := AnchorResultant.combine (total hp) (total hq) hab (root z) (C (-z.2 : ℤ))
  unfold hits at hpz hqz
  rw [fixed,fixed,hpz,hqz,map_zero,zero_mul,zero_mul,
    add_zero] at he
  exact dvd_iff_isRoot.mpr he.symm

theorem at_point (hp : bound a P) (hq : bound b Q) (hab : a ≠ 0 ∨ b ≠ 0) (m n : ℕ) :
    ∃ A B : ℤ[X], C (P.evalEval (m : ℤ) (n : ℤ)) * A + C (Q.evalEval (m : ℤ) (n : ℤ)) * B =
      (elim P Q a b).eval (line m n) := by
  obtain ⟨A,B,he⟩ := AnchorResultant.combine (total hp) (total hq) hab (line m n) (C n)
  rw [candidate,candidate] at he
  exact ⟨A,B,he⟩

theorem complete (hp : bound a P) (hq : bound b Q) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : elim P Q a b ≠ 0) (hpz : ∀ z ∈ S, hits P z) (hqz : ∀ z ∈ S, hits Q z)
    (hc : a * b ≤ S.card) :
    S.card = a * b ∧ elim P Q a b = C (elim P Q a b).leadingCoeff * block S (fun _ ↦ 1) := by
  have hr : ∀ z ∈ S, part z ^ 1 ∣ elim P Q a b := fun z hz ↦
    by rw [pow_one]; exact root_factor hp hq hab (hpz z hz) (hqz z hz)
  have hd : (elim P Q a b).natDegree ≤ a * b := AnchorResultant.degree (total hp) (total hq)
  obtain ⟨hh,he⟩ := saturated (r := fun _ ↦ 1) hr hne (by simpa using hd.trans hc)
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  exact ⟨by omega,he⟩

theorem gcd_at_point (hp : bound a P) (hq : bound b Q) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : elim P Q a b ≠ 0) (hpz : ∀ z ∈ S, hits P z) (hqz : ∀ z ∈ S, hits Q z)
    (hc : a * b ≤ S.card) (hs : S ⊆ grid k) (m n j : ℕ) :
    ∃ w : ℕ, (P.evalEval (m : ℤ) (n : ℤ)).natAbs.gcd (Q.evalEval (m : ℤ) (n : ℤ)).natAbs =
      (∏ z ∈ S, packet m n k z) * w ∧
      w ∣ ((elim P Q a b).leadingCoeff.coeff j).natAbs * Nat.lcmUpto k ^ S.card := by
  obtain ⟨A,B,he⟩ := at_point hp hq hab m n
  rw [(complete hp hq hab hne hpz hqz hc).2,eval_mul,eval_C,specialize] at he
  have hv (F : ℤ[X][Y]) (h : ∀ z ∈ S, hits F z) :
      ∀ z ∈ S, packet m n k z ^ 1 ∣ (F.evalEval (m : ℤ) (n : ℤ)).natAbs := by
    intro z hz
    rw [pow_one]
    exact (packet_dvd m n k z).trans (cell_value (h z hz) m n)
  simpa using sandwich (r := fun _ ↦ 1) le_rfl hs (hv P hpz) (hv Q hqz) he j

theorem no_extra (hp : bound a P) (hq : bound b Q) (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : elim P Q a b ≠ 0) (hpz : ∀ z ∈ S, hits P z) (hqz : ∀ z ∈ S, hits Q z)
    (hc : a * b ≤ S.card) (hs : S ⊆ grid k)
    (hx : P.evalEval (m : ℤ) (n : ℤ) = 0) (hy : Q.evalEval (m : ℤ) (n : ℤ) = 0) : False := by
  obtain ⟨A,B,he⟩ := at_point hp hq hab m n
  rw [hx,hy,map_zero,zero_mul,zero_mul,add_zero,
    (complete hp hq hab hne hpz hqz hc).2,eval_mul,eval_C,specialize] at he
  refine (mul_ne_zero (leadingCoeff_ne_zero.mpr hne) (prod_ne_zero_iff.mpr ?_)) he.symm
  intro z hz
  apply pow_ne_zero
  have hi := (mem_Ioc.mp (mem_product.mp (hs hz)).1).1
  intro h
  have hh := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h
  simp [line] at hh
  omega

end Erdos677.AnchorPair
