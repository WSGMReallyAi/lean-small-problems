module

public import LeanSmallProblems.Erdos677.SquareOmit
public import LeanSmallProblems.Erdos677.SymbolOverlap

/-!
# 一个整步的乘积区间与有理幂

省略集在知道晚段起点之前选好。整步检验把晚段损耗固定在 b 的值。
-/

@[expose] public section
namespace Erdos677.SquareStep
open Period SquareOmit Finset

variable {a b k r A B v Q : ℕ}

def power (r A B : ℕ) := ∃ u v : ℕ, 0 < v ∧ u.Coprime v ∧ A * v ^ r = B * u ^ r

theorem reflexive (r A : ℕ) : power r A A := ⟨1,1,by omega,by simp,rfl⟩

theorem of_square (hA : 0 < A) (hB : 0 < B) (h : IsSquare (A * B)) : power 2 A B := by
  let g := A.gcd B
  have hg := Nat.gcd_pos_of_pos_left B hA
  have ha : A = g * (A / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hb : B = g * (B / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hc : (A / g).Coprime (B / g) := Nat.coprime_div_gcd_div_gcd hg
  have h₁ : 0 < A / g := Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left _ _)) hg
  have h₂ : 0 < B / g := Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right _ _)) hg
  have ht : IsSquare (A / g * (B / g)) := by
    apply (SquareKernel.cancel (show 0 < g from hg)).mp
    rwa [sq,mul_mul_mul_comm,← ha,← hb]
  obtain ⟨u,hu⟩ := SquareKernel.coprime_left h₁ ht hc
  rw [mul_comm] at ht
  obtain ⟨v,hv⟩ := SquareKernel.coprime_left h₂ ht hc.symm
  rw [hu,hv] at hc
  refine ⟨u,v,Nat.pos_of_ne_zero (by intro he; rw [hv,he,zero_mul] at h₂; omega),
    (hc.of_dvd_left (dvd_mul_right _ _)).of_dvd_right (dvd_mul_right _ _),?_⟩
  rw [sq,sq,← hu,← hv]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < g from hg)
  rw [mul_left_comm g A,mul_left_comm g B,← hb,← ha,mul_comm]

theorem binomial (v r : ℕ) : (v + r) * v ^ r ≤ v * (v + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := Nat.mul_le_mul_right (v + 1) ih
    rw [pow_succ,pow_succ]
    nlinarith only [h,Nat.zero_le (r * v ^ r)]

/-- 严格升高时，约分后的分子过大，不能整除 Q。 -/
theorem rigid (hr : 0 < r) (hB : 0 < B) (hQ : 0 < Q)
    (hp : power r A B) (hd : A ∣ Q * B) (hs : k ^ r * Q ≤ (r * (b + 1)) ^ r)
    (hl : B ≤ A) (hu : (b + 1) * A < (b + 1 + k) * B) : A = B := by
  by_contra hn
  have hlt : B < A := lt_of_le_of_ne hl (Ne.symm hn)
  obtain ⟨u,v,hv,hc,he⟩ := hp
  have hvu : v < u := by
    by_contra! h
    have hh := (Nat.mul_le_mul_left B (Nat.pow_le_pow_left h r)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlt (pow_pos hv r))
    exact hh.ne he.symm
  have hd' : u ^ r ∣ Q * v ^ r := by
    apply Nat.dvd_of_mul_dvd_mul_left hB
    rw [← he,← mul_assoc,mul_comm B Q]
    exact Nat.mul_dvd_mul hd dvd_rfl
  have hd'' : u ^ r ∣ Q := ((hc.pow_left r).pow_right r).dvd_of_dvd_mul_right hd'
  have hk : k * u ≤ r * (b + 1) := by
    apply (Nat.pow_le_pow_iff_left hr.ne').mp
    rw [mul_pow]
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd hQ hd'')).trans hs
  have h₁ : (b + 1) * u ^ r < (b + 1 + k) * v ^ r := by
    apply Nat.lt_of_mul_lt_mul_left (a := B)
    rw [mul_left_comm B,← he]
    exact lt_of_eq_of_lt (by ring)
      ((Nat.mul_lt_mul_of_pos_right hu (pow_pos hv r)).trans_eq (by ring))
  have h₂ := (binomial v r).trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_left hvu r))
  have h₃ := (Nat.mul_le_mul_left k hvu.le).trans hk
  nlinarith only [Nat.mul_le_mul_left (b + 1) h₂,Nat.mul_lt_mul_of_pos_left h₁ hv,
    Nat.mul_le_mul_right (v ^ r) h₃]

def step (a b k : ℕ) :=
  loss a k * prodI b k ≤ loss b k * prodI a k ∧
  loss b k * prodI a k < loss a k * prodI (b + 1) k

theorem step_iff (a b k : ℕ) : step a b k ↔
    lcmInterval b k ≤ lcmInterval a k ∧
    (b + 1) * lcmInterval a k < (b + 1 + k) * lcmInterval b k := by
  unfold step
  have hf := Nat.mul_pos (loss_pos a k) (loss_pos b k)
  constructor
  · rintro ⟨h₁,h₂⟩
    have h₃ := Nat.mul_lt_mul_of_pos_right h₂ (show 0 < b + 1 by omega)
    rw [mul_assoc (loss a k),SymbolOverlap.shift] at h₃
    rw [← recover a k,← recover b k] at h₁ h₃
    exact ⟨Nat.le_of_mul_le_mul_left (by convert h₁ using 1 <;> ring) hf,
      Nat.lt_of_mul_lt_mul_left (a := loss a k * loss b k) (by convert h₃ using 1 <;> ring)⟩
  · rintro ⟨h₁,h₂⟩
    constructor
    · rw [← recover a k,← recover b k]
      convert Nat.mul_le_mul_left (loss a k * loss b k) h₁ using 1 <;> ring
    · apply Nat.lt_of_mul_lt_mul_right (a := b + 1)
      rw [mul_assoc (loss a k),SymbolOverlap.shift,← recover a k,← recover b k]
      convert Nat.mul_lt_mul_of_pos_left h₂ hf using 1 <;> ring

theorem exact_test (a : ℕ) (hr : 0 < r) (hk : r ≤ k) :
    ∃ S : Finset ℕ, S.card = r ∧ S ⊆ Ioc a (a + k) ∧ ∀ b, a + k ≤ b →
      (lcmInterval a k = lcmInterval b k ↔
        step a b k ∧ power r (lcmInterval a k) (lcmInterval b k) ∧
          covered a k S (lcmInterval b k)) := by
  obtain ⟨S,hs,hi,Q,hq,hc,hd⟩ := bounded a hk
  refine ⟨S,hs,hi,fun b hb => ⟨?_,?_⟩⟩
  · intro he
    rw [step_iff,← he]
    refine ⟨⟨le_rfl,Nat.mul_lt_mul_of_pos_right (by omega) (lcmInterval_pos _ _)⟩,
      reflexive _ _,?_⟩
    intro i hii _
    exact dvd_lcmInterval (mem_Ioc.mp hii).1 (mem_Ioc.mp hii).2
  · rintro ⟨hy,hp,he⟩
    obtain ⟨h₁,h₂⟩ := (step_iff _ _ _).mp hy
    exact rigid hr (lcmInterval_pos _ _) hq hp (hd _ (Signal.base_dvd _ _) he)
      (hc.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)) h₁ h₂

end Erdos677.SquareStep
