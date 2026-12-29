module

public import LeanSmallProblems.Erdos677.ReturnClass

/-!
# 每个标号都能在覆盖给定整数的窗口中出现

不要求覆盖时各指数恰好相等。若要求精确匹配，取值范围见 PascalPack。
-/

@[expose] public section
namespace Erdos677.ReturnLabel
open Finset PascalPeak PascalRoom

variable {k r p h G Q : ℕ}

theorem room_eq (hk : 0 < k) (hp : p.Prime) (N : ℕ) :
    room k p N = N - k.factorization p := by
  induction N with
  | zero => simp [room]
  | succ n ih =>
    unfold room at ih ⊢
    rw [sum_Ioc_succ_top (Nat.zero_le _),ih]
    simp only [hp.pow_dvd_iff_le_factorization hk.ne']
    split <;> omega

theorem layers (hp : p.Prime) (r : ℕ) :
    (budget r).factorization p = room (r+1) p (Nat.log p (r+1)) := by
  have hd : r + 1 ∣ Nat.lcmUpto (r + 1) := Cross.upto (Nat.succ_pos r) le_rfl
  rw [budget,Nat.factorization_div hd,Finsupp.tsub_apply,Nat.factorization_lcmUpto _ hp,
    room_eq (Nat.succ_pos _) hp]

theorem unrestricted (hh : h ∣ budget r) : ∃ b, top b r = h := by
  have ht := PascalPack.positive r
  have hv := Nat.pos_of_dvd_of_pos hh ht
  let S := (budget r).primeFactors
  have hs : ∀ p ∈ S, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have he : ∀ p ∈ S, ∃ n i : ℕ, ∀ y, y ≡ n [MOD p^i] →
      (top y r).factorization p = h.factorization p := by
    intro p hp
    have h₁ := hs p hp
    have hd := (Nat.factorization_prime_le_iff_dvd hv.ne' ht.ne').mpr hh p h₁
    have hw := layers h₁ r
    obtain ⟨n,_,hn⟩ := fill h₁.two_le
      (show (budget r).factorization p - h.factorization p ≤ room (r+1) p (Nat.log p (r+1))
       from hw ▸ Nat.sub_le _ _)
    refine ⟨n,Nat.log p (r+1),fun y hy => ?_⟩
    have hy' := top_balance h₁ y r
    rw [keep hy,hn] at hy'
    omega
  obtain ⟨b,_,hb⟩ := ShiftGlue.lift hs (fun p y =>
    (top y r).factorization p = h.factorization p) he 0
  refine ⟨b,Nat.eq_of_factorization_eq (top_pos _ _).ne' hv.ne' ?_⟩
  intro p
  by_cases hp : Nat.Prime p
  · by_cases hm : p ∈ S
    · exact hb p hm
    have hn : ¬p ∣ budget r := fun h => hm (Nat.mem_primeFactors.mpr ⟨hp,h,ht.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hn (h.trans (top_dvd b r))),
      Nat.factorization_eq_zero_of_not_dvd (fun h => hn (h.trans hh))]
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

theorem covers (hG : 0 < G) (H : ℕ) :
    (∃ y, H ≤ y ∧ G ∣ lcmInterval y (r + 1) ∧ top y r = h) ↔ h ∣ budget r := by
  constructor
  · rintro ⟨y,_,_,rfl⟩
    exact top_dvd _ _
  intro hh
  obtain ⟨b,hb⟩ := unrestricted hh
  obtain ⟨y,hy,hc,hd⟩ := ReturnClass.phase (Nat.succ_pos r) hG b H
  have he := Period.periodic (k := r+1)
    (hc.of_dvd (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le _ _)))
  refine ⟨y,hy,hd,?_⟩
  rw [← hb,top,top,he]

/-- 在已知标号的相位上，覆盖等价于二项式系数的整除。 -/
theorem choose_iff (a b r : ℕ) :
    lcmInterval a (r + 1) ∣ lcmInterval b (r + 1) ↔
      lcmInterval a (r + 1) / ((r + 1) * top b r) ∣ (b + r + 1).choose (r + 1) := by
  have hd : (r + 1) * top b r ∣ lcmInterval a (r + 1) := by
    have h₁ : r + 1 ∣ Nat.lcmUpto (r + 1) := Cross.upto (Nat.succ_pos r) le_rfl
    exact ((Nat.dvd_div_iff_mul_dvd h₁).mp (top_dvd b r)).trans (Signal.base_dvd _ _)
  rw [Nat.div_dvd_iff_dvd_mul hd (Nat.mul_pos (Nat.succ_pos r) (top_pos _ _)),
    ← PascalPeak.split b r,den]
  rw [mul_right_comm (r + 1) ((b + r + 1).choose (r + 1)) (top b r)]

end Erdos677.ReturnLabel
