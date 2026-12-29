module

public import LeanSmallProblems.Erdos677.SlopeMask
public import LeanSmallProblems.Erdos677.RationalAnchor
public import LeanSmallProblems.Erdos677.RationalFour

/-!
# 有限模数下方向携带的信息

两个本原方向在所有格子上同余命中相同，当且仅当行列式被模数整除。
一个模数可以同时读出它的全部因子。也可将相同信息移入任意窄的开区间。
-/

@[expose] public section
namespace Erdos677.RationalProfile
open Finset RationalRead RationalCone RationalFive Alignment.Sieve

variable {u v a b q M i j x y k : ℕ} {l h : ℝ}

lemma transfer (hu : u.Coprime v) (hd : u * b ≡ a * v [MOD q])
    (hi : align q u v i j) : align q a b i j := by
  have hx : IsCoprime (u : ℤ) (v : ℤ) := by
    simpa only [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using hu
  obtain ⟨r,s,he⟩ := hx
  have h₁ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hd)
  have h₂ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hi)
  simp only [Nat.cast_mul] at h₁ h₂
  unfold align
  rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd,Nat.cast_mul,Nat.cast_mul]
  have h₃ : (q : ℤ) ∣ (u : ℤ) * (b * (j : ℤ) - a * (i : ℤ)) := by
    convert dvd_sub (dvd_mul_of_dvd_right h₂ (a : ℤ)) (dvd_mul_of_dvd_right h₁ (j : ℤ)) using 1
    ring
  have h₄ : (q : ℤ) ∣ (v : ℤ) * (b * (j : ℤ) - a * (i : ℤ)) := by
    convert dvd_sub (dvd_mul_of_dvd_right h₂ (b : ℤ)) (dvd_mul_of_dvd_right h₁ (i : ℤ)) using 1
    ring
  convert dvd_add (dvd_mul_of_dvd_right h₃ r) (dvd_mul_of_dvd_right h₄ s) using 1
  linear_combination -((b : ℤ) * j - a * i) * he

theorem complete (hu : u.Coprime v) (ha : a.Coprime b) :
    u * b ≡ a * v [MOD M] ↔
      ∀ q, q ∣ M → ∀ i j, align q u v i j ↔ align q a b i j := by
  constructor
  · intro hd q hq i j
    exact ⟨transfer hu (hd.of_dvd hq),transfer ha (hd.symm.of_dvd hq)⟩
  intro h
  have he := (h M (dvd_refl _) v u).mp (show align M u v v u by unfold align; rw [mul_comm])
  unfold align at he
  rw [mul_comm b u] at he
  exact he.symm

lemma readDvd (hu : u.Coprime v) (hd : u * b ≡ a * v [MOD M]) (x y k : ℕ) :
    M.gcd (line x y k u v) ∣ M.gcd (line x y k a b) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hh
  by_cases he : e = 0
  · simp [he]
  obtain ⟨hm,hl⟩ := Nat.dvd_gcd_iff.mp hh
  obtain ⟨i,hi,j,hj,ht⟩ := (power hp (Nat.pos_of_ne_zero he)).mp hl
  exact Nat.dvd_gcd hm ((power hp (Nat.pos_of_ne_zero he)).mpr
    ⟨i,hi,j,hj,transfer hu (hd.of_dvd hm) ht⟩)

theorem readEq (hu : u.Coprime v) (ha : a.Coprime b) (hd : u * b ≡ a * v [MOD M])
    (x y k : ℕ) :
    M.gcd (line x y k u v) = M.gcd (line x y k a b) :=
  Nat.dvd_antisymm (readDvd hu hd x y k) (readDvd ha hd.symm x y k)

lemma lift (hu : u.Coprime v) (hu' : 0 < u) (hv : 0 < v)
    (hm : 0 < M) (hl : 0 ≤ l) (hh : l < h) :
    ∃ a b, valid l h (a,b) ∧ u * b ≡ a * v [MOD M] := by
  obtain ⟨T,hT⟩ := exists_nat_gt (2 / (h - l))
  have ht : 2 < (h - l) * T := by rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hh)).mp hT
  obtain ⟨a,b,_,_,_,_,_,_,_,h₁,_⟩ := bracket hl ht
  obtain ⟨n,hn⟩ := exists_nat_gt
    (max ((l * v - u) / (a - l * (b : ℝ))) (((u : ℝ) - h * v) / (h * b - a)))
  have hs : (n : ℝ) ≤ (M : ℝ) * n := by exact_mod_cast Nat.le_mul_of_pos_left n hm
  have h₃ := (div_lt_iff₀ (sub_pos.mpr h₁.1)).mp ((le_max_left _ _).trans_lt (hn.trans_le hs))
  have h₄ := (div_lt_iff₀ (sub_pos.mpr h₁.2)).mp ((le_max_right _ _).trans_lt (hn.trans_le hs))
  let A := u + M * n * a
  let B := v + M * n * b
  have hA : 0 < A := by unfold A; omega
  have hB : 0 < B := by unfold B; omega
  have hi : inside l h A B := by
    unfold inside A B
    push_cast
    constructor <;> nlinarith
  have hU : A ≡ u [MOD M] := by simp [A,mul_assoc]
  have hV : B ≡ v [MOD M] := by simp [B,mul_assoc]
  let g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  have hc : M.Coprime g := by
    apply Nat.coprime_of_dvd'
    intro r _ hr hr'
    have hu₁ := (hU.dvd_iff hr).mp (hr'.trans (Nat.gcd_dvd_left A B))
    have hv₁ := (hV.dvd_iff hr).mp (hr'.trans (Nat.gcd_dvd_right A B))
    exact (Nat.dvd_gcd hu₁ hv₁).trans hu.gcd_eq_one.dvd
  have he : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hf : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨A / g,B / g,⟨Nat.div_pos (Nat.gcd_le_left _ hA) hg,
    Nat.div_pos (Nat.gcd_le_right _ hB) hg,Nat.coprime_div_gcd_div_gcd hg,?_⟩,?_⟩
  · have hp : (0 : ℝ) < g := by exact_mod_cast hg
    change inside l h (A / g) (B / g)
    unfold inside
    constructor <;> apply lt_of_mul_lt_mul_left _ hp.le
    · rw [mul_left_comm,← Nat.cast_mul,← Nat.cast_mul,hf,he]
      exact hi.1
    rw [mul_left_comm (g : ℝ) h,← Nat.cast_mul,← Nat.cast_mul,hf,he]
    exact hi.2
  apply Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one
  rw [mul_left_comm g u,hf,← mul_assoc g,he]
  exact (hV.mul_left _).trans (hU.symm.mul_right _)

theorem two (hm : 0 < M) (hl : 0 ≤ l) (hh : l < h) :
    ∃ a b c d, valid l h (a,b) ∧ valid l h (c,d) ∧
      ∀ x y k, M.gcd ((line x y k a b).gcd (line x y k c d)) = M.gcd (common x y k) := by
  obtain ⟨a,b,hab,hb⟩ := lift (Nat.coprime_one_left M) (by decide) hm hm hl hh
  obtain ⟨c,d,hcd,hc⟩ := lift (Nat.coprime_one_right M) hm (by decide) hm hl hh
  have hb' : M ∣ b := by simpa using (hb.dvd_iff (dvd_refl _)).mpr (dvd_mul_left M a)
  have hc' : M ∣ c := by simpa using (hc.symm.dvd_iff (dvd_refl _)).mpr (dvd_mul_right M d)
  refine ⟨a,b,c,d,hab,hcd,?_⟩
  intro x y k
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hv
    by_cases he : e = 0
    · simp [he]
    obtain ⟨hq,hs⟩ := Nat.dvd_gcd_iff.mp hv
    obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp hs
    exact Nat.dvd_gcd hq (Nat.dvd_gcd
      (RationalFan.axis hab.2.2.1 (hq.trans hb') ((power hp (Nat.pos_of_ne_zero he)).mp hx))
      (RationalFan.axis hcd.2.2.1.symm (hq.trans hc')
        (RationalFan.reverse ((power hp (Nat.pos_of_ne_zero he)).mp hy))))
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
    (Nat.dvd_gcd (lower _ _ _ _ _) (lower _ _ _ _ _)))

/-- 即使放开所有分子，统一限制分母也会漏掉同一个素数层。 -/
theorem missed (hk : 21 ≤ k) (H : ℕ) :
    ∃ x y p : ℕ, H < x ∧ x + k < y ∧ y + k < 2 * x ∧ p.Prime ∧ k ^ 2 < 25 * p ∧
      p ∣ lcmInterval y k ∧ ¬ p ∣ common x y k ∧
      ∀ u v, 0 < v → 25 * v ≤ k ^ 2 → p ∣ line x y k u v := by
  obtain ⟨x,y,p,hx,_,hm,hh,hp,hl,hy,hn,hs⟩ := SlopeMask.family hk H
  refine ⟨x,y,p,hx,hm,hh,hp,hl,hy,fun h => hn (h.trans (Nat.gcd_dvd_left _ _)),?_⟩
  intro u v hv hb
  have h₁ : p ∣ line x y k u v ↔ hit x y k p u v := by
    simpa using (power (x := x) (y := y) (k := k) (u := u) (v := v) hp (show 0 < 1 by decide))
  apply h₁.mpr
  by_cases hd : p ∣ u
  · obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
      (show 0 < 1 by decide) (by simpa using hy : p ^ 1 ∣ lcmInterval y k)
    rw [pow_one] at hj'
    exact ⟨x+1,mem_Ioc.mpr (by omega),j,hj,(dvd_mul_of_dvd_left hd _).modEq_zero_nat.trans
      (dvd_mul_of_dvd_right hj' _).zero_modEq_nat⟩
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr hd).symm hp.one_lt
  have hi : u * a ≡ 1 [MOD p] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using ha
  have ha' : ¬ p ∣ a := fun h' => hp.not_dvd_one
    ((hi.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right h' _))
  have hv' : ¬ p ∣ v := Nat.not_dvd_of_pos_of_lt hv (by omega)
  have hf := (hs (a * v)).mpr (by rw [hp.dvd_mul]; tauto)
  have ht : SlopeCode.hit x y k p (a * v) := by
    simpa using (SlopeMeet.power hp (show 0 < 1 by decide)).mp (by simpa using hf :
      p ^ 1 ∣ SlopeMeet.line x y k (a * v))
  obtain ⟨i,hi',j,hj,he⟩ := ht
  refine ⟨i,hi',j,hj,?_⟩
  exact transfer (Nat.coprime_one_left (a * v))
    (show 1 * v ≡ u * (a * v) [MOD p] by rw [← mul_assoc]; exact (hi.mul_right v).symm)
    (by simpa only [align,one_mul] using he)

end Erdos677.RationalProfile
