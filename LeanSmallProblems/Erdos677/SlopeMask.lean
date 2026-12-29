module

public import LeanSmallProblems.Erdos677.SlopeMeet

/-!
# 单个缺失素数何时才能从整数方向读出

把第二段中心放在 p 的倍数上，让第一段模 p 从 2 起步。
非零剩余类乘以一小段对称整数，总能碰到第一段。
-/

@[expose] public section
namespace Erdos677.SlopeMask
open Finset SlopeCode SlopeMeet Alignment.Sieve

variable {x y k p b r : ℕ}

lemma near (hp : p.Prime) (hu : p ≤ b * (2 * b + 1)) (hr : ¬ p ∣ r) :
    ∃ a ≤ b, ∃ c ≤ b, ∃ d, 1 ≤ d ∧ d ≤ 2 * b ∧
      r * a ≡ r * c + d [MOD p] := by
  have hb : b < p → ∀ i ≤ b, ∀ j ≤ b, i ≠ j → r * i % p ≠ r * j % p := by
    intro h i hi j hj hij he
    exact hij ((Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hr)
      (show r * i ≡ r * j [MOD p] from he)).eq_of_lt_of_lt (by omega) (by omega))
  by_cases hl : p ≤ b
  · obtain ⟨a,ha,he⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_iff_not_dvd.mpr hr).symm hp.one_lt
    refine ⟨a,by omega,0,by omega,1,le_rfl,by omega,?_⟩
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using he
  let f (i : ℕ) := r * i % p / (2 * b + 1)
  have hf : Set.MapsTo f ↑(range (b + 1)) ↑(range b) := by
    intro i _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega)).mpr
      ((Nat.mod_lt (r * i) hp.pos).trans_le hu))
  obtain ⟨i,hi,j,hj,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simp : (range b).card < (range (b + 1)).card) hf
  have hi' : i ≤ b := Nat.le_of_lt_succ (mem_range.mp hi)
  have hj' : j ≤ b := Nat.le_of_lt_succ (mem_range.mp hj)
  have hn := hb (by omega) i hi' j hj' hij
  have aux : ∀ a c, a ≤ b → c ≤ b → f a = f c → r * c % p < r * a % p →
      ∃ d, 1 ≤ d ∧ d ≤ 2 * b ∧ r * a ≡ r * c + d [MOD p] := by
    intro a c _ _ h h'
    have h₁ := Nat.div_add_mod (r * a % p) (2 * b + 1)
    have h₂ := Nat.div_add_mod (r * c % p) (2 * b + 1)
    unfold f at h
    rw [h] at h₁
    have h₃ := Nat.mod_lt (r * a % p) (show 0 < 2 * b + 1 by omega)
    have h₄ := Nat.zero_le (r * c % p % (2 * b + 1))
    refine ⟨r * a % p - r * c % p,by omega,by omega,?_⟩
    calc
      _ ≡ r * a % p [MOD p] := (Nat.mod_modEq _ _).symm
      _ = r * c % p + (r * a % p - r * c % p) := by omega
      _ ≡ _ [MOD p] := (Nat.mod_modEq _ _).add_right _
  rcases lt_or_gt_of_ne hn with h|h
  · exact ⟨j,hj',i,hi',aux _ _ hj' hi' he.symm h⟩
  exact ⟨i,hi',j,hj',aux _ _ hi' hj' he h⟩

theorem masked (hp : p.Prime) (hu : p ≤ b * (2 * b + 1)) (hk : 4 * b + 1 ≤ k)
    (hx : x ≡ 1 [MOD p]) (hy : p ∣ y + (2 * b + 1)) (hr : ¬ p ∣ r) :
    hit x y k p r := by
  obtain ⟨a,ha,c,hc,d,hd,hd',he⟩ := near hp hu hr
  let m := y + (2 * b + 1)
  let i := x + 2 * d - 1
  let j := m + 2 * a - 2 * c
  have hi : i ∈ Ioc x (x + k) := mem_Ioc.mpr (by unfold i; omega)
  have hj : j ∈ Ioc y (y + k) := mem_Ioc.mpr (by unfold j m; omega)
  have hi' : i ≡ 2 * d [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [show i + 1 = x + 2 * d by unfold i; omega,add_comm (2 * d)]
    exact hx.add_right _
  have hj' : j + 2 * c ≡ 2 * a [MOD p] := by
    rw [show j + 2 * c = m + 2 * a by unfold j m; omega]
    simpa using hy.modEq_zero_nat.add_right (2 * a)
  refine ⟨i,hi,j,hj,hi'.trans ?_⟩
  apply Nat.ModEq.add_right_cancel' (2 * (r * c))
  calc
    _ = 2 * (r * c + d) := by ring
    _ ≡ 2 * (r * a) [MOD p] := he.symm.mul_left 2
    _ = r * (2 * a) := by ring
    _ ≡ r * (j + 2 * c) [MOD p] := hj'.symm.mul_left r
    _ = _ := by ring

theorem missing (hp : p.Prime) (hk : k + 1 < p) (hx : x ≡ 1 [MOD p]) :
    ¬ p ∣ lcmInterval x k := by
  intro hd
  obtain ⟨i,hi,hi'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (by decide : 0 < 1)
    (by simpa using hd : p ^ 1 ∣ lcmInterval x k)
  rw [pow_one] at hi'
  have hh := mem_Ioc.mp hi
  have he := hx.add_right (i - x)
  rw [Nat.add_sub_of_le (by omega : x ≤ i)] at he
  have h := Nat.le_of_dvd (by omega : 0 < 1 + (i - x)) ((he.dvd_iff (dvd_refl _)).mp hi')
  omega

theorem profile (hp : p.Prime) (hu : p ≤ b * (2 * b + 1)) (hb : 4 * b + 1 ≤ k)
    (hk : k + 1 < p) (hx : x ≡ 1 [MOD p]) (hy : p ∣ y + (2 * b + 1)) :
    p ∣ lcmInterval y k ∧ ¬ p ∣ lcmInterval x k ∧
      ∀ r, p ∣ line x y k r ↔ ¬ p ∣ r := by
  have hn := missing hp hk hx
  refine ⟨hy.trans (dvd_lcmInterval (by omega) (by omega)),hn,?_⟩
  intro r
  have hiff : p ∣ line x y k r ↔ hit x y k p r := by
    simpa using (power (x := x) (y := y) (k := k) (r := r) hp (by decide : 0 < 1))
  rw [hiff]
  refine ⟨?_,masked hp hu hb hx hy⟩
  rintro ⟨i,hi,j,_,h⟩ hr
  exact hn (((h.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_left hr j)).trans
    (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2))

/-- 两个系数都可任取。要揭示这个缺失层，第二个系数必须被 p 整除。 -/
theorem rational (hp : p.Prime) (hu : p ≤ b * (2 * b + 1)) (hb : 4 * b + 1 ≤ k)
    (hk : k + 1 < p) (hx : x ≡ 1 [MOD p]) (hy : p ∣ y + (2 * b + 1)) (u v : ℕ) :
    (∃ i ∈ Ioc x (x + k), ∃ j ∈ Ioc y (y + k), u * i ≡ v * j [MOD p]) ↔
      p ∣ u ∨ ¬ p ∣ v := by
  constructor
  · rintro ⟨i,hi,j,_,he⟩
    by_cases h : p ∣ u
    · exact Or.inl h
    refine Or.inr (fun hv => missing hp hk hx ?_)
    have hd := (he.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_left hv j)
    exact ((hp.dvd_mul.mp hd).resolve_left h).trans
      (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2)
  intro h
  by_cases hd : p ∣ u
  · exact ⟨x + 1,mem_Ioc.mpr (by omega),y + (2 * b + 1),mem_Ioc.mpr (by omega),
      (dvd_mul_of_dvd_left hd _).modEq_zero_nat.trans (dvd_mul_of_dvd_right hy _).zero_modEq_nat⟩
  obtain ⟨a,_,ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime
    (hp.coprime_iff_not_dvd.mpr hd).symm hp.one_lt
  have hi : u * a ≡ 1 [MOD p] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hp.one_lt] using ha
  have ha' : ¬ p ∣ a := fun h' => hp.not_dvd_one
    ((hi.dvd_iff (dvd_refl _)).mp (dvd_mul_of_dvd_right h' _))
  have hv := h.resolve_left hd
  obtain ⟨i,hi',j,hj,he⟩ := masked hp hu hb hx hy
    (show ¬ p ∣ a * v by rw [hp.dvd_mul]; tauto)
  refine ⟨i,hi',j,hj,?_⟩
  calc
    _ ≡ u * (a * v * j) [MOD p] := he.mul_left u
    _ = (u * a) * (v * j) := by ring
    _ ≡ _ [MOD p] := by simpa using hi.mul_right (v * j)

/-- 只要求逐素数精确恢复。允许选取的方向依赖起点，且不限制系数的大小。 -/
theorem price {P R : Finset ℕ} (hb : 4 * b + 1 ≤ k)
    (hP : ∀ p ∈ P, p.Prime ∧ k + 1 < p ∧ p ≤ b * (2 * b + 1) ∧
      x ≡ 1 [MOD p] ∧ p ∣ y + (2 * b + 1))
    (hR : ∀ p ∈ P, ∃ r ∈ R, ¬ p ∣ line x y k r) :
    (∏ p ∈ P, p) ∣ ∏ r ∈ R, r := by
  apply Finset.prod_primes_dvd _ (fun p hp => (hP p hp).1.prime)
  intro p hp
  obtain ⟨hp',hk,hu,hx,hy⟩ := hP p hp
  obtain ⟨r,hr,hr'⟩ := hR p hp
  apply dvd_trans _ (Finset.dvd_prod_of_mem id hr)
  exact not_not.mp (((profile hp' hu hb hk hx hy).2.2 r).not.mp hr')

/-- 任意充分大的长度、任意高度下限。在一倍带与二倍带之间仍有二次量级的下界。 -/
theorem family (hk : 21 ≤ k) (H : ℕ) :
    ∃ x y p : ℕ, H < x ∧ (∃ n : ℕ, x = 2 ^ n) ∧ x + k < y ∧ y + k < 2 * x ∧
      p.Prime ∧ k ^ 2 < 25 * p ∧ p ∣ lcmInterval y k ∧ ¬ p ∣ lcmInterval x k ∧
      ∀ r, p ∣ line x y k r ↔ ¬ p ∣ r := by
  let b := (k - 1) / 4
  have hb : 5 ≤ b := by unfold b; omega
  have hk' : 4 * b + 1 ≤ k ∧ k ≤ 4 * b + 4 := by unfold b; omega
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (b ^ 2) (by positivity)
  have hpk : k + 1 < p := by nlinarith [hk'.2]
  have hc : (2:ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm
  let n := p.totient * (H + 10 * p + 1)
  let x := 2 ^ n
  have hxx : H + 10 * p < x := by
    have hpp := Nat.totient_pos.mpr hp.pos
    have he : H + 10 * p + 1 ≤ n := Nat.le_mul_of_pos_left _ hpp
    exact lt_trans (by omega) Nat.lt_two_pow_self
  have hx : x ≡ 1 [MOD p] := by
    unfold x n
    rw [pow_mul]
    simpa using (Nat.ModEq.pow_totient hc).pow (H + 10 * p + 1)
  let a := 3 * x / (2 * p)
  let y := p * a - (2 * b + 1)
  have hh : 3 * x = 2 * (p * a) + 3 * x % (2 * p) := by
    unfold a
    rw [← mul_assoc, Nat.div_add_mod]
  have hlt := Nat.mod_lt (3 * x) (show 0 < 2 * p by omega)
  have hy : p ∣ y + (2 * b + 1) := by
    unfold y
    rw [Nat.sub_add_cancel (by omega)]
    exact dvd_mul_right _ _
  refine ⟨x,y,p,by omega,⟨n,rfl⟩,by unfold y; omega,by unfold y; omega,hp,?_,
    profile hp (by nlinarith) hk'.1 hpk hx hy⟩
  nlinarith [Nat.pow_le_pow_left (show k ≤ 5 * b by omega) 2]

end Erdos677.SlopeMask
