module

public import LeanSmallProblems.Erdos677.Diagonal
public import LeanSmallProblems.Erdos677.Literature

/-!
# 正反零阶窗口的配对模数

把关于窗口中心对称的两项先相乘，平移前后的差对每一对都等于 dX。
这使两个约化商即便不互素也能直接相乘，并允许用实际配对积的最小公倍数再加强。
-/

@[expose] public section
namespace Erdos677.PairedWindow
open Finset Diagonal Literature

variable {m n k d X A B i : ℕ} {S : Finset ℕ}

def pair (n k i : ℕ) := (n + i) * (n + (k + 1 - i))

def cap (n k : ℕ) := (Ioc 0 (k / 2)).lcm (pair n k)

def full (n k : ℕ) := (Ioc 0 k).lcm (pair n k)

lemma pair_pos (n : ℕ) (hi : i ∈ Ioc 0 k) : 0 < pair n k i := by
  rw [mem_Ioc] at hi
  exact Nat.mul_pos (by omega) (by omega)

lemma cap_pos (n k : ℕ) : 0 < cap n k := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  exact fun _ hi ↦ (pair_pos n (mem_Ioc.mpr (by rw [mem_Ioc] at hi; omega))).ne'

lemma pair_shift (hm : m = n + d) (hx : X = m + n + k + 1) (hi : i ∈ Ioc 0 k) :
    pair m k i = pair n k i + d * X := by
  rw [mem_Ioc] at hi
  unfold pair
  rw [hx,hm]
  have he : i + (k + 1 - i) = k + 1 := by omega
  linear_combination d * he

/-- 同一平移量下，任意有限族只需扣去一次分母的最小公倍数。 -/
theorem cancel_family {ι : Type*} {s : Finset ι} {x y : ι → ℕ} {D M : ℕ}
    (hp : 0 < M) (hd : ∀ i ∈ s, y i ∣ M) (h : ∀ i ∈ s, x i = y i + D)
    (he : (∏ i ∈ s, x i) * A = (∏ i ∈ s, y i) * B) :
    A ≡ B [MOD D / D.gcd M] := by
  classical
  let q := D / D.gcd M
  let v := M / D.gcd M
  have hc : q.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hp)
  have hv : D * v = q * M := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_right D hp)
    rw [mul_assoc, show v * D.gcd M = M from Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
      mul_right_comm q,show q * D.gcd M = D from Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    simp only [prod_empty,one_mul] at he
    exact he ▸ Nat.ModEq.refl _
  | @insert i s hi ih =>
    have hy := hd i (mem_insert_self _ _)
    have hpos := Nat.pos_of_dvd_of_pos hy hp
    obtain ⟨z,hz⟩ := hy
    have hx : x i * v = y i * (v + q * z) := by
      rw [h i (mem_insert_self _ _),add_mul,hv,hz]
      ring
    have he' : (∏ j ∈ s, x j) * (A * (v + q * z)) = (∏ j ∈ s, y j) * (B * v) := by
      rw [prod_insert hi,prod_insert hi] at he
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc
        _ = (y i * (v + q * z)) * ((∏ j ∈ s, x j) * A) := by ring
        _ = (x i * (∏ j ∈ s, x j) * A) * v := by rw [← hx]; ring
        _ = _ := by rw [he]; ring
    have hh := ih (fun j hj ↦ hd j (mem_insert_of_mem hj))
      (fun j hj ↦ h j (mem_insert_of_mem hj)) he'
    have hq : v + q * z ≡ v [MOD q] := by simp [Nat.ModEq]
    have hv' : A * v ≡ B * v [MOD q] := (hq.mul_left A).symm.trans hh
    rw [mul_comm A,mul_comm B] at hv'
    exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one hv'

theorem arbitrary_dvd (hm : m = n + d) (hx : X = m + n + k + 1) (hs : S ⊆ Ioc 0 k)
    (h : (∏ i ∈ S, pair m k i) * A = (∏ i ∈ S, pair n k i) * B) :
    d * X / (d * X).gcd (S.lcm (pair n k)) ∣ B - A := by
  have hp : 0 < S.lcm (pair n k) :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ hi ↦ (pair_pos n (hs hi)).ne')
  exact (cancel_family hp (fun _ hi ↦ Finset.dvd_lcm hi)
    (fun _ hi ↦ pair_shift hm hx (hs hi)) h).dvd'

theorem pair_dvd (hm : m = n + d) (hx : X = m + n + k + 1)
    (h : (∏ i ∈ Ioc 0 (k / 2), pair m k i) * A = (∏ i ∈ Ioc 0 (k / 2), pair n k i) * B) :
    d * X / (d * X).gcd (cap n k) ∣ B - A :=
  arbitrary_dvd hm hx (fun _ hi ↦ mem_Ioc.mpr (by rw [mem_Ioc] at hi; omega)) h

theorem middle_product (n k : ℕ) :
    (∏ i ∈ Ioc 0 (k / 2), pair n k i) * prodI (n + k / 2) (k % 2) = prodI n k := by
  let r := k / 2
  have hr : (∏ i ∈ Ioc 0 r, (n + (k + 1 - i))) = prodI (n + r + k % 2) r := by
    rw [← consecutive]
    apply prod_bij (fun i _ ↦ r + 1 - i)
    · intro i hi
      rw [mem_Ioc] at *
      omega
    · intro i hi j hj
      rw [mem_Ioc] at hi hj
      omega
    · intro i hi
      rw [mem_Ioc] at hi
      exact ⟨r + 1 - i,mem_Ioc.mpr (by omega),by omega⟩
    · intro i hi
      rw [mem_Ioc] at hi
      unfold r at *
      omega
  have hh := Diagonal.split n r (k % 2 + r)
  rw [show r + (k % 2 + r) = k by unfold r; omega,Diagonal.split (n + r)] at hh
  unfold pair
  rw [prod_mul_distrib,hr,consecutive,hh]
  unfold r
  ring

theorem square_product (n k : ℕ) : (∏ i ∈ Ioc 0 k, pair n k i) = prodI n k ^ 2 := by
  have hr : (∏ i ∈ Ioc 0 k, (n + (k + 1 - i))) = ∏ i ∈ Ioc 0 k, (n + i) := by
    apply prod_bij (fun i _ ↦ k + 1 - i)
    · intro i hi
      rw [mem_Ioc] at *
      omega
    · intro i hi j hj
      rw [mem_Ioc] at hi hj
      omega
    · intro i hi
      rw [mem_Ioc] at hi
      exact ⟨k + 1 - i,mem_Ioc.mpr (by omega),by omega⟩
    · intros; rfl
  unfold pair
  rw [prod_mul_distrib,hr,consecutive,pow_two]

/-- 长度任意时，每个下标都和其反射配对，恢复完整乘积的平方。 -/
theorem square_dvd (hm : m = n + d) (hx : X = m + n + k + 1)
    (h : prodI m k * A = prodI n k * B) :
    d * X / (d * X).gcd (full n k) ∣ B ^ 2 - A ^ 2 := by
  apply arbitrary_dvd hm hx (S := Ioc 0 k) (Finset.Subset.refl _)
  rw [square_product,square_product,← mul_pow,← mul_pow,h]

theorem even_cap_dvd (hm : m = n + d) (hx : X = m + n + k + 1) (hk : Even k)
    (h : prodI m k * A = prodI n k * B) :
    d * X / (d * X).gcd (cap n k) ∣ B - A := by
  rw [← middle_product m k,← middle_product n k,Nat.even_iff.mp hk] at h
  simp only [prodI,mul_one] at h
  exact pair_dvd hm hx h

/-- 任意配对族的公分母同时整除 M² 和 M(2n+k+1)。 -/
theorem pair_bounds (n : ℕ) (hs : S ⊆ Ioc 0 k) :
    S.lcm (pair n k) ∣ lcmInterval n k * lcmInterval n k ∧
    S.lcm (pair n k) ∣ lcmInterval n k * (2 * n + k + 1) := by
  have bounds (i : ℕ) (hi : i ∈ S) :
      n + i ∣ lcmInterval n k ∧ n + (k + 1 - i) ∣ lcmInterval n k := by
    have := mem_Ioc.mp (hs hi)
    exact ⟨dvd_lcmInterval (by omega) (by omega),dvd_lcmInterval (by omega) (by omega)⟩
  constructor <;> apply Finset.lcm_dvd <;> intro i hi
  · exact Nat.mul_dvd_mul (bounds i hi).1 (bounds i hi).2
  · have := mem_Ioc.mp (hs hi)
    rw [show 2 * n + k + 1 = n + i + (n + (k + 1 - i)) by omega,mul_add]
    apply dvd_add
    · rw [mul_comm]
      exact Nat.mul_dvd_mul_left _ (bounds i hi).2
    · exact Nat.mul_dvd_mul_right (bounds i hi).1 _

/-- 若两个位移在同一素数上的阶不同，它们之差的阶至多为较小者。 -/
private lemma gap_bound {p Y : ℕ} (hp : p.Prime) (hd : d ≠ 0) (hx : X ≠ 0)
    (hy : Y ≠ 0) (he : X = d + Y) :
    d.factorization p = X.factorization p ∨
    Y.factorization p ≤ min (d.factorization p) (X.factorization p) := by
  rcases lt_trichotomy (d.factorization p) (X.factorization p) with h | h | h
  · right
    rw [min_eq_left h.le]
    by_contra! hh
    have ha := (hp.pow_dvd_iff_le_factorization hx).mpr (Nat.succ_le_of_lt h)
    have hb := (hp.pow_dvd_iff_le_factorization hy).mpr (Nat.succ_le_of_lt hh)
    rw [he] at ha
    have := (hp.pow_dvd_iff_le_factorization hd).mp ((Nat.dvd_add_left hb).mp ha)
    omega
  · exact Or.inl h
  · right
    rw [min_eq_right h.le]
    by_contra! hh
    have ha := (hp.pow_dvd_iff_le_factorization hd).mpr (Nat.succ_le_of_lt h)
    have hb := (hp.pow_dvd_iff_le_factorization hy).mpr (Nat.succ_le_of_lt hh)
    have := (hp.pow_dvd_iff_le_factorization hx).mp (he.symm ▸ dvd_add ha hb)
    omega

private lemma gcd_bound {M R Y : ℕ} (hM : 0 < M) (hY : 0 < Y) (he : X = d + Y)
    (h₁ : R ∣ M * M) (h₂ : R ∣ M * Y) :
    (d * X).gcd R ∣ d.gcd M * X.gcd M := by
  by_cases hd : d = 0
  · rw [he,hd,zero_add,zero_mul,Nat.gcd_zero_left,Nat.gcd_zero_left,← Nat.gcd_mul_left]
    exact Nat.dvd_gcd h₂ h₁
  have hx : X ≠ 0 := by omega
  have hg := Nat.gcd_pos_of_pos_left R (Nat.mul_pos (Nat.pos_of_ne_zero hd) (Nat.pos_of_ne_zero hx))
  have ha := Nat.gcd_pos_of_pos_right d hM
  have hb := Nat.gcd_pos_of_pos_right X hM
  rw [← Nat.factorization_prime_le_iff_dvd hg.ne' (Nat.mul_pos ha hb).ne']
  intro p hp
  have h := gap_bound hp hd hx hY.ne' he
  have ht := fun {z} (hz : z ≠ 0) (hv : (d * X).gcd R ∣ z) ↦
    (Nat.factorization_prime_le_iff_dvd hg.ne' hz).mpr hv p hp
  have hu := ht (mul_ne_zero hd hx) (Nat.gcd_dvd_left _ _)
  have hv := ht (mul_ne_zero hM.ne' hM.ne') ((Nat.gcd_dvd_right _ _).trans h₁)
  have hw := ht (mul_ne_zero hM.ne' hY.ne') ((Nat.gcd_dvd_right _ _).trans h₂)
  rw [Nat.factorization_mul ha.ne' hb.ne',Finsupp.add_apply,
    Nat.factorization_gcd hd hM.ne',Nat.factorization_gcd hx hM.ne',
    Finsupp.inf_apply,Finsupp.inf_apply]
  rw [Nat.factorization_mul hd hx,Finsupp.add_apply] at hu
  rw [Nat.factorization_mul hM.ne' hM.ne',Finsupp.add_apply] at hv
  rw [Nat.factorization_mul hM.ne' hY.ne',Finsupp.add_apply] at hw
  omega

/-- 对任意配对族，两个方向约化商的乘积都整除配对模数。 -/
theorem residual_family_dvd (hm : m = n + d) (hx : X = m + n + k + 1) (hs : S ⊆ Ioc 0 k) :
    residual d n k * residual X n k ∣ d * X / (d * X).gcd (S.lcm (pair n k)) := by
  obtain ⟨h₁,h₂⟩ := pair_bounds n hs
  have h := gcd_bound (lcmInterval_pos n k) (show 0 < 2 * n + k + 1 by omega)
    (show X = d + (2 * n + k + 1) by omega) h₁ h₂
  have hl := Nat.pos_of_dvd_of_pos h₁ (Nat.mul_pos (lcmInterval_pos n k) (lcmInterval_pos n k))
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_right (d * X) hl)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  refine (Nat.mul_dvd_mul_right h _).trans ?_
  change common d n k * common X n k * (residual d n k * residual X n k) ∣ d * X
  rw [mul_mul_mul_comm,Diagonal.factor,Diagonal.factor]

theorem residual_dvd (hm : m = n + d) (hx : X = m + n + k + 1) :
    residual d n k * residual X n k ∣ d * X / (d * X).gcd (cap n k) :=
  residual_family_dvd hm hx (S := Ioc 0 (k / 2)) (fun _ hi ↦
    mem_Ioc.mpr (by rw [mem_Ioc] at hi; omega))

/-- 偶数长度时，两个约化商无需互素即可同时从系数差中消去。 -/
theorem even_dvd (hm : m = n + d) (hx : X = m + n + k + 1) (hk : Even k)
    (h : prodI m k * A = prodI n k * B) :
    residual d n k * residual X n k ∣ B - A :=
  (residual_dvd hm hx).trans (even_cap_dvd hm hx hk h)

end Erdos677.PairedWindow
