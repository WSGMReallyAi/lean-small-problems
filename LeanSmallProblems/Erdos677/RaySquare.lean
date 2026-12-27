module

public import LeanSmallProblems.Erdos677.RayEndpoint

/-!
# 同时约去尺度平方与偏移矩

不要求 p 或 q 被指定素数整除，各个素数允许有不同的最高位置。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset Period RatioGap

variable {k D g m n p q : ℕ}

/-- 任一素数都至少有一个偏移商不被它整除。 -/
theorem offset_witness (hk : 2 ≤ k) {l : ℕ} (hl : l.Prime) :
    ∃ i ∈ Ioc 0 (k / 2), ¬ l ∣ offsetQuot k i := by
  by_contra! h
  have h₁ : 1 ∈ Ioc 0 (k/2) := mem_Ioc.mpr ⟨by omega, by omega⟩
  have hv (i : ℕ) (hi : i ∈ Ioc 0 (k/2)) :
      (k + 1 - 2*i) * l ∣ offsetLcm k :=
    (Nat.dvd_div_iff_mul_dvd
      (Finset.dvd_lcm (f := fun j ↦ k + 1 - 2*j) hi)).mp (h i hi)
  have hd : l ∣ offsetLcm k := (dvd_mul_left _ _).trans (hv 1 h₁)
  have hf : offsetLcm k ∣ offsetLcm k / l := by
    apply Finset.lcm_dvd
    intro i hi
    rw [Nat.dvd_div_iff_mul_dvd hd, mul_comm]
    exact hv i hi
  have hb := Nat.mul_dvd_mul_left l hf
  rw [Nat.mul_div_cancel' hd] at hb
  have := Nat.le_of_dvd (offsetLcm_pos k) hb
  nlinarith [offsetLcm_pos k, hl.one_lt]

theorem moment_coprime (hk : 2 ≤ k) (hD : pairFactor k D) :
    D.Coprime (offsetMoment k) := by
  apply Nat.coprime_of_dvd
  intro l hl hd
  obtain ⟨i,hi,hu⟩ := offset_witness hk hl
  rw [← ZMod.natCast_eq_zero_iff, offsetMoment, Nat.cast_sum,
    sum_eq_single_of_mem i hi]
  · let _ : Fact l.Prime := ⟨hl⟩
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff _ _).mp hu)
  · intro j hj hj₀
    have hz := (hl.dvd_mul.mp (hd.trans (hD.2 j hj i hi hj₀))).resolve_right hu
    rw [Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr hz, zero_pow (by decide : 2 ≠ 0)]

private theorem disjoint_moments {R : Type*} [CommRing R] {I : Finset ℕ} {c : ℕ → R}
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (c i * c j) ^ 2 = 0) (a b : ℕ) :
    (∑ i ∈ I, c i ^ (2+a)) * (∑ i ∈ I, c i ^ (2+b)) =
      ∑ i ∈ I, c i ^ ((2+a)+(2+b)) := by
  rw [sum_mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem i hi, pow_add (c i) (2+a)]
  intro j hj hji
  rw [pow_add, pow_add, mul_mul_mul_comm, ← mul_pow, h i hi j hj (Ne.symm hji), zero_mul]

/-- H³ 是三次幂和的平方。由 H 可逆得出复合模数 D² 上的统一平方根。 -/
theorem moment_square (hk : 2 ≤ k) (hD : pairFactor k D) :
    IsSquare (offsetMoment k : ZMod (D ^ 2)) := by
  let I := Ioc 0 (k/2)
  let c (i : ℕ) : ZMod (D ^ 2) := offsetQuot k i
  let H : ZMod (D ^ 2) := offsetMoment k
  have hs : H = ∑ i ∈ I, c i ^ 2 := by
    simp only [H, offsetMoment, I, c, Nat.cast_sum, Nat.cast_pow]
  have hu : IsUnit H :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((moment_coprime hk hD).symm.pow_right 2)
  have hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (c i * c j) ^ 2 = 0 := by
    intro i hi j hj hij
    unfold c
    rw [← Nat.cast_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd (hD.2 i hi j hj hij) _
  let T := ∑ i ∈ I, c i ^ 3
  have ht : H * H * H = T * T := by
    rw [hs, show (∑ i ∈ I, c i ^ 2) * (∑ i ∈ I, c i ^ 2) =
      ∑ i ∈ I, c i ^ 4 from disjoint_moments hd 0 0]
    exact (disjoint_moments hd 2 0).trans (disjoint_moments hd 1 1).symm
  refine ⟨T * H⁻¹, ?_⟩
  change H = _
  rw [mul_mul_mul_comm, ← ht, mul_assoc H H H, mul_assoc,
    mul_mul_mul_comm H H H⁻¹, ZMod.mul_inv_of_unit _ hu, one_mul, mul_one]

private theorem cancel_scale {N V J : ℕ} {b : ℤ}
    (hn : 0 < N) (hc : (N * D).Coprime V) (hj : N ∣ J)
    (h : (↑(N * D) : ℤ) ^ 2 ∣ (V : ℤ) * ((V : ℤ) * J - b * N)) :
    (V : ZMod (D ^ 2)) * ↑(J / N) = b := by
  have hh := (hc.isCoprime.pow_left (m := 2)).dvd_of_dvd_mul_left h
  have hj₀ : (J : ℤ) = N * (↑(J / N) : ℤ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hj]
  rw [hj₀, mul_left_comm, mul_comm b, ← mul_sub, Nat.cast_mul, mul_pow, sq (N : ℤ),
    mul_assoc] at hh
  have hd := (mul_dvd_mul_iff_left (show (N : ℤ) ≠ 0 by positivity)).mp hh
  have ht := (dvd_mul_left _ _).trans hd
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at ht
  rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at ht
  exact sub_eq_zero.mp ht

private theorem scale_square {N v J E H : ℕ} {γ : ℤ}
    (hj : N ∣ J) (he : J.Coprime E) (hs : γ = (J : ℤ) * q ^ 2 - E)
    (hv : IsUnit (v : ZMod (D ^ 2))) (hu : IsUnit (H : ZMod (D ^ 2)))
    (hh : IsSquare (H : ZMod (D ^ 2)))
    (h : (v : ZMod (D ^ 2)) ^ 2 * ↑(J / N) = γ * H) :
    IsUnit (γ : ZMod (D ^ 2)) ∧ IsUnit (↑(J / N) : ZMod (D ^ 2)) ∧
      IsSquare ((↑(J / N) : ZMod (D ^ 2)) * γ) := by
  have hg : IsCoprime γ (J : ℤ) := by
    obtain ⟨a,b,h₀⟩ := he.isCoprime
    refine ⟨-b, a + b * (q : ℤ) ^ 2, ?_⟩
    rw [hs]
    linear_combination h₀
  have hf : IsCoprime (γ : ZMod (D^2)) (J : ZMod (D^2)) := by
    simpa using hg.map (Int.castRingHom (ZMod (D ^ 2)))
  have ha : IsUnit (γ : ZMod (D ^ 2)) := by
    apply hf.isUnit_of_dvd
    rw [← Nat.mul_div_cancel' hj, Nat.cast_mul]
    apply dvd_mul_of_dvd_right
    apply ((hv.pow 2).dvd_mul_left).mp
    rw [h]
    exact dvd_mul_right _ _
  have ht : (↑(J / N) : ZMod (D ^ 2)) = (γ * H) * (v : ZMod (D ^ 2))⁻¹ ^ 2 := by
    rw [← h, mul_right_comm, ← mul_pow, ZMod.mul_inv_of_unit _ hv, one_pow, one_mul]
  refine ⟨ha, ?_, ?_⟩
  · rw [ht]
    have hi : IsUnit (v : ZMod (D ^ 2))⁻¹ :=
      ⟨⟨_, _, ZMod.inv_mul_of_unit _ hv, ZMod.mul_inv_of_unit _ hv⟩, rfl⟩
    exact (ha.mul hu).mul (hi.pow 2)
  · obtain ⟨y,hy⟩ := hh
    refine ⟨(γ : ZMod (D ^ 2)) * y * (v : ZMod (D ^ 2))⁻¹, ?_⟩
    rw [ht, hy]
    ring

/-- 真实碰撞把每个可用的偏移公因子同时送入单位平方检验。
这里仅需 D 与 v 互素，不要求 K 与 D 互素。 -/
theorem collision_unit_square (hk : 3 ≤ k) (hm : n + k ≤ m) (hD : pairFactor k D)
    (hv : D.Coprime (offsetUnit g k)) (h : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    let γ := signedSlope k A B p q
    let j := strippedDiff k A B p q / sqScale g k
    IsUnit (γ : ZMod (D ^ 2)) ∧ IsUnit (j : ZMod (D ^ 2)) ∧
      IsSquare ((j : ZMod (D ^ 2)) * γ) := by
  intro A B γ j
  let J := strippedDiff k A B p q
  let E := strippedSlope k A B p q
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hj : sqScale g k ∣ J := by
    apply Dvd.dvd.trans _ (Nat.gcd_dvd_left J (sqScale g k ^ 2))
    unfold J A B
    rw [moment_exact hk hm h hx hy]
    exact dvd_mul_right _ _
  have h₀ : 0 < residual k A B p q :=
    Nat.sub_pos_of_lt (budget_power_gap hk hm h hx hy (by omega))
  have he : J.Coprime E := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ h₀)
  apply scale_square (q := q) hj he (show γ = (J : ℤ) * q ^ 2 - E from rfl)
    ((ZMod.isUnit_iff_coprime _ _).mpr (hv.symm.pow_right 2))
    ((ZMod.isUnit_iff_coprime _ _).mpr ((moment_coprime (by omega) hD).symm.pow_right 2))
    (moment_square (by omega) hD)
  have hh := collision_precision hk hm hD h hx hy
  dsimp only at hh
  rw [mul_right_comm _ (sqScale g k : ℤ)] at hh
  have ht := cancel_scale (pow_pos (reducedScale_pos k hg) 2)
    ((((scale_coprime g k).pow_left 2).mul_left hv).pow_right 2) hj hh
  rw [Nat.cast_pow, Int.cast_mul, Int.cast_natCast] at ht
  exact ht

/-- 忽略单位信息，保留与实际尺度大小无关的平方条件。 -/
theorem collision_square (hk : 3 ≤ k) (hm : n + k ≤ m) (hD : pairFactor k D)
    (hv : D.Coprime (offsetUnit g k)) (h : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g) :
    let A := coef n m k
    let B := coef m n k
    IsSquare ((strippedDiff k A B p q : ZMod (D ^ 2)) * signedSlope k A B p q) := by
  intro A B
  have hj : sqScale g k ∣ strippedDiff k A B p q := by
    apply Dvd.dvd.trans _ (Nat.gcd_dvd_left _ (sqScale g k ^ 2))
    unfold A B
    rw [moment_exact hk hm h hx hy]
    exact dvd_mul_right _ _
  have hu := (collision_unit_square hk hm hD hv h hx hy).2.2
  rw [← Nat.mul_div_cancel' hj, Nat.cast_mul, mul_assoc]
  apply IsSquare.mul _ hu
  exact ⟨reducedScale g k, by rw [sqScale, Nat.cast_pow, sq (reducedScale g k : ZMod (D ^ 2))]⟩

/-- 偶长度取 b=1，奇长度取 b=2。若 bQ < k ≤ (b+2)Q，Q 是奇素数幂且整除 g，
则偏移中仅 bQ 被 Q 整除，且 Q 对应的素数不整除 v。 -/
theorem single_band {l e b : ℕ} (hl : l.Prime) (ho : l ≠ 2)
    (hb : b = k % 2 + 1) (h₁ : b * l ^ e < k) (h₂ : k ≤ (b + 2) * l ^ e)
    (hg : l ^ e ∣ g) :
    pairFactor k l ∧ l.Coprime (offsetUnit g k) := by
  let Q := l ^ e
  have hQ : Q % 2 = 1 := Nat.odd_iff.mp ((hl.odd_of_ne_two ho).pow)
  have hpos : 0 < Q := pow_pos hl.pos _
  have hpos' : 0 < b * Q := Nat.mul_pos (by omega) hpos
  have hb₀ : b * Q % 2 = b % 2 := by rw [Nat.mul_mod, hQ, mul_one, Nat.mod_mod]
  change b * Q < k at h₁
  change k ≤ (b + 2) * Q at h₂
  let I := Ioc 0 (k/2)
  let j := (k + 1 - b * Q) / 2
  have hj : j ∈ I := mem_Ioc.mpr (by unfold j; omega)
  have hj₀ : k + 1 - 2*j = b * Q := by unfold j; omega
  have hd : Q ∣ offsetLcm k := by
    have hd₀ := Finset.dvd_lcm (f := fun i ↦ k + 1 - 2*i) hj
    rw [hj₀] at hd₀
    exact (dvd_mul_left _ _).trans hd₀
  have htop (i : ℕ) (hi : i ∈ I) (hu : ¬ l ∣ offsetQuot k i) :
      i = j ∧ ¬ l * Q ∣ k + 1 - 2*i := by
    have hf : Q ∣ k + 1 - 2*i := by
      have ht : (k + 1 - 2*i) * offsetQuot k i = offsetLcm k :=
        Nat.mul_div_cancel' (Finset.dvd_lcm (f := fun j ↦ k + 1 - 2*j) hi)
      rw [← ht] at hd
      exact ((hl.coprime_iff_not_dvd.mpr hu).pow_left e).dvd_of_dvd_mul_right hd
    obtain ⟨a,ha⟩ := hf
    have hi₀ := mem_Ioc.mp hi
    have ha₀ : 0 < a := Nat.pos_of_mul_pos_left (show 0 < Q*a by omega)
    have ha₁ : a < b + 2 := lt_of_mul_lt_mul_right (by rw [mul_comm a]; omega : a*Q < (b+2)*Q)
      hpos.le
    have ha₂ : Q * a % 2 = a % 2 := by rw [Nat.mul_mod, hQ, one_mul, Nat.mod_mod]
    have ha₃ : a = b := by omega
    rw [ha₃, mul_comm Q b] at ha
    refine ⟨by omega, fun hh ↦ ?_⟩
    rw [ha] at hh
    have := Nat.le_of_dvd (by omega : 0 < b) ((mul_dvd_mul_iff_right hpos.ne').mp hh)
    have := hl.two_le
    omega
  constructor
  · refine ⟨hl.squarefree, ?_⟩
    intro i hi t ht hit
    by_cases hu : l ∣ offsetQuot k i
    · exact dvd_mul_of_dvd_left hu _
    apply dvd_mul_of_dvd_right
    by_contra hv
    exact hit ((htop i hi hu).1.trans (htop t ht hv).1.symm)
  · apply hl.coprime_iff_not_dvd.mpr
    intro h
    have hL : l * Q ∣ offsetLcm k := by
      have ht := Nat.mul_dvd_mul (Nat.dvd_gcd hg hd) h
      rw [offsetUnit, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), mul_comm] at ht
      exact ht
    obtain ⟨i,hi,hu⟩ := offset_witness (by omega : 2 ≤ k) hl
    apply (htop i hi hu).2
    have ht : (k + 1 - 2*i) * offsetQuot k i = offsetLcm k :=
      Nat.mul_div_cancel' (Finset.dvd_lcm (f := fun j ↦ k + 1 - 2*j) hi)
    rw [← ht] at hL
    have hc := hl.coprime_iff_not_dvd.mpr hu
    exact (hc.mul_left (hc.pow_left e)).dvd_of_dvd_mul_right hL

/-- 对固定方向，失败的素数幂直接限制 g，从而强制互补因子的相应指数。 -/
theorem band_obstruction {l e b G t : ℕ} (hl : l.Prime) (ho : l ≠ 2)
    (hb : b = k % 2 + 1) (h₁ : b * l ^ e < k) (h₂ : k ≤ (b + 2) * l ^ e)
    (hk : 3 ≤ k) (hm : n + k ≤ m)
    (h : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (ht : 0 < t) (hgt : g * t = G) :
    let A := coef n m k
    let B := coef m n k
    let γ := signedSlope k A B p q
    let J := strippedDiff k A B p q
    ¬ (IsUnit (γ : ZMod (l ^ 2)) ∧ IsSquare ((J : ZMod (l ^ 2)) * γ)) →
      ¬ l ^ e ∣ g ∧ l ^ (G.factorization l + 1 - e) ∣ t := by
  intro A B γ J bad
  have hg := Nat.pos_of_mul_pos_left (show 0 < p * g by rw [← hx]; unfold center; omega)
  have hn : ¬ l ^ e ∣ g := by
    intro hd
    obtain ⟨hD,hv⟩ := single_band hl ho hb h₁ h₂ hd
    exact bad ⟨(collision_unit_square hk hm hD hv h hx hy).1,
      collision_square hk hm hD hv h hx hy⟩
  refine ⟨hn, ?_⟩
  rw [hl.pow_dvd_iff_le_factorization ht.ne', ← hgt, Nat.factorization_mul hg.ne' ht.ne',
    Finsupp.add_apply]
  rw [hl.pow_dvd_iff_le_factorization hg.ne'] at hn
  omega

/-- 任意组模数同时消去各自的根。如果 x,y 都含 C，整个最小公倍数可以额外乘 C。 -/
theorem joint_separation {ι : Type*} {I : Finset ι} {S : ι → ℕ} {R : ι → ℤ}
    {x y C : ℕ} (hc : C ∣ x) (hd : C ∣ y) (h : 0 < x) (hxy : x < y)
    (hx : ∀ i ∈ I, residueHit (S i) (R i) x)
    (hy : ∀ i ∈ I, residueHit (S i) (R i) y) :
    C * I.lcm S ∣ x * y * (y - x) ∧ 4 * (C * I.lcm S) ≤ y ^ 3 := by
  have hb : C * I.lcm S ∣ x * y * (y - x) := by
    obtain ⟨a,rfl⟩ := hc
    obtain ⟨b,rfl⟩ := hd
    rw [mul_assoc C a, mul_assoc C, mul_assoc a]
    apply Nat.mul_dvd_mul_left
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨u,hu⟩ := hx i hi
    obtain ⟨v,hv⟩ := hy i hi
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hxy.le]
    refine ⟨a * v - b * u, ?_⟩
    push_cast at hu hv ⊢
    linear_combination (a : ℤ) * hv - (b : ℤ) * hu
  refine ⟨hb, ?_⟩
  have hn := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos h (h.trans hxy)) (Nat.sub_pos_of_lt hxy)) hb
  zify [hxy.le] at hn ⊢
  nlinarith only [hn, mul_nonneg (Int.natCast_nonneg y) (sq_nonneg ((y : ℤ) - 2*x))]

/-- 对固定方向，所有失败带的强制因子同时整除 t。
同一个 t 还须通过所有可用模数的限制。 -/
theorem joint_band_hits {ι : Type*} {I : Finset ι} {l e : ι → ℕ}
    (hk : 3 ≤ k) (hm : n + k ≤ m) (h : lcmInterval m k = lcmInterval n k)
    (hx : center m k = p * g) (hy : center n k = q * g)
    (hb : ∀ i ∈ I, (l i).Prime ∧ l i ≠ 2 ∧
      (k % 2 + 1) * l i ^ e i < k ∧ k ≤ (k % 2 + 1 + 2) * l i ^ e i) :
    let A := coef n m k
    let B := coef m n k
    let G := spanCap k A B p q
    let γ := signedSlope k A B p q
    let J := strippedDiff k A B p q
    let T := I.lcm (fun i ↦ l i ^ (G.factorization (l i) + 1 - e i))
    (∀ i ∈ I, ¬ (IsUnit (γ : ZMod (l i ^ 2)) ∧
      IsSquare ((J : ZMod (l i ^ 2)) * γ))) →
    ∃ t : ℕ, 0 < t ∧ g * t = G ∧ T ∣ t ∧ T ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ squareCeiling k A B p q ∧
      ∀ D : ℕ, usable k A B p q D →
        residueHit (jointMod k A B p q D) (jointRoot k A B p q D) (t ^ 2) := by
  intro A B G γ J T bad
  obtain ⟨t,ht,hgt,hu,hh⟩ := joint_hits hk hm h hx hy
  have hd : T ∣ t := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hl,ho,h₁,h₂⟩ := hb i hi
    exact (band_obstruction hl ho rfl h₁ h₂ hk hm h hx hy ht hgt (bad i hi)).2
  exact ⟨t,ht,hgt,hd,Nat.pow_le_pow_left (Nat.le_of_dvd ht hd) 2,hu,hh⟩

end Erdos677.Ray
