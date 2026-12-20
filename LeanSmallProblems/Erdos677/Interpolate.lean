module

public import LeanSmallProblems.Erdos677.Packets

/-!
# Erdős 677 的大因子与低次多项式

若有足够多的格各自占据较大份额，则存在同一个小系数多项式，
它在起点的相反数及全部这些格上同时为零。
-/

@[expose] public section
namespace Erdos677.Packets
open Finset

abbrev Box (D : ℕ) := Fin (D + 1) × Fin (D + 1)

def value {D : ℕ} (c : Box D → ℤ) (x y : ℤ) :=
  ∑ u : Box D, c u * x ^ u.1.val * y ^ u.2.val

def size (D k : ℕ) := (D + 1) ^ 2 * k ^ (2 * D)

theorem value_bound {D k B : ℕ} {c : Box D → ℤ} (hc : ∀ u, (c u).natAbs ≤ B)
    {x y : ℤ} (hx : x.natAbs ≤ k) (hy : y.natAbs ≤ k) (hk : 0 < k) :
    (value c x y).natAbs ≤ size D k * B := by
  have hh (u : Box D) : (c u * x ^ u.1.val * y ^ u.2.val).natAbs ≤ k ^ (2 * D) * B := by
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
    calc
      _ ≤ B * k ^ u.1.val * k ^ u.2.val := by gcongr; apply hc
      _ = k ^ (u.1.val + u.2.val) * B := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk (by omega))
  unfold value size
  apply (Int.natAbs_sum_le _ _).trans
  have ht := sum_le_card_nsmul univ _ _ (fun u _ ↦ hh u)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul,sq,mul_assoc] using ht

private def liftC {D B : ℕ} (c : Box D → Fin (B + 1)) (u : Box D) : ℤ := (c u).val

/-- 用系数盒和抽屉原理使所选格上的取值同时为零。 -/
theorem interpolate {D k : ℕ} (hk : 0 < k) {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    (hn : 2 * #S ≤ (D + 1) ^ 2) :
    ∃ c : Box D → ℤ, c ≠ 0 ∧ (∀ u, (c u).natAbs ≤ size D k) ∧
      ∀ z ∈ S, value c z.1 z.2 = 0 := by
  let B := size D k
  have hp : 0 < B := by unfold B size; positivity
  have hpos (c : Box D → Fin (B + 1)) (z : ↥S) :
      0 ≤ value (liftC c) z.val.1 z.val.2 := by
    apply sum_nonneg
    intro u _
    unfold liftC
    positivity
  have hle (c : Box D → Fin (B + 1)) (z : ↥S) :
      (value (liftC c) z.val.1 z.val.2).natAbs < B ^ 2 + 1 := by
    obtain ⟨hx,hy⟩ := mem_product.mp (hs z.property)
    rw [sq]
    apply Nat.lt_succ_of_le
    exact value_bound (B := B) (k := k) (fun u ↦ by
      simpa [liftC] using Nat.le_of_lt_succ (c u).isLt)
      (by simpa using (mem_Ioc.mp hx).2) (by simpa using (mem_Ioc.mp hy).2) hk
  let f (c : Box D → Fin (B + 1)) (z : ↥S) : Fin (B ^ 2 + 1) :=
    ⟨_,hle c z⟩
  have hc : Fintype.card (↥S → Fin (B ^ 2 + 1)) <
      Fintype.card (Box D → Fin (B + 1)) := by
    simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_prod]
    by_cases h : #S = 0
    · rw [h,pow_zero]
      exact Nat.one_lt_pow (by positivity) (by omega)
    calc
      _ < ((B + 1) ^ 2) ^ #S := Nat.pow_lt_pow_left (by nlinarith) h
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by simpa [sq] using hn)
  obtain ⟨c,d,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨fun u ↦ liftC c u - liftC d u,?_,?_,?_⟩
  · intro h
    apply hne
    funext u
    have hu := congrFun h u
    simp only [liftC, Pi.zero_apply,sub_eq_zero, Nat.cast_inj] at hu
    exact Fin.ext hu
  · intro u
    have h₁ := (c u).isLt
    have h₂ := (d u).isLt
    change (liftC c u - liftC d u).natAbs ≤ B
    unfold liftC
    omega
  · intro z hz
    have h := congrArg Fin.val (congrFun he ⟨z,hz⟩)
    have h₁ := hpos c ⟨z,hz⟩
    have h₂ := hpos d ⟨z,hz⟩
    change (value (liftC c) z.1 z.2).natAbs = (value (liftC d) z.1 z.2).natAbs at h
    simp only [value,sub_mul,sum_sub_distrib]
    change value (liftC c) z.1 z.2 - value (liftC d) z.1 z.2 = 0
    change 0 ≤ value (liftC c) z.1 z.2 at h₁
    change 0 ≤ value (liftC d) z.1 z.2 at h₂
    omega

theorem value_mod {m n H D : ℕ} (c : Box D → ℤ) (z : ℕ × ℕ) :
    value c (-m) (-n) ≡ value c z.1 z.2 [ZMOD packet m n H z] := by
  have hx : -(m : ℤ) ≡ z.1 [ZMOD packet m n H z] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm]
    exact_mod_cast (packet_dvd m n H z).trans (Nat.gcd_dvd_left _ _)
  have hy : -(n : ℤ) ≡ z.2 [ZMOD packet m n H z] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add,add_comm]
    exact_mod_cast (packet_dvd m n H z).trans (Nat.gcd_dvd_right _ _)
  exact Int.ModEq.sum fun u _ ↦ ((Int.ModEq.refl (c u)).mul (hx.pow _)).mul (hy.pow _)

/-- 多项式在一组格上为零，则对应的互素因子之积整除它在 (-m,-n) 的值。 -/
theorem value_dvd {m n k H D : ℕ} (hk : k ≤ H) {S : Finset (ℕ × ℕ)} (hs : S ⊆ grid k)
    {c : Box D → ℤ} (h : ∀ z ∈ S, value c z.1 z.2 = 0) :
    (∏ z ∈ S, packet m n H z) ∣ (value c (-m) (-n)).natAbs := by
  apply product_dvd hk hs
  intro z hz
  have hh := value_mod (m := m) (n := n) (H := H) c z
  rw [h z hz,Int.modEq_zero_iff_dvd] at hh
  simpa using Int.natAbs_dvd_natAbs.mpr hh

/-- 大格指剩余因子的 h 次幂超过右起点。 -/
def heavy (m n k H h : ℕ) :=
  (grid k).filter fun z ↦ m < packet m n H z ^ h

private theorem at_origin {m n k H D h : ℕ} (hk : 0 < k) (hH : k ≤ H)
    (hm : k ≤ m) (hn : n ≤ m) (hb : (size D k ^ 2) ^ h ≤ m)
    {S : Finset (ℕ × ℕ)} (hs : S ⊆ heavy m n k H h) (hl : 2 * D * h < #S)
    {c : Box D → ℤ} (hc : ∀ u, (c u).natAbs ≤ size D k)
    (hz : ∀ z ∈ S, value c z.1 z.2 = 0) :
    value c (-m) (-n) = 0 := by
  have hp : 0 < m := hk.trans_le hm
  have hv := value_bound hc (x := -(m : ℤ)) (y := -(n : ℤ)) (k := m)
    (by simp) (by simpa using hn) hp
  have hd := value_dvd (m := m) (n := n) hH (hs.trans (filter_subset _ _)) hz
  by_contra hne
  have ht := (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd).trans hv
  have hsize : (D + 1) ^ 2 ≤ size D k :=
    Nat.le_mul_of_pos_right _ (pow_pos hk _)
  have hu : size D m * size D k ≤ size D k ^ 2 * m ^ (2 * D) := by
    unfold size at *
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hsize).trans_eq (sq _).symm)
  have hlo : m ^ #S < (∏ z ∈ S, packet m n H z) ^ h := by
    rw [← prod_const,← prod_pow]
    exact prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hp) (fun _ hz' ↦ (mem_filter.mp (hs hz')).2)
      (card_pos.mp (by omega))
  apply hlo.not_ge
  calc
    _ ≤ (size D k ^ 2 * m ^ (2 * D)) ^ h := Nat.pow_le_pow_left (ht.trans hu) _
    _ ≤ m * m ^ (2 * D * h) := by
      rw [mul_pow, pow_mul m (2 * D) h]
      exact Nat.mul_le_mul_right _ hb
    _ ≤ _ := by rw [mul_comm,← pow_succ]; exact Nat.pow_le_pow_right hp hl

/-- 大格的数量一旦超过 2Dh，就有同一个非零低次多项式覆盖全部大格。
不要求两段的最小公倍数有任何预设关系。 -/
theorem heavy_curve {m n k H D h : ℕ} (hk : 0 < k) (hH : k ≤ H)
    (hm : k ≤ m) (hn : n ≤ m) (hb : (size D k ^ 2) ^ h ≤ m)
    (hd : 2 * (2 * D * h + 1) ≤ (D + 1) ^ 2)
    (hl : 2 * D * h < #(heavy m n k H h)) :
    ∃ c : Box D → ℤ, c ≠ 0 ∧ (∀ u, (c u).natAbs ≤ size D k) ∧
      value c (-m) (-n) = 0 ∧ ∀ z ∈ heavy m n k H h, value c z.1 z.2 = 0 := by
  obtain ⟨S,hs,he⟩ := exists_subset_card_eq hl
  obtain ⟨c,hne,hc,hz⟩ := interpolate (D := D) hk (hs.trans (filter_subset _ _))
    (by omega)
  have ht := at_origin hk hH hm hn hb hs (by omega : 2 * D * h < #S) hc hz
  refine ⟨c,hne,hc,ht,?_⟩
  intro z h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  have hv := value_bound hc (k := k) (x := z.1) (y := z.2)
    (by simpa using (mem_Ioc.mp (mem_product.mp h₁).1).2)
    (by simpa using (mem_Ioc.mp (mem_product.mp h₁).2).2) hk
  have hh := (value_mod (m := m) (n := n) (H := H) c z).symm
  rw [ht,Int.modEq_zero_iff_dvd] at hh
  have hg : packet m n H z ∣ (value c z.1 z.2).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hh
  by_contra hne'
  rw [sq] at hb
  exact h₂.not_ge ((Nat.pow_le_pow_left ((Nat.le_of_dvd (Int.natAbs_pos.mpr hne') hg).trans hv)
    _).trans hb)

/-- 任意挑选一组非平凡格，每格都可选到互不相同的右段素因子。 -/
theorem prime_slots {m n k H : ℕ} (hk : k ≤ H) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) (hn : ∀ z ∈ S, packet m n H z ≠ 1) :
    #S ≤ #(lcmInterval m k).primeFactors := by
  have hh (z : ↥S) := Nat.exists_prime_and_dvd (hn z z.property)
  choose p hp hd using hh
  have hm (z : ↥S) : p z ∈ (lcmInterval m k).primeFactors := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_product.mp (hs z.property)).1
    have h : p z ∣ m + z.val.1 := (hd z).trans
      ((packet_dvd _ _ _ _).trans (Nat.gcd_dvd_left _ _))
    exact Nat.mem_primeFactors.mpr ⟨hp z,h.trans (dvd_lcmInterval (by omega) (by omega)),
      (lcmInterval_pos _ _).ne'⟩
  apply card_le_card_of_injective (f := fun z : ↥S ↦ ⟨p z,hm z⟩)
  intro z w he
  have he' : p z = p w := congrArg Subtype.val he
  by_contra h
  have hc := coprime m n hk (hs z.property) (hs w.property) (fun e ↦ h (Subtype.ext e))
  apply (hp z).not_dvd_one
  rw [← hc.gcd_eq_one]
  exact Nat.dvd_gcd (hd z) (he'.symm ▸ hd w)

/-- h 是任意正整数。若大格不多，就得到随 h 增长的素因子下界。 -/
theorem many_slots {m n k H h E : ℕ} (hk : 0 < k) (hH : k ≤ H)
    (hm : 1 < m) (hkm : k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (he : (Nat.factorial (k - 1) * Nat.lcmUpto H) ^ h ≤ m ^ E) :
    h * k ≤ E + #(lcmInterval m k).primeFactors + 2 * h * #(heavy m n k H h) := by
  let A := heavy m n k H h
  let B := grid k \ A
  let T := B.filter fun z ↦ packet m n H z ≠ 1
  let f := packet m n H
  have ha : A ⊆ grid k := filter_subset _ _
  have hc : #T ≤ #(lcmInterval m k).primeFactors :=
    prime_slots (m := m) (n := n) hH (fun _ hz ↦ (mem_sdiff.mp (mem_filter.mp hz).1).1)
      (fun _ hz ↦ (mem_filter.mp hz).2)
  have hb : (∏ z ∈ B, f z) ^ h ≤ m ^ #(lcmInterval m k).primeFactors := by
    rw [← prod_filter_ne_one (f := f),← prod_pow]
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < m) hc)
    apply prod_le_pow_card
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (mem_filter.mp hz).1
    exact le_of_not_gt fun h ↦ h₂ (mem_filter.mpr ⟨h₁,h⟩)
  have hu : (∏ z ∈ A, f z) ^ h ≤ m ^ (2 * h * #A) := by
    rw [← prod_pow,pow_mul m (2 * h),pow_mul]
    apply prod_le_pow_card
    intro z hz
    apply Nat.pow_le_pow_left
    obtain ⟨hl,hr⟩ := mem_Ioc.mp (mem_product.mp (ha hz)).1
    have hd' : f z ∣ m + z.1 := (packet_dvd m n H z).trans (Nat.gcd_dvd_left _ _)
    exact (Nat.le_of_dvd (by omega) hd').trans (by nlinarith)
  have hh := mass H hk hd
  rw [← prod_sdiff (f := f) ha,← mul_assoc] at hh
  apply (Nat.pow_le_pow_iff_right hm).mp
  rw [mul_comm h k,pow_mul m k, pow_add,pow_add m E]
  exact (Nat.pow_le_pow_left ((Nat.pow_le_pow_left (Nat.le_succ m) k).trans hh) h).trans
    (by rw [mul_pow,mul_pow]; exact Nat.mul_le_mul (Nat.mul_le_mul he hb) hu)

/-- 少素因子迫使所有大格同时落在低次曲线上，而且曲线通过起点的相反数。 -/
theorem few_primes_curve {m n k h E : ℕ} (hk : 0 < k) (hm : 1 < m)
    (hn : n + k ≤ m) (hd : lcmInterval m k ∣ lcmInterval n k) (hp : 0 < h)
    (hb : (size (4 * h) k ^ 2) ^ h ≤ m)
    (he : (Nat.factorial (k - 1) * Nat.lcmUpto k) ^ h ≤ m ^ E)
    (hf : E + #(lcmInterval m k).primeFactors + 16 * h ^ 3 < h * k) :
    ∃ c : Box (4 * h) → ℤ, c ≠ 0 ∧ (∀ u, (c u).natAbs ≤ size (4 * h) k) ∧
      value c (-m) (-n) = 0 ∧ ∀ z ∈ heavy m n k k h, value c z.1 z.2 = 0 := by
  apply heavy_curve hk le_rfl (by omega) (by omega) hb (by nlinarith)
  by_contra! hl
  have hh := many_slots hk le_rfl hm (by omega) hd he
  have ha := Nat.mul_le_mul_left (2 * h) hl
  nlinarith

/-- 各格可用不同消失阶数，共同约束同一个整数。 -/
theorem orders_dvd {m n k H : ℕ} (hk : k ≤ H) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) {a : ℤ} (e : ℕ × ℕ → ℕ)
    (hd : ∀ z ∈ S, (cell m n z : ℤ) ^ e z ∣ a) :
    (∏ z ∈ S, packet m n H z ^ e z) ∣ a.natAbs := by
  apply prod_dvd_of_isRelPrime
  · intro z hz w hw hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((coprime m n hk (hs hz) (hs hw) hne).pow _ _)
  · intro z hz
    apply (pow_dvd_pow_of_dvd (packet_dvd m n H z) (e z)).trans
    simpa using Int.natAbs_dvd_natAbs.mpr (hd z hz)

/-- 把任意选中格的高阶整除证书化为乘积的统一上界。 -/
theorem joint_bound {m n k H s J D : ℕ} (hk : k ≤ H) {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ grid k) {a : ℤ} (ha : a ≠ 0) (hu : a.natAbs ≤ J * m ^ D)
    (hd : ∀ z ∈ S, (cell m n z : ℤ) ^ s ∣ a) :
    (∏ z ∈ S, packet m n H z) ^ s ≤ J * m ^ D := by
  rw [← prod_pow]
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (orders_dvd hk hs (fun _ ↦ s) hd)).trans hu

/-- 若任意格集都有相应乘积界，则得到接近 k² 的不同素因子下界。 -/
theorem dense_primes {m n k H s E : ℕ} (hk : 0 < k) (hH : k ≤ H)
    (hm : 1 < m) (hd : lcmInterval m k ∣ lcmInterval n k)
    (he : (Nat.factorial (k - 1) * Nat.lcmUpto H) ^ s ≤ m ^ E)
    (hb : ∀ S ⊆ grid k, (∏ z ∈ S, packet m n H z) ^ s ≤ m ^ (s * #S / k + E)) :
    s * k ^ 2 ≤ s * #(lcmInterval m k).primeFactors + 2 * E * k := by
  let f := packet m n H
  let S := (grid k).filter fun z ↦ f z ≠ 1
  have hs : S ⊆ grid k := filter_subset _ _
  have hc := prime_slots (m := m) (n := n) hH hs (fun _ hz ↦ (mem_filter.mp hz).2)
  have ht := hb S hs
  dsimp only [S,f] at ht
  rw [prod_filter_ne_one] at ht
  have ha : k * s ≤ E + (s * #S / k + E) := by
    apply (Nat.pow_le_pow_iff_right hm).mp
    rw [pow_mul,pow_add]
    have hl := (Nat.pow_le_pow_left (Nat.le_succ m) k).trans (mass H hk hd)
    apply (Nat.pow_le_pow_left hl s).trans
    rw [mul_pow]
    exact Nat.mul_le_mul he ht
  have := Nat.mul_le_mul_right k ha
  have := Nat.div_mul_le_self (s * #S) k
  have := Nat.mul_le_mul_left s hc
  nlinarith

end Erdos677.Packets
