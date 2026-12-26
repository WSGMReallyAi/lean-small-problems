module

public import LeanSmallProblems.Erdos677.DeletionCover

/-!
# 同一阶数的全部正反删项检验

若两端的归一化比值在方向步长的指定幂下同余，先交叉乘回两个互素系数，
使全表乘积相等。约去各保留集的尾系数公因数后，新增的公因数与模数互素。
因而截断同余、精确最大公因数和删去一项后的等式都能传回原系数。
-/

@[expose] public section
namespace Erdos677.DeletionExact
open Finset Period Alignment.Sieve SignedDeletion WindowCover
open HarmonicWindow hiding both

variable {a b u v w N P D j : ℕ} {ε : ℤ}

private lemma of_dist (hd : N ∣ Nat.dist u v) : u ≡ v [MOD N] := by
  rcases le_total u v with h | h
  · rwa [Nat.modEq_iff_dvd' h, ← Nat.dist_eq_sub_of_le h]
  · rw [Nat.dist_eq_sub_of_le_right h] at hd
    exact ((Nat.modEq_iff_dvd' h).mpr hd).symm

private lemma unit_left (hc : u.Coprime v) (hu : u ≡ v [MOD N]) : u.Coprime N := by
  have hd : u.gcd N ∣ u := Nat.gcd_dvd_left _ _
  have hv : u.gcd N ∣ v := Nat.modEq_zero_iff_dvd.mp
    ((hu.of_dvd (Nat.gcd_dvd_right _ _)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  exact Nat.dvd_one.mp ((Nat.dvd_gcd hd hv).trans (by rw [hc.gcd_eq_one]))

private lemma unit_gcd (hab : a.Coprime b) (hu : u.Coprime N) (hv : v.Coprime N) :
    ((a * u).gcd (b * v)).Coprime N := by
  have hw : (a * u).gcd (b * v) ∣ u * v := by
    have hd : (a * u).gcd (b * v) ∣ (a * (u * v)).gcd (b * (u * v)) := by
      apply Nat.dvd_gcd
      · rw [← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
      · rw [mul_comm u v, ← mul_assoc]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
    rwa [Nat.gcd_mul_right, hab.gcd_eq_one, one_mul] at hd
  exact Nat.Coprime.of_dvd_left hw (hu.mul_left hv)

private lemma change_gcd (huv : u ≡ v [MOD N]) (hu : u.Coprime N) (hw : w.Coprime N)
    (hp : P ∣ N)
    (he : (ε * ↑(b * v) - ↑(a * u)).natAbs.gcd (w * N) = w * P) :
    (ε * b - a).natAbs.gcd N = P := by
  have hc : ε * ↑(b * v) - ↑(a * u) ≡ (ε * b - a) * ↑u [ZMOD (N : ℤ)] := by
    rw [Nat.cast_mul, Nat.cast_mul, sub_mul, mul_assoc]
    exact (((Int.natCast_modEq_iff.mpr huv.symm).mul_left b).mul_left ε).sub
      (Int.ModEq.refl _)
  have hg := congrArg (fun z : ℤ ↦ z.gcd N) hc
  rw [Int.gcd_emod, Int.gcd_emod, Int.gcd_eq_natAbs_gcd_natAbs, Int.gcd_eq_natAbs_gcd_natAbs,
    Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, hu.gcd_mul_right_cancel] at hg
  have hh := congrArg (fun z : ℕ ↦ z.gcd N) he
  rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left _ _), hw.gcd_mul_left_cancel,
    Nat.gcd_eq_left hp, hg] at hh
  exact hh

private lemma change_mod {X Y : ℤ} (huv : u ≡ v [MOD N]) (hu : u.Coprime N)
    (he : X * ↑(a * u) ≡ Y * ↑(b * v) [ZMOD (N : ℤ)]) :
    X * a ≡ Y * b [ZMOD (N : ℤ)] := by
  rw [Nat.cast_mul, Nat.cast_mul] at he
  have hc := he.trans (((Int.natCast_modEq_iff.mpr huv.symm).mul_left b).mul_left Y)
  rw [← mul_assoc, ← mul_assoc] at hc
  apply Int.modEq_iff_dvd.mpr
  apply hu.symm.isCoprime.dvd_of_dvd_mul_right
  rw [sub_mul]
  exact hc.dvd

variable {F S : Finset ℕ} {x y : ℕ → ℕ} {A B : ℕ}

/-- 交叉乘回的两个互素系数在 D^(j + 1) 下同余时，任意保留集均通过第 j 阶检验。 -/
theorem of_scaled (hs : S ⊆ F) (hx : ∀ i ∈ F, 0 < x i) (hy : ∀ i ∈ F, 0 < y i)
    (ha : 0 < A) (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ i ∈ F, (x i : ℤ) = ε * y i + D)
    (hc : u.Coprime v) (huv : u ≡ v [MOD D ^ (j + 1)])
    (he : (∏ i ∈ F, x i) * A * u = (∏ i ∈ F, y i) * B * v) :
    test F S x y A B D ε j := by
  let a := tail F S x A
  let b := tail F S y B
  let g := a.gcd b
  let a' := a / g
  let b' := b / g
  let w := (a' * u).gcd (b' * v)
  let M := S.lcm y
  let Q := D / D.gcd M
  let z := M / D.gcd M
  let δ := (ε ^ #S * b - a).natAbs
  let P := precision S y D M ε j
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b
    (Nat.mul_pos ha (prod_pos fun i hi ↦ hx i (mem_sdiff.mp hi).1))
  have h₁ : g * a' = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g * b' = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hδ : δ = g * (ε ^ #S * b' - a').natAbs := by
    have h : ε ^ #S * b - a = (g : ℤ) * (ε ^ #S * b' - a') := by
      rw [mul_sub, mul_left_comm _ (ε ^ #S), ← Nat.cast_mul, ← Nat.cast_mul, h₁, h₂]
    unfold δ
    rw [h, Int.natAbs_mul, Int.natAbs_natCast]
  have hu := unit_left hc huv
  have hw : w.Coprime (D ^ (j + 1)) :=
    unit_gcd (Nat.coprime_div_gcd_div_gcd hg) hu (unit_left hc.symm huv.symm)
  have he' : (∏ i ∈ S, x i) * (a' * u) = (∏ i ∈ S, y i) * (b' * v) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [mul_left_comm g, mul_left_comm g (∏ i ∈ S, y i),
      ← mul_assoc g, ← mul_assoc g, h₁, h₂, ← mul_assoc, ← mul_assoc]
    rwa [← SignedDeletion.split hs x A, ← SignedDeletion.split hs y B] at he
  have transfer {N P' : ℕ} (hd : N ∣ D ^ (j + 1)) (hp : P' ∣ N)
      (ht : (ε ^ #S * ↑(b' * v) - ↑(a' * u)).natAbs.gcd (w * N) = w * P') :
      δ.gcd (g * N) = g * P' := by
    rw [hδ, Nat.gcd_mul_left]
    exact congrArg (g * ·) (change_gcd (huv.of_dvd hd) (Nat.Coprime.of_dvd_right hd hu)
      (Nat.Coprime.of_dvd_right hd hw) hp ht)
  have hy' : ∀ i ∈ S, 0 < y i := fun i hi ↦ hy i (hs hi)
  have hm : 0 < M := Nat.pos_of_ne_zero
    (lcm_ne_zero_iff.mpr fun i hi ↦ (hy' i hi).ne')
  have hd : ∀ i ∈ S, y i ∣ M := fun _ hi ↦ dvd_lcm hi
  have hr' : ∀ i ∈ S, (x i : ℤ) = ε * y i + D := fun i hi ↦ hr i (hs hi)
  have hq : Q ^ (j + 1) ∣ D ^ (j + 1) :=
    pow_dvd_pow_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) _
  have hprec : δ.gcd (g * Q ^ (j + 1)) = g * P :=
    transfer hq (Nat.gcd_dvd_right _ _) (reduced_all hm hd hε hr' he' j)
  let X := trunc S (fun i ↦ ε * ↑(M / y i)) z Q j
  let Y := (z : ℤ)^j * ε ^ #S
  have hred : X * a' ≡ Y * b' [ZMOD (Q : ℤ) ^ (j + 1)] := by
    rw [← Nat.cast_pow]
    apply change_mod (huv.of_dvd hq) (Nat.Coprime.of_dvd_right hq hu)
    unfold Y
    rw [Nat.cast_pow, mul_assoc]
    exact signed hm hd hε hr' he' j
  have hraw := hred.mul_left g
  rw [mul_left_comm, mul_left_comm (g : ℤ) Y, ← Nat.cast_mul, ← Nat.cast_mul, h₁, h₂] at hraw
  unfold Y at hred hraw
  rw [mul_assoc] at hred hraw
  refine ⟨?_, hprec, ?_, hraw, hred, ?_⟩
  · have hp := precision_dvd hm hd hε hr' (Nat.zero_le j)
    rw [precision_zero] at hp
    exact (Nat.mul_dvd_mul_left g hp).trans (hprec ▸ Nat.gcd_dvd_left δ (g * Q ^ (j + 1)))
  · intro hp
    exact hprec ▸ Nat.gcd_le_left (g * Q ^ (j + 1)) hp
  · intro hD i hi
    have hq' : D / D.gcd ((S.erase i).lcm y) ∣ D ^ (j + 1) :=
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (dvd_pow_self D (Nat.succ_ne_zero _))
    have hl : (S.erase i).lcm y ∣ M :=
      Finset.lcm_dvd fun t ht ↦ hd t (erase_subset i S ht)
    exact transfer hq' (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _)
      (Nat.gcd_dvd_gcd_of_dvd_right D hl)) (erase_gcd hy' hD hε hr' he' hi)

variable {ι : Type*} {S₀ : ι → Finset ℕ} {m n k i : ℕ}

/-- 与反向的 DeletionCover.probe 对应的正向检验。 -/
abbrev forward (m n k : ℕ) (T : Finset ℕ) (j : ℕ) :=
  test (Ioc 0 k) T (fun t ↦ m + t) (fun t ↦ n + t)
    (coef n m k) (coef m n k) (m - n) 1 j

/-- 正向归一化差的整除对每个保留集都充分。 -/
theorem forward_of_dvd (hm : n ≤ m) (hs : S ⊆ Ioc 0 k)
    (hd : (m - n) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k)) :
    forward m n k S j := by
  apply of_scaled hs (fun t ht ↦ Nat.add_pos_right m (mem_Ioc.mp ht).1)
    (fun t ht ↦ Nat.add_pos_right n (mem_Ioc.mp ht).1) (coef_pos _ _ _) (Or.inl rfl) _
    (Auxiliary.gap_coprime m n k).symm (of_dist hd).symm
  · rw [Literature.consecutive, Literature.consecutive, weight_left, weight_right, mul_right_comm]
  · intro t _
    rw [one_mul]
    omega

/-- 反向归一化差的整除对每个保留集都充分。 -/
theorem reverse_of_dvd (hs : S ⊆ Ioc 0 k)
    (hd : (m + n + k + 1) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k)) :
    DeletionCover.probe m n k S j := by
  have hx (t : ℕ) (ht : t ∈ Ioc 0 k) : 0 < m + (k + 1 - t) := by
    rw [mem_Ioc] at ht
    omega
  apply of_scaled hs hx (fun t ht ↦ Nat.add_pos_right n (mem_Ioc.mp ht).1)
    (coef_pos _ _ _) (Or.inr rfl) _ (Auxiliary.gap_coprime m n k).symm (of_dist hd).symm
  · rw [reverse_prod, Literature.consecutive, weight_left, weight_right, mul_right_comm]
  · intro t ht
    rw [mem_Ioc] at ht
    rw [neg_one_mul]
    omega

/-- 任意覆盖族的反向检验等价于归一化差的整除，阶数不要求达到长度。 -/
theorem reverse_iff (hs : ∀ t, S₀ t ⊆ Ioc 0 k) (hc : DeletionCover.covers m n k S₀) :
    (∀ t, DeletionCover.probe m n k (S₀ t) j) ↔
      (m + n + k + 1) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k) :=
  ⟨DeletionCover.normalized_dvd hs hc, fun hd t ↦ reverse_of_dvd (hs t) hd⟩

/-- 正向覆盖允许任意多个保留集。 -/
def coversForward (m n : ℕ) (S : ι → Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ m - n → ∃ t, ∀ i ∈ S t, ¬ p ∣ n+i

/-- 前向任意覆盖族的完整检验也只取决于一个归一化整除。 -/
theorem forward_iff (hm : n < m) (hs : ∀ t, S₀ t ⊆ Ioc 0 k) (hc : coversForward m n S₀) :
    (∀ t, forward m n k (S₀ t) j) ↔
      (m - n) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k) := by
  refine ⟨fun ht ↦ ?_, fun hd t ↦ forward_of_dvd hm.le (hs t) hd⟩
  let X := fun i ↦ m + i
  let Y := fun i ↦ n + i
  let x := fun t ↦ ∏ i ∈ S₀ t, X i
  let y := fun t ↦ ∏ i ∈ S₀ t, Y i
  let a := fun t ↦ tail (Ioc 0 k) (S₀ t) X (coef n m k)
  let b := fun t ↦ tail (Ioc 0 k) (S₀ t) Y (coef m n k)
  have hx : ∀ t, x t * a t = weight m n k * gap m n k := by
    intro t
    unfold x a X
    rw [SignedDeletion.split (hs t), Literature.consecutive, weight_left]
  have hy : ∀ t, y t * b t = weight m n k * gap n m k := by
    intro t
    unfold y b Y
    rw [SignedDeletion.split (hs t), Literature.consecutive, weight_right]
  have hp : ∀ p : ℕ, p.Prime → p ∣ m - n → ∃ t, ¬ p ∣ x t ∧ ¬ p ∣ y t := by
    intro p hprime hd
    obtain ⟨t,hi⟩ := hc p hprime hd
    refine ⟨t,?_,?_⟩
    · apply hprime.coprime_iff_not_dvd.mp
      apply Nat.coprime_prod_right_iff.mpr
      intro i h
      apply hprime.coprime_iff_not_dvd.mpr
      intro he
      have hxy : X i - (m - n) = n+i := by unfold X; omega
      exact hi i h (hxy ▸ Nat.dvd_sub he hd)
    · exact hprime.coprime_iff_not_dvd.mp
        (Nat.coprime_prod_right_iff.mpr (fun i h ↦ hprime.coprime_iff_not_dvd.mpr (hi i h)))
  apply (cover_iff (weight_pos m n k) (Auxiliary.gap_coprime m n k) hx hy hp).mp
  intro t
  have hq : (m - n) / (m - n).gcd (y t) ∣ (m - n) / (m - n).gcd ((S₀ t).lcm Y) :=
    Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_gcd_of_dvd_right (m - n)
      (Finset.lcm_dvd_prod _ _))
  have hr : ∀ i ∈ S₀ t, (X i : ℤ) = 1 * (Y i : ℤ) + ↑(m - n) := by
    intro i _
    unfold X Y
    rw [one_mul]
    omega
  have ht' := test_strong (hs t) (fun i h ↦ Nat.add_pos_right n (mem_Ioc.mp (hs t h)).1)
    (Or.inl rfl) hr (ht t)
  dsimp only [X, Y] at ht'
  rw [Literature.consecutive, Literature.consecutive, weight_left, weight_right] at ht'
  exact (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hq _)).trans ht'

private lemma lcm_pow (a b e : ℕ) (hb : 0 < b) :
    (a.lcm b) ^ e = (a ^ e).lcm (b ^ e) := by
  have aux (g x y : ℕ) (hc : x.Coprime y) :
      ((g*x).lcm (g*y)) ^ e = ((g*x) ^ e).lcm ((g*y) ^ e) := by
    rw [Nat.lcm_mul_left, hc.lcm_eq_mul, mul_pow, mul_pow, mul_pow, mul_pow,
      Nat.lcm_mul_left, (hc.pow e e).lcm_eq_mul]
  simpa only [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)] using
    aux (a.gcd b) _ _ (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hb))

/-- 正反同时覆盖时，全部同阶检验压缩为两个方向步长的最小公倍数的相应幂。 -/
theorem joint_iff (hm : n < m) (hs : ∀ t, S₀ t ⊆ Ioc 0 k)
    (hf : coversForward m n S₀) (hr : DeletionCover.covers m n k S₀) :
    (∀ t, both m n k (coef n m k) (coef m n k) (S₀ t) j) ↔
      ((m - n).lcm (m + n + k + 1)) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k) := by
  simp only [both, forall_and]
  rw [lcm_pow _ _ _ (Nat.succ_pos _), Nat.lcm_dvd_iff]
  exact and_congr (forward_iff hm hs hf) (reverse_iff hs hr)

/-- 任意两个相邻位置各自作单点保留，就覆盖每一个正反步长的素因子。 -/
theorem adjacent_iff (hm : n < m) (hi : 0 < i) (hi' : i + 1 ≤ k) :
    both m n k (coef n m k) (coef m n k) {i} j ∧
    both m n k (coef n m k) (coef m n k) {i + 1} j ↔
      ((m - n).lcm (m + n + k + 1)) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k) := by
  let T : Bool → Finset ℕ := fun z ↦ if z then {i + 1} else {i}
  have hs : ∀ z, T z ⊆ Ioc 0 k := by
    rintro (_ | _) <;> apply singleton_subset_iff.mpr <;> rw [mem_Ioc] <;> omega
  have hp (p : ℕ) (h : p.Prime) : ∃ z, ∀ l ∈ T z, ¬ p ∣ n+l := by
    by_cases h₀ : p ∣ n+i
    · refine ⟨true, ?_⟩
      change ∀ l ∈ ({i + 1} : Finset ℕ), ¬ p ∣ n+l
      simp only [mem_singleton, forall_eq]
      intro h₁
      apply h.not_dvd_one
      have hd := Nat.dvd_sub h₁ h₀
      rwa [show n + (i + 1) - (n+i) = 1 by omega] at hd
    · exact ⟨false, by simpa [T] using h₀⟩
  rw [← joint_iff hm hs (fun p h _ ↦ hp p h) (fun p h _ ↦ hp p h)]
  exact ⟨fun ⟨h₁,h₂⟩ z ↦ by cases z <;> assumption, fun h ↦ ⟨h false, h true⟩⟩

/-- 包括空保留集的全族版本，无需假设长度至少为二。 -/
theorem all_iff (hm : n < m) :
    (∀ T ⊆ Ioc 0 k, both m n k (coef n m k) (coef m n k) T j) ↔
      ((m - n).lcm (m + n + k + 1)) ^ (j + 1) ∣ Nat.dist (gap m n k) (gap n m k) := by
  let T : {S : Finset ℕ // S ⊆ Ioc 0 k} → Finset ℕ := Subtype.val
  have hs : ∀ z, T z ⊆ Ioc 0 k := fun z ↦ z.property
  have hp (p : ℕ) : ∃ z, ∀ l ∈ T z, ¬ p ∣ n+l :=
    ⟨⟨∅, empty_subset _⟩, fun l h ↦ False.elim (notMem_empty l h)⟩
  rw [← joint_iff hm hs (fun p _ _ ↦ hp p) (fun p _ _ ↦ hp p)]
  exact ⟨fun h z ↦ h _ (hs z), fun h S hS ↦ h ⟨S, hS⟩⟩

/-- 固定任意阶数，全体删项和任意给定的相邻两个单项携带同样的联合条件。 -/
theorem all_iff_adjacent (hm : n < m) (hi : 0 < i) (hi' : i + 1 ≤ k) :
    (∀ T ⊆ Ioc 0 k, both m n k (coef n m k) (coef m n k) T j) ↔
      both m n k (coef n m k) (coef m n k) {i} j ∧
      both m n k (coef n m k) (coef m n k) {i + 1} j :=
  (all_iff hm).trans (adjacent_iff hm hi hi').symm

end Erdos677.DeletionExact
