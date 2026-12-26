module

public import LeanSmallProblems.Erdos677.CutHarmonic
public import LeanSmallProblems.Erdos677.WindowValuation

/-!
# 任意单侧保留集的正反整除条件

保留 S 中各项，将其余项并入各自系数。ε = 1 对应正向平移，ε = -1 对应
反向反射。反向取系数和还是系数差，由保留集 S 的大小决定。无须 S 关于中心对称。
-/

@[expose] public section
namespace Erdos677.SignedDeletion
open Finset HarmonicWindow WindowValuation Literature

variable {F S : Finset ℕ} {x y : ℕ → ℕ} {A B D m n k : ℕ} {ε : ℤ}

def tail (F S : Finset ℕ) (x : ℕ → ℕ) (A : ℕ) := A * ∏ i ∈ F \ S, x i

theorem split (hs : S ⊆ F) (x : ℕ → ℕ) (A : ℕ) :
    (∏ i ∈ S, x i) * tail F S x A = (∏ i ∈ F, x i) * A := by
  rw [tail,mul_comm A,← mul_assoc,mul_comm (∏ i ∈ S, _),prod_sdiff hs]

/-- 不假定剩余系数互素，删掉一个保留项后，系数差与新模数的最大公因数仍可精确读出。 -/
theorem erase_gcd (hy : ∀ i ∈ S, 0 < y i) (hD : 0 < D)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ S, x i) * A = (∏ i ∈ S, y i) * B) {i : ℕ} (hi : i ∈ S) :
    let g := A.gcd B
    (ε ^ #S * B - A).natAbs.gcd (g * (D / D.gcd ((S.erase i).lcm y))) =
      g * (D / D.gcd (S.lcm y)) := by
  by_cases hz : A.gcd B = 0
  · obtain ⟨rfl,rfl⟩ := Nat.gcd_eq_zero_iff.mp hz
    simp
  let g := A.gcd B
  have hg : 0 < g := Nat.pos_of_ne_zero hz
  have ha : g * (A / g) = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g * (B / g) = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have ht : (A / g) * (∏ j ∈ S, x j) = (B / g) * ∏ j ∈ S, y j := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc,← mul_assoc,ha,hb,mul_comm A,mul_comm B,he]
  have hs : ∀ j ∈ S, (x j : ℤ) - ε * y j = D := by
    intro j hj
    rw [hr j hj,add_sub_cancel_left]
  have h := precise hD hε (Nat.coprime_div_gcd_div_gcd hg) hs ht hi
  rw [carrier_eq D (fun j hj ↦ hy j (erase_subset i S hj)),carrier_eq D hy] at h
  have hu : ε ^ #S * B - A = -((g : ℤ) * (↑(A / g) - ε ^ #S * ↑(B / g))) := by
    rw [mul_sub,mul_left_comm _ (ε ^ #S),← Nat.cast_mul,← Nat.cast_mul,ha,hb,neg_sub]
  dsimp only
  rw [hu,Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left]
  exact congrArg (g * ·) h

def test (F S : Finset ℕ) (x y : ℕ → ℕ) (A B D : ℕ) (ε : ℤ) (j : ℕ) : Prop :=
  let a := tail F S x A
  let b := tail F S y B
  let g := a.gcd b
  let M := S.lcm y
  let Q := D / D.gcd M
  let v := M / D.gcd M
  let δ := (ε ^ #S * b - a).natAbs
  let P := precision S y D M ε j
  g * Q ∣ δ ∧
  δ.gcd (g * Q ^ (j + 1)) = g * P ∧
  (0 < δ → g * P ≤ δ) ∧
  (trunc S (fun i ↦ ε * ↑(M / y i)) v Q j * a ≡
    (v : ℤ) ^ j * (ε ^ #S * b) [ZMOD (Q : ℤ) ^ (j + 1)]) ∧
  (trunc S (fun i ↦ ε * ↑(M / y i)) v Q j * ↑(a / g) ≡
    (v : ℤ) ^ j * (ε ^ #S * ↑(b / g)) [ZMOD (Q : ℤ) ^ (j + 1)]) ∧
  (0 < D → ∀ i ∈ S, δ.gcd (g * (D / D.gcd ((S.erase i).lcm y))) = g * Q)

theorem valid (hs : S ⊆ F) (hy : ∀ i ∈ F, 0 < y i) (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ i ∈ F, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ F, x i) * A = (∏ i ∈ F, y i) * B) (j : ℕ) : test F S x y A B D ε j := by
  rw [← split hs x A,← split hs y B] at he
  have hy' : ∀ i ∈ S, 0 < y i := fun i hi ↦ hy i (hs hi)
  have hm : 0 < S.lcm y :=
    Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun i hi ↦ (hy' i hi).ne'))
  have hd : ∀ i ∈ S, y i ∣ S.lcm y := fun _ hi ↦ dvd_lcm hi
  have hr' : ∀ i ∈ S, (x i : ℤ) = ε * y i + D := fun i hi ↦ hr i (hs hi)
  have h := reduced_all hm hd hε hr' he j
  have h₀ := reduced_all hm hd hε hr' he 0
  dsimp only at h h₀
  rw [precision_zero] at h₀
  let a := tail F S x A
  let b := tail F S y B
  let g := a.gcd b
  have ht : (∏ i ∈ S, x i) * (a / g) = (∏ i ∈ S, y i) * (b / g) := by
    by_cases hg : g = 0
    · simp [hg]
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg)
    rw [mul_left_comm,mul_left_comm g (∏ i ∈ S, y i),
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact he
  refine ⟨?_,h,?_,signed hm hd hε hr' he j,signed hm hd hε hr' ht j,
    fun hD _ hi ↦ erase_gcd hy' hD hε hr' he hi⟩
  · rw [← h₀]
    exact Nat.gcd_dvd_left _ _
  · intro hδ
    rw [← h]
    exact Nat.gcd_le_left _ hδ

/-- 在右侧指标 i 上保留同一集合，左侧分别用 i 和 k+1−i。 -/
def both (m n k A B : ℕ) (S : Finset ℕ) (j : ℕ) : Prop :=
  test (Ioc 0 k) S (fun i ↦ m + i) (fun i ↦ n + i) A B (m - n) 1 j ∧
  test (Ioc 0 k) S (fun i ↦ m + (k + 1 - i)) (fun i ↦ n + i) A B (m + n + k + 1) (-1) j

theorem reverse_prod (m k : ℕ) :
    ∏ i ∈ Ioc 0 k, (m + (k + 1 - i)) = prodI m k := by
    rw [← consecutive]
    apply prod_bij (fun i _ ↦ k + 1 - i)
    · intro i hi
      rw [mem_Ioc] at *
      omega
    · intro i hi i' hi' he
      rw [mem_Ioc] at hi hi'
      omega
    · intro i hi
      rw [mem_Ioc] at hi
      exact ⟨k+1-i,mem_Ioc.mpr (by omega),by omega⟩
    · intros; rfl

theorem interval (hs : S ⊆ Ioc 0 k) (hp : prodI m k * A = prodI n k * B)
    (hn : n < m) (j : ℕ) : both m n k A B S j := by
  have hy : ∀ i ∈ Ioc 0 k, 0 < n + i := fun _ hi ↦ Nat.add_pos_right n (mem_Ioc.mp hi).1
  have hh := reverse_prod m k
  constructor
  · apply valid hs hy (Or.inl rfl)
    · intro i _
      rw [one_mul]
      omega
    · rwa [consecutive,consecutive]
  · apply valid hs hy (Or.inr rfl)
    · intro i hi
      rw [mem_Ioc] at hi
      rw [neg_one_mul]
      omega
    · rwa [hh,consecutive]

private lemma cancel {U V X Y a b e Q : ℤ} (hv : IsCoprime Q V) (he : e * e = 1)
    (h : U * a ≡ V * (e * b) [ZMOD Q]) (h' : U * Y ≡ V * (e * X) [ZMOD Q]) :
    X * a ≡ Y * b [ZMOD Q] := by
  have h₁ := h.mul_right Y
  rw [mul_right_comm U] at h₁
  have h₂ := (((h'.mul_right a).symm.trans h₁).mul_right e).dvd
  apply Int.modEq_iff_dvd.mpr
  apply hv.dvd_of_dvd_mul_right
  convert h₂ using 1
  linear_combination V * (X * a - Y * b) * he

/-- 用保留集两侧乘积互作权重，消去同一截断式。每阶检验都给整表差的整除。 -/
theorem test_strong {j : ℕ} (hs : S ⊆ F) (hy : ∀ i ∈ S, 0 < y i) (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D) (ht : test F S x y A B D ε j) :
    let g := (tail F S x A).gcd (tail F S y B)
    g * (D / D.gcd (S.lcm y)) ^ (j + 1) ∣
      Nat.dist ((∏ i ∈ F, x i) * A) ((∏ i ∈ F, y i) * B) := by
  let a := tail F S x A
  let b := tail F S y B
  let g := a.gcd b
  let M := S.lcm y
  let Q := D / D.gcd M
  let v := M / D.gcd M
  have hm : 0 < M := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (fun i hi ↦ (hy i hi).ne'))
  have hd : ∀ i ∈ S, y i ∣ M := fun _ hi ↦ dvd_lcm hi
  have hc : Q.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hm)
  have hv : IsCoprime ((Q : ℤ) ^ (j + 1)) ((v : ℤ) ^ j) := by
    exact_mod_cast (hc.pow (j+1) j).isCoprime
  have he : (ε ^ #S) * (ε ^ #S) = 1 := by
    rw [← mul_pow,show ε * ε = 1 by rcases hε with rfl|rfl <;> norm_num,one_pow]
  have h := signed hm hd hε hr (mul_comm (∏ i ∈ S, x i) (∏ i ∈ S, y i)) j
  have hu := cancel hv he ht.2.2.2.2.1 h
  have hh : (∏ i ∈ S, x i) * (a/g) ≡ (∏ i ∈ S, y i) * (b/g) [MOD Q ^ (j + 1)] := by
    apply Int.natCast_modEq_iff.mp
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_mul]
    exact hu
  have hv' := hh.mul_left' g
  rw [mul_left_comm g (∏ i ∈ S, x i),mul_left_comm g (∏ i ∈ S, y i),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
    split hs,split hs] at hv'
  rcases le_total ((∏ i ∈ F, x i) * A) ((∏ i ∈ F, y i) * B) with h₁|h₁
  · rw [Nat.dist_eq_sub_of_le h₁]
    exact (Nat.modEq_iff_dvd' h₁).mp hv'
  · rw [Nat.dist_eq_sub_of_le_right h₁]
    exact (Nat.modEq_iff_dvd' h₁).mp hv'.symm

theorem test_dvd {j : ℕ} (hs : S ⊆ F) (hy : ∀ i ∈ S, 0 < y i) (hε : ε = 1 ∨ ε = -1)
    (hr : ∀ i ∈ S, (x i : ℤ) = ε * y i + D) (ht : test F S x y A B D ε j) :
    (D / D.gcd (S.lcm y)) ^ (j + 1) ∣
      Nat.dist ((∏ i ∈ F, x i) * A) ((∏ i ∈ F, y i) * B) := by
  exact (dvd_mul_left _ _).trans (test_strong hs hy hε hr ht)

theorem reverse_strong {j : ℕ}
    (hs : test (Ioc 0 k) S (fun i ↦ m + (k + 1 - i)) (fun i ↦ n + i)
      A B (m + n + k + 1) (-1) j) (hi : S ⊆ Ioc 0 k) :
    let g := (tail (Ioc 0 k) S (fun i ↦ m + (k + 1 - i)) A).gcd
      (tail (Ioc 0 k) S (fun i ↦ n + i) B)
    g * ((m+n+k+1) / (m+n+k+1).gcd (S.lcm fun i ↦ n+i)) ^ (j + 1) ∣
      Nat.dist (prodI m k * A) (prodI n k * B) := by
  have hy : ∀ i ∈ S, 0 < n + i := fun _ h ↦ Nat.add_pos_right n (mem_Ioc.mp (hi h)).1
  have hr : ∀ i ∈ S, ((m + (k + 1 - i) : ℕ) : ℤ) = (-1) * ↑(n + i) + ↑(m+n+k+1) := by
    intro i h
    have := mem_Ioc.mp (hi h)
    rw [neg_one_mul]
    omega
  have ht := test_strong hi hy (Or.inr rfl) hr hs
  rwa [reverse_prod,consecutive] at ht

theorem reverse_dvd {j : ℕ}
    (hs : test (Ioc 0 k) S (fun i ↦ m + (k + 1 - i)) (fun i ↦ n + i)
      A B (m + n + k + 1) (-1) j) (hi : S ⊆ Ioc 0 k) :
    ((m+n+k+1) / (m+n+k+1).gcd (S.lcm fun i ↦ n+i)) ^ (j + 1) ∣
      Nat.dist (prodI m k * A) (prodI n k * B) := by
  exact (dvd_mul_left _ _).trans (reverse_strong hs hi)

theorem reverse_single_strong {i j : ℕ}
    (hs : test (Ioc 0 k) {i} (fun i ↦ m + (k + 1 - i)) (fun i ↦ n + i)
      A B (m + n + k + 1) (-1) j) (hi : i ∈ Ioc 0 k) :
    let g := (tail (Ioc 0 k) {i} (fun i ↦ m + (k + 1 - i)) A).gcd
      (tail (Ioc 0 k) {i} (fun i ↦ n + i) B)
    g * ((m+n+k+1) / (m+n+k+1).gcd (n+i)) ^ (j + 1) ∣
      Nat.dist (prodI m k * A) (prodI n k * B) := by
  simpa using reverse_strong hs (singleton_subset_iff.mpr hi)

theorem reverse_single_dvd {i j : ℕ}
    (hs : test (Ioc 0 k) {i} (fun i ↦ m + (k + 1 - i)) (fun i ↦ n + i)
      A B (m + n + k + 1) (-1) j) (hi : i ∈ Ioc 0 k) :
    ((m+n+k+1) / (m+n+k+1).gcd (n+i)) ^ (j + 1) ∣ Nat.dist (prodI m k * A) (prodI n k * B) := by
  simpa using reverse_dvd hs (singleton_subset_iff.mpr hi)

/-- 不相交的等长区间在正向和反向均逐项严格增大。此处只要求逐项不等式。 -/
theorem strict_bound (hs : S ⊆ F) (hne : S.Nonempty) (ha : 0 < A)
    (hy : ∀ i ∈ F, 0 < y i) (hx : ∀ i ∈ F, y i < x i)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ F, (x i : ℤ) = ε * y i + D)
    (he : (∏ i ∈ F, x i) * A = (∏ i ∈ F, y i) * B) (j : ℕ) :
    let a := tail F S x A
    let b := tail F S y B
    a < b ∧ a.gcd b * precision S y D (S.lcm y) ε j ≤ (ε ^ #S * b - a).natAbs := by
  have ht := valid hs hy hε hr he j
  rw [← split hs x A,← split hs y B] at he
  have hp : 0 < tail F S x A := by
    apply Nat.mul_pos ha
    exact prod_pos fun i hi ↦ (hy i (mem_sdiff.mp hi).1).trans (hx i (mem_sdiff.mp hi).1)
  have hl : tail F S x A < tail F S y B := by
    apply Nat.lt_of_mul_lt_mul_left (a := ∏ i ∈ S, y i)
    rw [← he]
    exact Nat.mul_lt_mul_of_pos_right
      (prod_lt_prod_of_nonempty₀ (fun i hi ↦ hy i (hs hi)) (fun i hi ↦ hx i (hs hi)) hne) hp
  refine ⟨hl,ht.2.2.1 ?_⟩
  apply Nat.pos_of_ne_zero
  rw [ne_eq,Int.natAbs_eq_zero,sub_eq_zero]
  intro h
  have hh := congrArg Int.natAbs h
  have hu : ε.natAbs = 1 := by rcases hε with rfl|rfl <;> norm_num
  rw [Int.natAbs_mul,Int.natAbs_pow,hu,one_pow,one_mul,Int.natAbs_natCast,
    Int.natAbs_natCast] at hh
  exact hl.ne hh.symm

/-- 若某个保留集的窗口商大于一，该集单独在足够阶数的检验就与原乘积等式等价。 -/
theorem test_iff (hs : S ⊆ F) (hy : ∀ i ∈ F, 0 < y i)
    (hε : ε = 1 ∨ ε = -1) (hr : ∀ i ∈ F, (x i : ℤ) = ε * y i + D)
    (hq : 1 < D / D.gcd (S.lcm y)) :
    let L := (∏ i ∈ F, x i) * A
    let R := (∏ i ∈ F, y i) * B
    let Q := D / D.gcd (S.lcm y)
    test F S x y A B D ε (Nat.log Q (max L R)) ↔ L = R := by
  dsimp only
  constructor
  · intro h
    have hd := test_dvd hs (fun i hi ↦ hy i (hs hi)) hε (fun i hi ↦ hr i (hs hi)) h
    have ht := Nat.lt_pow_succ_log_self hq (max ((∏ i ∈ F, x i) * A) ((∏ i ∈ F, y i) * B))
    rw [Nat.succ_eq_add_one] at ht
    by_contra hne
    have := Nat.le_of_dvd (Nat.dist_pos_of_ne hne) hd
    unfold Nat.dist at this
    omega
  · intro h
    exact valid hs hy hε hr h _

end Erdos677.SignedDeletion
