module

public import LeanSmallProblems.Erdos677.BinomialShift
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# 大点插值的分块二项式基

用总次数至多 D、第二变量次数小于 k 的全部单项式作指标。
第一变量按长度 k 分块，允许 D 大于 k。求值参数为平移后的坐标。
-/

@[expose] public section
namespace Erdos677.JetBox
open Finset

/-- 高度至多 H 的任意有限族非负整数，在一个齐次方程下的系数盒。 -/
theorem pigeonhole {ι : Type*} [Fintype ι] {B H : ℕ} (v : ι → ℕ) (hv : ∀ i, v i ≤ H)
    (hbox : Fintype.card ι * (B * H) + 1 < (B + 1) ^ Fintype.card ι) :
    ∃ c : ι → ℤ, c ≠ 0 ∧ (∀ i, (c i).natAbs ≤ B) ∧
      ∑ i, c i * (v i : ℤ) = 0 := by
  classical
  let val (c : ι → Fin (B + 1)) := ∑ i, (c i).val * v i
  have bound (c : ι → Fin (B + 1)) : val c ≤ Fintype.card ι * (B * H) := by
    have ht := sum_le_card_nsmul (univ : Finset ι) (fun i ↦ (c i).val * v i) (B * H)
      (fun i _ ↦ Nat.mul_le_mul (Nat.le_of_lt_succ (c i).isLt) (hv i))
    simpa only [card_univ, smul_eq_mul] using ht
  let f (c : ι → Fin (B + 1)) : Fin (Fintype.card ι * (B * H) + 1) :=
    ⟨val c,Nat.lt_succ_of_le (bound c)⟩
  have hc : Fintype.card (Fin (Fintype.card ι * (B * H) + 1)) <
      Fintype.card (ι → Fin (B + 1)) := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using hbox
  obtain ⟨c,d,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  refine ⟨fun i ↦ ((c i).val : ℤ) - (d i).val,?_,?_,?_⟩
  · intro h
    apply hne
    funext i
    have hi := congrFun h i
    simp only [Pi.zero_apply, sub_eq_zero, Nat.cast_inj] at hi
    exact Fin.ext hi
  · intro i
    have h₁ := (c i).isLt
    have h₂ := (d i).isLt
    change (((c i).val : ℤ) - (d i).val).natAbs ≤ B
    omega
  · have h : val c = val d := congrArg Fin.val he
    simp only [sub_mul, sum_sub_distrib, sub_eq_zero]
    unfold val at h
    exact_mod_cast h

abbrev Index (k D : ℕ) := Σ b : Fin (min k (D + 1)), Fin (D + 1 - b.val)

def block (k a x : ℕ) : ℕ := (x.choose k) ^ (a / k) * x.choose (a % k)

def value {k D : ℕ} (c : Index k D → ℤ) (x y : ℕ) : ℤ :=
  ∑ u, c u * (block k u.2.val x * y.choose u.1.val : ℕ)

theorem block_le (k a x : ℕ) : block k a x ≤ x ^ a := by
  calc
    _ ≤ (x ^ k) ^ (a / k) * x ^ (a % k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _) (Nat.choose_le_pow _ _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem choose_lower {x h : ℕ} (hx : 2 * h ≤ x) :
    x ^ h ≤ (2 ^ h * h.factorial) * x.choose h := by
  have hh := Nat.pow_sub_le_descFactorial x h
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hh
  calc
    _ ≤ (2 * (x + 1 - h)) ^ h := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow,mul_assoc]; exact Nat.mul_le_mul_left _ hh

theorem block_lower {k : ℕ} (hk : 0 < k) (a : ℕ) :
    ∃ C : ℕ, ∀ x ≥ 2 * k, x ^ a ≤ C * block k a x := by
  refine ⟨(2 ^ k * k.factorial) ^ (a / k) * (2 ^ (a % k) * (a % k).factorial), ?_⟩
  intro x hx
  have hm := Nat.mod_lt a hk
  have hn := Nat.mul_le_mul (Nat.pow_le_pow_left (choose_lower hx) (a / k))
    (choose_lower (x := x) (h := a % k) (by omega))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, mul_pow, mul_mul_mul_comm] at hn
  exact hn



/-- 分块不影响指标数。 -/
theorem card_index (k D : ℕ) :
    Fintype.card (Index k D) =
      min k (D + 1) * (D + 1) - min k (D + 1) * (min k (D + 1) - 1) / 2 := by
  let l := min k (D + 1)
  have h : (∑ i ∈ range l, (D + 1 - i)) + (∑ i ∈ range l, i) = l * (D + 1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ range l, (D + 1) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        unfold l at hi'
        omega
      _ = _ := by simp
  simp only [Index,Fintype.card_sigma,Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ D + 1 - i)]
  rw [sum_range_id] at h
  exact Nat.eq_sub_of_add_eq h

private theorem index_eq {k D : ℕ} {u v : Index k D}
    (hb : u.1.val = v.1.val) (ha : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨b,a⟩
  rcases v with ⟨d,z⟩
  have h : b = d := Fin.ext hb
  subst d
  have h : a = z := Fin.ext ha
  subst z
  rfl

/-- 系数不全为零时有非零取值。先取最小的第二指标，再令第一变量足够大。 -/
theorem value_nonzero {k D B : ℕ} (hk : 0 < k) {c : Index k D → ℤ}
    (hne : c ≠ 0) (hc : ∀ u, (c u).natAbs ≤ B) :
    ∃ x y : ℕ, y < k ∧ value c x y ≠ 0 := by
  let S := univ.filter fun u ↦ c u ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨u,hu⟩ := Function.ne_iff.mp hne
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨w,hw,hmin⟩ := exists_min_image S (fun u ↦ u.1.val) hs
  let T := S.filter fun u ↦ u.1.val = w.1.val
  obtain ⟨u,hu,hmax⟩ := exists_max_image T (fun u ↦ u.2.val)
    (show T.Nonempty from ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩)
  obtain ⟨hus,hub⟩ := mem_filter.mp hu
  have hcu : c u ≠ 0 := (mem_filter.mp hus).2
  obtain ⟨C,hC⟩ := block_lower hk u.2.val
  let N := Fintype.card (Index k D)
  let x := 2 * k + C * (N * B)
  have hx : 2 * k ≤ x := Nat.le_add_right _ _
  have hxp : 0 < x := by omega
  let f (v : Index k D) := c v * (block k v.2.val x * u.1.val.choose v.1.val : ℕ)
  have main : block k u.2.val x ≤ (f u).natAbs := by
    simpa [f,Int.natAbs_mul] using Nat.mul_le_mul_right (block k u.2.val x)
      (show 1 ≤ (c u).natAbs from Int.natAbs_pos.mpr hcu)
  have rest (v : Index k D) (hv : v ∈ univ.erase u) :
      x * (f v).natAbs ≤ B * x ^ u.2.val := by
    by_cases hz : c v = 0
    · simp [f,hz]
    have hvs : v ∈ S := mem_filter.mpr ⟨mem_univ v,hz⟩
    have hi := hmin v hvs
    by_cases hb : u.1.val < v.1.val
    · simp [f,Nat.choose_eq_zero_of_lt hb]
    have hbe : v.1.val = u.1.val := by omega
    have hj := hmax v (mem_filter.mpr ⟨hvs,hbe.trans hub⟩)
    have hlt : v.2.val < u.2.val := by
      exact lt_of_le_of_ne hj (fun he ↦ (mem_erase.mp hv).1 (index_eq hbe he))
    simp only [f,hbe,Nat.choose_self,mul_one,Int.natAbs_mul,Int.natAbs_natCast]
    rw [mul_left_comm]
    apply Nat.mul_le_mul (hc v)
    exact (Nat.mul_le_mul_left x (block_le _ _ _)).trans
      ((pow_succ' x v.2.val).symm.le.trans (Nat.pow_le_pow_right hxp hlt))
  refine ⟨x,u.1.val,lt_of_lt_of_le u.1.isLt (min_le_left _ _),?_⟩
  intro he
  have hh : f u + ∑ v ∈ univ.erase u, f v = 0 := (add_sum_erase univ f (mem_univ u)).trans he
  have hr : x * (f u).natAbs ≤ N * B * x ^ u.2.val := by
    rw [eq_neg_of_add_eq_zero_left hh,Int.natAbs_neg]
    apply (Nat.mul_le_mul_left x (Int.natAbs_sum_le _ _)).trans
    rw [Finset.mul_sum]
    have hb := sum_le_card_nsmul _ _ _ rest
    rw [smul_eq_mul] at hb
    rw [mul_assoc]
    exact hb.trans (Nat.mul_le_mul_right _ (card_le_univ _))
  have hh' : x * x ^ u.2.val ≤ C * (N * B) * x ^ u.2.val := by
    apply (Nat.mul_le_mul_left x ((hC x hx).trans (Nat.mul_le_mul_left _ main))).trans
    rw [mul_left_comm,mul_assoc C]
    exact Nat.mul_le_mul_left _ hr
  have : x ≤ C * (N * B) := Nat.le_of_mul_le_mul_right hh' (pow_pos hxp _)
  unfold x at this
  omega


theorem at_start_bound {k D m n : ℕ} (hk : 0 < k) (hn : n + k ≤ m) (u : Index k D) :
    block k u.2.val (k + m) * (k + n).choose u.1.val ≤ (2 * m) ^ D := by
  have hl := u.1.isLt
  have hu := u.2.isLt
  apply (Nat.mul_le_mul (block_le _ _ _) (Nat.choose_le_pow _ _)).trans
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (show k + m ≤ 2 * m by omega) _)
      (Nat.pow_le_pow_left (show k + n ≤ 2 * m by omega) _)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- 系数盒边长满足整数幂条件即足够。 -/
theorem box_large {N H B : ℕ} (hn : 1 ≤ N) (hb : 0 < B)
    (he : 2 * N * H ≤ B ^ (N - 1)) :
    N * (B * H) + 1 < (B + 1) ^ N := by
  have hm : 2 * (N * (B * H)) ≤ B ^ N := by
    calc
      _ = 2 * N * H * B := by ring
      _ ≤ B ^ (N - 1) * B := Nat.mul_le_mul_right _ he
      _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hn]
  have hpow : B ^ N < (B + 1) ^ N := Nat.pow_lt_pow_left (Nat.lt_succ_self B) (by omega)
  have hp := pow_pos hb N
  omega

/-- 只用整数幂刻画向上取整的根，保留两侧界。 -/
theorem coefficient_size {A e : ℕ} (ha : 0 < A) (he : 0 < e) :
    ∃ B : ℕ, 0 < B ∧ A ≤ B ^ e ∧ (B - 1) ^ e < A ∧ B ^ e ≤ 2 ^ e * A := by
  have hh : ∃ B : ℕ, A ≤ B ^ e := ⟨A, Nat.le_self_pow (by omega) _⟩
  let B := Nat.find hh
  have he₁ : A ≤ B ^ e := Nat.find_spec hh
  have hb : B ≠ 0 := by
    intro h
    rw [h,zero_pow he.ne'] at he₁
    omega
  have he₂ : (B - 1) ^ e < A := lt_of_not_ge (Nat.find_min hh (show B - 1 < B by omega))
  refine ⟨B,by omega,he₁,he₂,?_⟩
  by_cases h : B = 1
  · rw [h,one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    _ ≤ (2 * (B - 1)) ^ e := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ he₂.le

theorem card_index_ge {k D : ℕ} (hk : 0 < k) (hd : 0 < D) :
    2 ≤ Fintype.card (Index k D) := by
  let u : Index k D := ⟨⟨0,by omega⟩,⟨0,by simp⟩⟩
  let v : Index k D := ⟨⟨0,by omega⟩,⟨1,by simpa⟩⟩
  have h : u ≠ v := by
    intro he
    have hh := congrArg (fun t : Index k D ↦ t.2.val) he
    exact Nat.zero_ne_one hh
  exact Fintype.one_lt_card_iff.mpr ⟨u,v,h⟩

/-- 大点处非平凡的分块二项式插值。边长满足上取整的精确条件。 -/
theorem interpolate {k D m n : ℕ} (hk : 0 < k) (hd : 0 < D) (hn : n + k ≤ m) :
    let N := Fintype.card (Index k D)
    let A := 2 * N * (2 * m) ^ D
    ∃ B : ℕ, A ≤ B ^ (N - 1) ∧ (B - 1) ^ (N - 1) < A ∧ B ^ (N - 1) ≤ 2 ^ (N - 1) * A ∧
      ∃ c : Index k D → ℤ, c ≠ 0 ∧ (∀ u, (c u).natAbs ≤ B) ∧
        value c (k + m) (k + n) = 0 ∧ ∃ x y : ℕ, y < k ∧ value c x y ≠ 0 := by
  intro N A
  have hN : 2 ≤ N := card_index_ge hk hd
  have ha : 0 < A := by
    have hm : 0 < m := by omega
    unfold A
    positivity
  obtain ⟨B,hb,he,hl,hu⟩ := coefficient_size ha (show 0 < N - 1 by omega)
  have hbox := box_large (show 1 ≤ N by omega) hb he
  obtain ⟨c,hne,hc,hv⟩ := pigeonhole _ (at_start_bound (D := D) hk hn) hbox
  exact ⟨B,he,hl,hu,c,hne,hc,hv,value_nonzero hk hne hc⟩

/-- 分块也保留整表同余。每个因子单独平移，模数只去除一次 lcm。 -/
theorem value_mod {k D m n : ℕ} (hk : 0 < k) (c : Index k D → ℤ)
    {z : ℕ × ℕ} (hz : z ∈ Packets.grid k) :
    value c (k + m) (k + n) ≡ value c (k - z.1) (k - z.2)
      [ZMOD Packets.packet m n k z] := by
  have hx := (mem_Ioc.mp (mem_product.mp hz).1).2
  have hy := (mem_Ioc.mp (mem_product.mp hz).2).2
  have hm : Packets.cell m n z ∣ m + z.1 := Nat.gcd_dvd_left _ _
  have hn : Packets.cell m n z ∣ n + z.2 := Nat.gcd_dvd_right _ _
  apply Int.ModEq.sum
  intro u _
  have h₀ := Packets.choose_shift (k - z.1) hm (le_refl k)
  have h₁ := Packets.choose_shift (k - z.1) hm (Nat.mod_lt u.2.val hk).le
  have h₂ := Packets.choose_shift (k - z.2) hn (show u.1.val ≤ k by
    have := u.1.isLt
    omega)
  rw [show m + z.1 + (k - z.1) = k + m by omega] at h₀ h₁
  rw [show n + z.2 + (k - z.2) = k + n by omega] at h₂
  simp only [block,Nat.cast_mul,Nat.cast_pow]
  exact (Int.ModEq.refl (c u)).mul (((h₀.pow _).mul h₁).mul h₂)

theorem value_dvd {k D m n : ℕ} (hk : 0 < k) {c : Index k D → ℤ}
    (he : value c (k + m) (k + n) = 0) {z : ℕ × ℕ} (hz : z ∈ Packets.grid k) :
    (Packets.packet m n k z : ℤ) ∣ value c (k - z.1) (k - z.2) := by
  have h := (value_mod (m := m) (n := n) hk c hz).symm
  rwa [he,Int.modEq_zero_iff_dvd] at h

end Erdos677.JetBox
