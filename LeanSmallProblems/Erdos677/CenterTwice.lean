module

public import LeanSmallProblems.Erdos677.CenterProbe
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# 任意逼近方向上的两解上界

沿固定直线把两个区间的各项分别乘以分母、分子，随后各项同加 t。
两组乘积之比的对数以一族正权重加权求导。随 t 增大，
后面各项的相对权重严格增大，因此导数最多一次为零。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Finset Literature Period

section Crossing

variable {S : Finset ℕ} {x y : ℕ → ℝ} {s t : ℝ}

private lemma weighted {a b g : ℕ → ℝ}
    (hab : ∀ i ∈ S, ∀ j ∈ S, i < j → a j * b i < a i * b j)
    (hg : StrictMonoOn g S) (hS : ∃ i ∈ S, ∃ j ∈ S, i < j) :
    (∑ i ∈ S, b i) * (∑ i ∈ S, a i * g i) <
      (∑ i ∈ S, a i) * (∑ i ∈ S, b i * g i) := by
  let K i j := (g j - g i) * (a i * b j - a j * b i)
  have hp i (hi : i ∈ S) j (hj : j ∈ S) (h : i < j) : 0 < K i j :=
    mul_pos (sub_pos.mpr (hg hi hj h)) (sub_pos.mpr (hab i hi j hj h))
  have hn i (hi : i ∈ S) j (hj : j ∈ S) : 0 ≤ K i j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (hp i hi j hj h).le
    · simp [K,h]
    · rw [show K i j = K j i by unfold K; ring]
      exact (hp j hj i hi h).le
  obtain ⟨i,hi,j,hj,h⟩ := hS
  have hsum : 0 < ∑ i ∈ S, ∑ j ∈ S, K i j :=
    sum_pos' (fun p h₁ ↦ sum_nonneg (hn p h₁))
      ⟨i,hi,sum_pos' (hn i hi) ⟨j,hj,hp i hi j hj h⟩⟩
  have he (p q) : K p q =
      a p * (b q * g q) - (a p * g p) * b q - b p * (a q * g q) + (b p * g p) * a q := by
    unfold K
    ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul_sum] at hsum
  linarith only [hsum]

private noncomputable def wt (x y : ℕ → ℝ) (t : ℝ) (i : ℕ) := 1 / ((x i + t) * (y i + t))

private noncomputable def slope (S : Finset ℕ) (x y : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ S, wt x y t i * (y i - x i)

private noncomputable def level (S : Finset ℕ) (x y : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ S, (Real.log (x i + t) - Real.log (y i + t))

private lemma slope_pos (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ i ∈ S, 0 < y i)
    (hmx : StrictMonoOn x S) (hmy : StrictMonoOn y S)
    (hd : StrictMonoOn (fun i ↦ y i - x i) S)
    (hS : ∃ i ∈ S, ∃ j ∈ S, i < j) (hs : 0 ≤ s) (hst : s < t)
    (h : 0 ≤ slope S x y s) : 0 < slope S x y t := by
  have ht := hs.trans hst.le
  have hp (z : ℕ → ℝ) (hm : StrictMonoOn z S)
      (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i < j) :
      (z i + s) * (z j + t) < (z j + s) * (z i + t) := by
    linarith only [mul_pos (sub_pos.mpr (hm hi hj hij)) (sub_pos.mpr hst)]
  have hw i (hi : i ∈ S) j (hj : j ∈ S) (hij : i < j) :
      wt x y s j * wt x y t i < wt x y s i * wt x y t j := by
    have hi₁ := hx i hi
    have hi₂ := hy i hi
    have hj₁ := hx j hj
    have hj₂ := hy j hj
    unfold wt
    rw [div_mul_div_comm,div_mul_div_comm,one_mul]
    apply one_div_lt_one_div_of_lt (by positivity)
    have he := mul_lt_mul_of_pos_right (hp x hmx i hi j hj hij)
      (by positivity : 0 < (y i + s) * (y j + t))
    have he' := mul_lt_mul_of_pos_left (hp y hmy i hi j hj hij)
      (by positivity : 0 < (x j + s) * (x i + t))
    simpa only [mul_comm,mul_assoc,mul_left_comm] using he.trans he'
  have hwt {r : ℝ} (hr : 0 ≤ r) : 0 ≤ ∑ i ∈ S, wt x y r i :=
    sum_nonneg fun i hi ↦ (one_div_pos.mpr (mul_pos (add_pos_of_pos_of_nonneg (hx _ hi) hr)
      (add_pos_of_pos_of_nonneg (hy _ hi) hr))).le
  exact pos_of_mul_pos_right ((mul_nonneg (hwt ht) h).trans_lt
    (weighted hw hd hS)) (hwt hs)

private lemma slope_deriv (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ i ∈ S, 0 < y i)
    (ht : 0 ≤ t) : HasDerivAt (level S x y) (slope S x y t) t := by
  unfold level slope
  apply HasDerivAt.fun_sum
  intro i hi
  have hx' := add_pos_of_pos_of_nonneg (hx _ hi) ht
  have hy' := add_pos_of_pos_of_nonneg (hy _ hi) ht
  convert (((hasDerivAt_id' t).const_add (x i)).log hx'.ne').sub
    (((hasDerivAt_id' t).const_add (y i)).log hy'.ne') using 1
  unfold wt
  field_simp
  ring

private lemma slope_zero (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ i ∈ S, 0 < y i)
    (hs : 0 ≤ s) (hst : s < t) (he : level S x y s = level S x y t) :
    ∃ r ∈ Set.Ioo s t, slope S x y r = 0 :=
  exists_hasDerivAt_eq_zero hst
    (fun _ hu ↦ (slope_deriv hx hy (hs.trans hu.1)).continuousAt.continuousWithinAt) he
    (fun _ hu ↦ slope_deriv hx hy (hs.trans hu.1.le))


noncomputable def shiftedRatio (S : Finset ℕ) (x y : ℕ → ℝ) (t : ℝ) :=
  (∏ i ∈ S, (x i + t)) / ∏ i ∈ S, (y i + t)

private lemma level_eq (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ i ∈ S, 0 < y i)
    (ht : 0 ≤ t) : level S x y t = Real.log (shiftedRatio S x y t) := by
  have hp i (hi : i ∈ S) := add_pos_of_pos_of_nonneg (hx i hi) ht
  have hq i (hi : i ∈ S) := add_pos_of_pos_of_nonneg (hy i hi) ht
  unfold level shiftedRatio
  rw [Real.log_div (prod_pos hp).ne' (prod_pos hq).ne',
    Real.log_prod (fun i hi ↦ (hp i hi).ne'),Real.log_prod (fun i hi ↦ (hq i hi).ne'),
    sum_sub_distrib]

/-- 两列正数逐项严格增加，第二列减第一列亦严格增加，至少有两项。
同加任一非负实数时，给定的乘积比至多出现两次。 -/
theorem shift_twice {r : ℝ} (hx : ∀ i ∈ S, 0 < x i) (hy : ∀ i ∈ S, 0 < y i)
    (hmx : StrictMonoOn x S) (hmy : StrictMonoOn y S)
    (hd : StrictMonoOn (fun i ↦ y i - x i) S)
    (hS : ∃ i ∈ S, ∃ j ∈ S, i < j) (hr : 0 ≤ r) (hrs : r < s) (hst : s < t)
    (h₁ : shiftedRatio S x y r = shiftedRatio S x y s)
    (h₂ : shiftedRatio S x y s = shiftedRatio S x y t) : False := by
  have hs := hr.trans hrs.le
  have ht := hs.trans hst.le
  obtain ⟨p,hp,h⟩ := slope_zero hx hy hr hrs (by
    rw [level_eq hx hy hr,level_eq hx hy hs,h₁])
  obtain ⟨q,hq,h'⟩ := slope_zero hx hy hs hst (by
    rw [level_eq hx hy hs,level_eq hx hy ht,h₂])
  exact (slope_pos hx hy hmx hmy hd hS (hr.trans hp.1.le) (hp.2.trans hq.1) h.ge).ne' h'

end Crossing

variable {m n k u v A B a b q N : ℕ}

private lemma line_value (ha : 0 < A) (hu : 0 < u) (hn : n ≤ b)
    (hp : prodI a k * A = prodI b k * B)
    (hline : u * center n k + v * center a k = u * center b k + v * center m k) :
    shiftedRatio (Ioc 0 k) (fun i ↦ ↑(v * (m + i))) (fun i ↦ ↑(u * (n + i)))
      ↑(u * (b - n)) = ((v ^ k * B : ℕ) : ℝ) / ↑(u ^ k * A) := by
  have hna : b - n + n = b := Nat.sub_add_cancel hn
  have hma : v * m + u * (b - n) = v * a := by
    unfold center at hline
    linarith only [hline,congrArg (u * ·) hna]
  have hx (i : ℕ) : v * (m + i) + u * (b - n) = v * (a + i) := by
    linarith only [hma]
  have hy (i : ℕ) : u * (n + i) + u * (b - n) = u * (b + i) := by
    linarith only [congrArg (u * ·) hna]
  have hpos : 0 < prodI b k := by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _
  unfold shiftedRatio
  simp only [← Nat.cast_add,hx,hy,← Nat.cast_prod,prod_mul_distrib,prod_const,Nat.card_Ioc,
    Nat.sub_zero,consecutive]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  suffices v ^ k * prodI a k * (u ^ k * A) = v ^ k * B * (u ^ k * prodI b k) by
    exact_mod_cast this
  calc
    _ = v ^ k * u ^ k * (prodI a k * A) := by ring
    _ = _ := by rw [hp]; ring

/-- 任一非负有理斜率和任一截距。若两段有序，给定乘积比不可能有三个不同的解。 -/
theorem line_twice {m' n' m'' n'' : ℕ} (hk : 2 ≤ k) (hm : n < m)
    (ha : 0 < A) (hv : 0 < v)
    (hp : prodI m k * A = prodI n k * B) (hp' : prodI m' k * A = prodI n' k * B)
    (hp'' : prodI m'' k * A = prodI n'' k * B)
    (h₁ : u * center n k + v * center m' k = u * center n' k + v * center m k)
    (h₂ : u * center n k + v * center m'' k = u * center n'' k + v * center m k)
    (hn : n < n') (hn' : n' < n'') : False := by
  rcases le_or_gt u v with huv|huv
  · have hab : A ≤ B := by
      have hm' : prodI n k ≤ prodI m k := by
        rw [← consecutive,← consecutive]
        exact prod_le_prod fun i _ ↦ Nat.add_le_add_right hm.le i
      apply Nat.le_of_mul_le_mul_left _
        (show 0 < prodI n k by rw [← prod_Ioc_eq_prodI]; exact prod_Ioc_pos _ _)
      exact (Nat.mul_le_mul_right _ hm').trans hp.le
    have hs := Nat.mul_le_mul hab (Nat.pow_le_pow_left huv k)
    exact hn.ne (line_unique hk hm ha hv hs hp hp' h₁ hn.le).2
  have hu := hv.trans huv
  let S := Ioc 0 k
  let x (i : ℕ) : ℝ := ↑(v * (m + i))
  let y (i : ℕ) : ℝ := ↑(u * (n + i))
  have hx i (hi : i ∈ S) : 0 < x i := by
    have h := (mem_Ioc.mp hi).1
    unfold x
    positivity
  have hy i (hi : i ∈ S) : 0 < y i := by
    have h := (mem_Ioc.mp hi).1
    unfold y
    positivity
  have hmx : StrictMonoOn x S := by
    intro i _ j _ h
    unfold x
    exact_mod_cast Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left h _) hv
  have hmy : StrictMonoOn y S := by
    intro i _ j _ h
    unfold y
    exact_mod_cast Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left h _) hu
  have hd : StrictMonoOn (fun i ↦ y i - x i) S := by
    intro i _ j _ h
    change y i - x i < y j - x j
    unfold x y
    push_cast
    have hvu : (v : ℝ) < u := by exact_mod_cast huv
    have hij : (i : ℝ) < j := by exact_mod_cast h
    linarith only [mul_pos (sub_pos.mpr hvu) (sub_pos.mpr hij)]
  have hS : ∃ i ∈ S, ∃ j ∈ S, i < j :=
    ⟨1,mem_Ioc.mpr (by omega),2,mem_Ioc.mpr (by omega),by decide⟩
  have h₀ := line_value ha hu (le_refl n) hp
    (show u * center n k + v * center m k = _ from rfl)
  have h' := line_value ha hu hn.le hp' h₁
  have h'' := line_value ha hu (hn.trans hn').le hp'' h₂
  apply shift_twice hx hy hmx hmy hd hS _ _ _ (h₀.trans h'.symm) (h'.trans h''.symm)
  · positivity
  · exact_mod_cast Nat.mul_lt_mul_of_pos_left (by omega : n - n < n' - n) hu
  · exact_mod_cast Nat.mul_lt_mul_of_pos_left (by omega : n' - n < n'' - n) hu

/-- 统一的有限族表述。允许任意指定的截距，且不限高度。 -/
theorem line_card_le (S : Finset (ℕ × ℕ)) (hk : 2 ≤ k) (ha : 0 < A) (hv : 0 < v)
    (hm : ∀ z ∈ S, z.2 < z.1)
    (hp : ∀ z ∈ S, prodI z.1 k * A = prodI z.2 k * B)
    (hr : ∀ x ∈ S, ∀ y ∈ S,
      u * center x.2 k + v * center y.1 k = u * center y.2 k + v * center x.1 k) :
    #S ≤ 2 := by
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨x,hx,hmin⟩ := exists_min_image S Prod.snd h
  obtain ⟨z,hz,hmax⟩ := exists_max_image S Prod.snd h
  have inj (p) (hp : p ∈ S) (q) (hq : q ∈ S) (he : p.2 = q.2) : p = q := by
    have hd := hr p hp q hq
    rw [he] at hd
    have hc := Nat.eq_of_mul_eq_mul_left hv (Nat.add_left_cancel hd)
    unfold center at hc
    exact Prod.ext (by omega) he
  suffices S ⊆ {x,z} from (card_le_card this).trans card_le_two
  intro y hy
  rw [mem_insert,mem_singleton]
  rcases (hmin y hy).eq_or_lt with he|hl
  · exact .inl (inj x hx y hy he).symm
  rcases (hmax y hy).eq_or_lt with he|hu
  · exact .inr (inj y hy z hz he)
  exact (line_twice hk (hm x hx) ha hv (hp _ hx) (hp _ hy) (hp _ hz)
    (hr x hx y hy) (hr x hx z hz) hl hu).elim

/-- 给定同余类与周期系数对的高度带内至多两组碰撞。无需预设逼近来自哪一侧。 -/
theorem band_twice (S : Finset (ℕ × ℕ)) (hk : 2 ≤ k) (hq : 7 * k ≤ 2 * q)
    (hm : ∀ z ∈ S, z.2 + k ≤ z.1)
    (he : ∀ z ∈ S, lcmInterval z.1 k = lcmInterval z.2 k)
    (hc : ∀ z ∈ S, coef z.2 z.1 k = A ∧ coef z.1 z.2 k = B)
    (hr : ∀ z ∈ S, z.1 ≡ a [MOD q] ∧ z.2 ≡ b [MOD q])
    (hh : ∀ z ∈ S, k * N ≤ center z.2 k ∧ center z.2 k ≤ 2 * k * N) :
    #S ≤ 2 := by
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · simp [h]
  have hA : 0 < A := (hc w hw).1 ▸ coef_pos _ _ _
  have hB : 0 < B := (hc w hw).2 ▸ coef_pos _ _ _
  have hN : 0 < N := Nat.pos_of_mul_pos_left
    ((show 0 < center w.2 k by unfold center; omega).trans_le (hh w hw).2)
  obtain ⟨u,v,happrox⟩ := exists_approx (by omega : 0 < k) hA hB hN
  have hp (z) (hz : z ∈ S) : prodI z.1 k * A = prodI z.2 k * B := by
    rw [← (hc _ hz).1,← (hc _ hz).2]
    exact (exact_ratio _ _ _).mp (he _ hz)
  have hline (z) (hz : z ∈ S) :
      u * center z.2 k + 2 * k = v * center z.1 k + mark a b k q u v := by
    have ht : approx k (coef z.2 z.1 k) (coef z.1 z.2 k) N u v := by
      rwa [(hc z hz).1,(hc z hz).2]
    exact (lock (by omega) (hm z hz) (he z hz) ht (hh z hz).1 (hh z hz).2
      (hr z hz).1 (hr z hz).2 hq).2.2
  apply line_card_le (u := u) S hk hA happrox.1 _ hp
  · intro x hx y hy
    have := hline x hx
    have := hline y hy
    omega
  · intro z hz
    have := hm z hz
    omega

end Erdos677.RatioGap
