module

public import LeanSmallProblems.Erdos677.Deficit
public import LeanSmallProblems.Erdos677.Failure

/-!
# Erdős 677 的失败格与部分匹配

将最小共同乘数和行列覆盖结合。允许先指定一个任意的共同乘数，
再在剩余的失败格中寻找行列均不重复的匹配。
-/

@[expose] public section
namespace Erdos677.Deficit
open Finset Packets Readout Signal Period Erdos677.Height

variable {m n k t r A B : ℕ}

def matching (k r : ℕ) (E : ℕ → ℕ → Prop) : Prop :=
  ∃ I : Finset ↥(Ioc 0 k), r ≤ #I ∧ ∃ f : ↥(Ioc 0 k) → ℕ, Function.Injective f ∧
    ∀ i ∈ I, f i ∈ Ioc 0 k ∧ E i (f i)

/-- 加入 k-r 个备用列，把部分匹配归入 Hall 定理。 -/
theorem matching_of_cover {E : ℕ → ℕ → Prop} (hr : r ≤ k)
    (h : ∀ I ⊆ Ioc 0 k, ∀ J ⊆ Ioc 0 k, (∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k,
      E i j → i ∈ I ∨ j ∈ J) → r ≤ #I + #J) : matching k r E := by
  classical
  let N (i : ↥(Ioc 0 k)) := (Ioc 0 k).filter (E i)
  let D := Ioc k (k + (k - r))
  have hd : #D = k - r := by simp [D]
  have hall : ∀ W : Finset ↥(Ioc 0 k), #W ≤ #(W.biUnion fun i ↦ N i ∪ D) := by
    intro W
    rcases W.eq_empty_or_nonempty with hw | ⟨w,hw⟩
    · simp [hw]
    let U := W.image Subtype.val
    let V := W.biUnion N
    have hu : U ⊆ Ioc 0 k := by
      intro i hi
      obtain ⟨a,_,rfl⟩ := mem_image.mp hi
      exact a.property
    have hv : V ⊆ Ioc 0 k := by
      intro j hj
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp hi).1
    have hh := h (Ioc 0 k \ U) sdiff_subset V hv (by
      intro i hi j hj he
      by_cases ha : i ∈ U
      · obtain ⟨a,hwa,rfl⟩ := mem_image.mp ha
        exact .inr (mem_biUnion.mpr ⟨a,hwa,mem_filter.mpr ⟨hj,he⟩⟩)
      exact .inl (mem_sdiff.mpr ⟨hi,ha⟩))
    have hc : #U = #W := card_image_of_injective _ Subtype.val_injective
    have hb := card_le_card hu
    rw [card_sdiff_of_subset hu,Nat.card_Ioc,Nat.sub_zero,hc] at hh
    rw [Nat.card_Ioc,Nat.sub_zero,hc] at hb
    have hs : V ∪ D ⊆ W.biUnion fun i ↦ N i ∪ D := by
      intro j hj
      rcases mem_union.mp hj with ha|ha
      · obtain ⟨i,hi,hn⟩ := mem_biUnion.mp ha
        exact mem_biUnion.mpr ⟨i,hi,mem_union_left _ hn⟩
      exact mem_biUnion.mpr ⟨w,hw,mem_union_right _ ha⟩
    have he : Disjoint V D := disjoint_left.mpr fun _ hj hj' ↦
      (mem_Ioc.mp (hv hj)).2.not_gt (mem_Ioc.mp hj').1
    apply le_trans _ (card_le_card hs)
    rw [card_union_of_disjoint he,hd]
    omega
  obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_exists_injective _).mp hall
  let I := univ.filter fun i ↦ f i ∈ N i
  refine ⟨I,?_,f,hf,fun i hi ↦ mem_filter.mp (mem_filter.mp hi).2⟩
  have hc := card_filter_add_card_filter_not (s := univ) (fun i ↦ f i ∈ N i)
  rw [card_univ,Fintype.card_coe,Nat.card_Ioc,Nat.sub_zero] at hc
  have hu : #(univ.filter fun i ↦ f i ∉ N i) ≤ #D := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro i hi
    exact (mem_union.mp (hf' i)).resolve_left (mem_filter.mp hi).2
  unfold I
  omega

def residual (m n k A B t i j : ℕ) :=
  ¬ fits m n k {(i,j)} (t*A) (t*B)

def capacity (m k : ℕ) (I : Finset ℕ) :=
  ∏ i ∈ I, (m+i) / (m+i).gcd (Nat.lcmUpto k)

/-- 用去掉低层因子的行列容量。公共乘数 t 只出现一次。 -/
theorem cover_dvd {I J : Finset ℕ} (h : ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k,
    residual m n k A B t i j → i ∈ I ∨ j ∈ J) :
    cost m n k A B (grid k) ∣ t * (capacity m k I * capacity n k J) := by
  have hp := powers (m := m) (n := n) (k := k) (A := A) (B := B)
    (S := grid k) (t := t * (capacity m k I * capacity n k J)) Subset.rfl (fun _ ↦ 1)
  simp only [pow_one] at hp
  apply hp.mpr
  rintro ⟨i,j⟩ hz
  by_cases hf : fits m n k {(i,j)} (t*A) (t*B)
  · have hd := (multiply_iff (singleton_subset_iff.mpr hz)).mpr hf
    simp only [cost,prod_singleton] at hd
    exact dvd_mul_of_dvd_left hd _
  apply (part_dvd _ _ _ _ _ _).trans
  apply dvd_mul_of_dvd_right
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  have hl := Nat.lcmUpto_pos k
  rcases h i hi j hj hf with ha|ha
  · apply dvd_mul_of_dvd_left
    apply dvd_trans _ (dvd_prod_of_mem (fun a ↦ (m+a) / (m+a).gcd (Nat.lcmUpto k)) ha)
    exact (outside_iff hl).mpr ((Nat.gcd_dvd_left _ _).trans ((outside_iff hl).mp dvd_rfl))
  · apply dvd_mul_of_dvd_right
    apply dvd_trans _ (dvd_prod_of_mem (fun a ↦ (n+a) / (n+a).gcd (Nat.lcmUpto k)) ha)
    exact (outside_iff hl).mpr ((Nat.gcd_dvd_right _ _).trans ((outside_iff hl).mp dvd_rfl))

theorem bounds {I : Finset ℕ} (hs : I ⊆ Ioc 0 k) (hn : n ≤ m) :
    0 < capacity n k I ∧ capacity n k I ≤ (m + k) ^ #I := by
  constructor
  · apply prod_pos
    intro i hi
    have hx := (mem_Ioc.mp (hs hi)).1
    exact Nat.div_pos (Nat.gcd_le_left _ (by omega))
      (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _))
  apply prod_le_pow_card
  intro i hi
  exact (Nat.div_le_self _ _).trans (Nat.add_le_add hn (mem_Ioc.mp (hs hi)).2)

theorem spread (hm : n + k ≤ m) (hr : r ≤ k) (ht : 0 < t)
    (hd : t * (m + k) ^ (r - 1) < cost m n k A B (grid k)) :
    matching k r (residual m n k A B t) := by
  apply matching_of_cover hr
  intro I hi J hj hc
  by_contra! h
  have hu := bounds hi (le_refl m)
  have hv := bounds hj (show n ≤ m by omega)
  apply hd.not_ge
  apply (Nat.le_of_dvd (Nat.mul_pos ht (Nat.mul_pos hu.1 hv.1)) (cover_dvd hc)).trans
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul hu.2 hv.2).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- 若两个最小公倍数不同，则在补入 t 后仍有至少 r 个行列互异的失败格。 -/
theorem forced (hk : 0 < k) (hm : n + k ≤ m) (hr : r ≤ k) (ht : 0 < t)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k))
    (hu : t * (m + k) ^ (r - 1) * (24 * k * (m + k)) ^ k < ((m + 1) ^ 2) ^ k)
    (hne : lcmInterval m k ≠ lcmInterval n k) :
    matching k r (residual m n k (coef n m k) (coef m n k) t) := by
  apply spread hm hr ht
  by_contra! h
  exact hne (gap hk hm hb ((Nat.mul_le_mul_right _ h).trans_lt hu))

/-- 多项式高度给出随次数增长的匹配规模。 -/
theorem polynomial {a : ℕ} (hk : 0 < k) (hm : n + k ≤ m) (hr : r ≤ k)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k))
    (hl : 50 * k ≤ m + k) (ha : (25 * k) ^ a ≤ m + k)
    (hd : k ≤ a * (k - (r - 1))) (hne : lcmInterval m k ≠ lcmInterval n k) :
    matching k r (fun i j ↦ ¬ passes m n k i j) := by
  let N := m + k
  have hp : 0 < N := by unfold N; omega
  have hh : (25*k)^k ≤ N^(k - (r-1)) := by
    apply (Nat.pow_le_pow_right (by omega : 0 < 25*k) hd).trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left ha _
  have he : N^(r-1) * (25*k)^k ≤ N^k := by
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have hw : N * (24*N) < 25*(m+1)^2 := by
    unfold N
    nlinarith [Nat.mul_le_mul_right (m+k) hl]
  have hu : 1 * N^(r-1) * (24*k*N)^k < ((m+1)^2)^k := by
    apply Nat.lt_of_mul_lt_mul_right (a := 25^k)
    calc
      _ = (N^(r-1) * (25*k)^k) * (24*N)^k := by
        simp only [one_mul,mul_pow]; ring
      _ ≤ N^k * (24*N)^k := Nat.mul_le_mul_right _ he
      _ < _ := by rw [← mul_pow,← mul_pow,mul_comm _ 25]; exact Nat.pow_lt_pow_left hw hk.ne'
  have heq : residual m n k (coef n m k) (coef m n k) 1 = (fun i j ↦ ¬ passes m n k i j) := by
    funext i j
    simp [residual,fits,passes]
  rw [← heq]
  exact forced hk hm hr (by decide : 0 < 1) hb hu hne

theorem majority (hk : 0 < k) (hm : n + k ≤ m)
    (hb : (m + 1) ^ k ≤ limit k (Signal.total m n k))
    (ha : (25 * k) ^ 2 ≤ m + k) (hne : lcmInterval m k ≠ lcmInterval n k) :
    matching k (k / 2 + 1) (fun i j ↦ ¬ passes m n k i j) :=
  polynomial hk hm (by omega) hb (by nlinarith) ha (by omega) hne

end Erdos677.Deficit
