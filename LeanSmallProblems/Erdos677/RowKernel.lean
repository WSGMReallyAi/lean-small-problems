module

public import LeanSmallProblems.Erdos677.RowWindow

/-!
# 一次截断判定多项式矩阵是否存在任意次数的非零解
-/

@[expose] public section
namespace Erdos677.RowKernel
open Finset Polynomial RowWindow
noncomputable section

variable {ι κ : Type*} [Fintype ι] {A : κ → ι → ℚ[X]} {c : ι → ℚ[X]} {B : ℕ}

def mix (c : ι → ℚ[X]) (a : Fin (B + 1) → ℚ) (i : ι) :=
  ∑ m, C (a m) * shift B m.val c i

omit [Fintype ι] in
lemma small (c : ι → ℚ[X]) (a : Fin (B + 1) → ℚ) (i : ι) :
    (mix c a i).natDegree ≤ B := by
  apply natDegree_sum_le_of_forall_le
  intro m _
  exact (natDegree_C_mul_le _ _).trans (low _ _)

omit [Fintype ι] in
lemma survives (hc : ∃ i, (c i).coeff 0 ≠ 0)
    {a : Fin (B + 1) → ℚ} (ha : ∃ m, a m ≠ 0) : mix c a ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := hc
  let S := univ.filter fun m => a m ≠ 0
  have hs : S.Nonempty := by obtain ⟨m,hm⟩ := ha; exact ⟨m,mem_filter.mpr ⟨mem_univ _,hm⟩⟩
  obtain ⟨t,ht,hmin⟩ := exists_min_image S Fin.val hs
  intro he
  have hh : (mix c a i).coeff t.val = 0 := by simp [he]
  rw [mix,finsetSum_coeff,sum_eq_single t] at hh
  · rw [coeff_C_mul,shift,read (Nat.le_of_lt_succ t.isLt),coeff_X_pow_mul',
      ite_eq_left le_rfl,Nat.sub_self] at hh
    exact (mul_ne_zero (mem_filter.mp ht).2 hi) hh
  · intro u _ hu
    rw [coeff_C_mul,shift,read (Nat.le_of_lt_succ t.isLt),coeff_X_pow_mul']
    by_cases h0 : a u = 0
    · rw [h0,zero_mul]
    have hle := hmin u (mem_filter.mpr ⟨mem_univ _,h0⟩)
    rw [ite_eq_right (fun h => hu (Fin.ext (le_antisymm h hle))),mul_zero]
  simp

lemma linear (A : κ → ι → ℚ[X]) (c : ι → ℚ[X])
    (a : Fin (B + 1) → ℚ) (j : κ) :
    act A (mix c a) j = ∑ m, C (a m) * act A (shift B m.val c) j := by
  simp only [act,mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => by ring

/-- 第 j 行最高次数为 L j。只保留各行次数之和以内的未知系数就足够。 -/
theorem bounded [Fintype κ] (L : κ → ℕ) (hd : ∀ j i, (A j i).natDegree ≤ L j)
    (hc : c ≠ 0) (ha : ∀ j, act A c j = 0) :
    ∃ d : ι → ℚ[X], d ≠ 0 ∧ (∀ j, act A d j = 0) ∧ ∀ i, (d i).natDegree ≤ ∑ j, L j := by
  obtain ⟨v,hv,ht⟩ := clean hc ha
  let N := ∑ j, L j
  let w : Fin (N + 1) → ((j : κ) × Fin (L j)) → ℚ :=
    fun m p => (act A (shift N m.val v) p.1).coeff (N + 1 + p.2.val)
  have hf : ¬ LinearIndependent ℚ w := by
    intro hf
    have hh := hf.fintype_card_le_finrank
    simp only [Fintype.card_fin,Module.finrank_pi,Fintype.card_sigma] at hh
    exact (Nat.lt_succ_self N).not_ge hh
  obtain ⟨a,hw,hn⟩ := Fintype.not_linearIndependent_iff.mp hf
  refine ⟨mix v a,survives hv hn,?_,small v a⟩
  intro j
  ext n
  rw [coeff_zero]
  by_cases h₁ : n < N + 1
  · apply X_pow_dvd_iff.mp _ n h₁
    rw [linear]
    exact Finset.dvd_sum (fun m _ => dvd_mul_of_dvd_right (initial ht N m.val j) _)
  by_cases h₂ : N + L j < n
  · apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt ?_ h₂
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans ((Nat.add_le_add (hd j i) (small v a i)).trans_eq (add_comm _ _))
  let p : (j : κ) × Fin (L j) := ⟨j,n - (N + 1),by omega⟩
  have he := congrFun hw p
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,w,p] at he
  rw [show N + 1 + (n - (N + 1)) = n by omega] at he
  rw [linear,finsetSum_coeff]
  simpa only [coeff_C_mul] using he

def allowed (A : κ → ι → ℚ[X]) (h : ι → ℕ) (t : ℕ) :=
  ∃ c : ι → ℚ[X], c ≠ 0 ∧ (∀ j, act A c j = 0) ∧ ∀ i, (c i).natDegree ≤ t + h i

/-- 每个未知量都有自己的额外次数。一次检查可判定是否某个共同增量允许非零解。 -/
theorem once [Fintype κ] (L : κ → ℕ) (hd : ∀ j i, (A j i).natDegree ≤ L j)
    (h : ι → ℕ) :
    (∃ t, allowed A h t) ↔ allowed A h (∑ j, L j) := by
  constructor
  · rintro ⟨_,c,hc,ha,_⟩
    obtain ⟨d,hd',he,hh⟩ := bounded L hd hc ha
    exact ⟨d,hd',he,fun i => (hh i).trans (Nat.le_add_right _ _)⟩
  exact fun he => ⟨_,he⟩

end
end Erdos677.RowKernel
