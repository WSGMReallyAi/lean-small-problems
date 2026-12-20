module

public import LeanSmallProblems.TopKVoting.Scale

/-! # A lower bound at every strictly positive omission fraction -/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Blocks
open Ballots Paper Biased Mixed Polar

variable {h k v : ℕ} [NeZero v]

def left (a : Fin h) : Fin (h + v) := ⟨a,by omega⟩
def right (a : Fin v) : Fin (h + v) := ⟨h+a.val,by omega⟩

def front (hk : k ≤ v) (rev : Bool) : Report k (h + v) where
  toFun i := ⟨if rev ∧ i.val < h then h-1-i.val else i.val,by split <;> omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    simp only [Fin.mk.injEq] at he
    split_ifs at he <;> grind

def back (hk : k ≤ v) (a : Fin v) : Report k (h + v) where
  toFun i := right (cyclic hk a i)
  inj' := by
    intro i j he
    apply (cyclic hk a).injective
    apply Fin.ext
    simp only [right,Fin.mk.injEq] at he
    omega

abbrev Row (v : ℕ) := Bool ⊕ Fin v

def rows (hk : k ≤ v) : Row v → Report k (h + v) :=
  Sum.elim (front hk) (back hk)

def mass (k : ℕ) : Row v → ℝ := Sum.elim (fun _ => k) (fun _ => 1)

def g (b : Report k (h + v)) (o : Fin h) (a : Fin (h + v)) :=
  gain b (fun c => c = left o) a

omit [NeZero v] in
lemma one (b : Report k (h + v)) (o : Fin h) (a : Fin (h + v)) (ha : a ≠ left o)
    (hn : ¬ Above b a (left o)) : g b o a = 1 := by
  simp [g,gain,ha,hn]

omit [NeZero v] in
lemma zero (b : Report k (h + v)) (o : Fin h) (a : Fin (h + v)) : 0 ≤ g b o a := by
  unfold g gain
  split <;> norm_num

omit [NeZero v] in
lemma in_front (hh : h ≤ k) (hk : k ≤ v) (r : Bool) (o : Fin h) :
    ∃ j : Fin k, (front hk r) j = (left o : Fin (h + v)) := by
  refine ⟨⟨if r then h-1-o.val else o.val,by split <;> omega⟩,?_⟩
  simp only [front,Function.Embedding.coeFn_mk,left,Fin.mk.injEq]
  split_ifs <;> grind

omit [NeZero v] in
lemma order (hh : h ≤ k) (hk : k ≤ v) (r : Bool) (o : Fin h) (a : Fin (h + v))
    (ha : Above (front hk r) a (left o)) :
    a.val < h ∧ (if r then o.val < a.val else a.val < o.val) := by
  obtain ⟨i,hi,hj⟩ := ha
  obtain ⟨j,hj,hij⟩ := hj.resolve_right (not_not.mpr (in_front hh hk r o))
  simp only [front,Function.Embedding.coeFn_mk,Fin.ext_iff,left] at hi hj
  split_ifs at hi hj ⊢ <;> grind [Fin.lt_def]

lemma score (hh : h ≤ k) (hk : k ≤ v) (o : Fin h) (a : Fin (h + v))
    (ha : a ≠ left o) :
    (k:ℝ)+v ≤ ∑ i : Row v, mass k i * g (rows hk i) o a := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  change _ ≤ (k:ℝ)*g (front hk true) o a + k*g (front hk false) o a +
    ∑ i : Fin v, 1 * g (back hk i) o a
  by_cases hl : a.val < h
  · have e (i : Fin v) : g (back hk i) o a = 1 := by
      apply one _ _ _ ha
      rintro ⟨j,hj,_⟩
      simp only [back,Function.Embedding.coeFn_mk,right,Fin.ext_iff] at hj
      omega
    simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    by_cases he : Above (front hk false) a (left o)
    · have hn : ¬ Above (front hk true) a (left o) := by
        intro ht
        have h₁ := (order hh hk false o a he).2
        have h₂ := (order hh hk true o a ht).2
        simp at h₁ h₂
        omega
      rw [one _ _ _ ha hn,mul_one]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (zero (front hk false) o a)]
    rw [one _ _ _ ha he,mul_one]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (zero (front hk true) o a)]
  have hf (r) : g (front hk r) o a = 1 :=
    one _ _ _ ha fun he => hl (order hh hk r o a he).1
  let w : Fin v := ⟨a.val-h,by omega⟩
  have he (i : Fin v) : 1 - hit (ballot hk) w i ≤ 1 * g (back hk i) o a := by
    unfold hit
    split
    · simpa using zero (back hk i) o a
    next hi =>
      have hg : ¬ Above (back hk i) a (left o) := by
        rintro ⟨j,hj,_⟩
        apply hi
        apply mem_map.mpr
        refine ⟨j,mem_univ _,?_⟩
        simp only [back,Function.Embedding.coeFn_mk,right,Fin.ext_iff] at hj
        apply Fin.ext
        dsimp [w]
        omega
      rw [one _ _ _ ha hg]
      norm_num
  have ht := sum_le_sum (s := univ) fun i _ => he i
  have hc := balanced hk w
  unfold TopKVoting.votes at hc
  simp only [sum_sub_distrib,hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  rw [hf true,hf false]
  linarith

def points (hk : k ≤ v) (o : Fin h) (a : Fin (h + v)) :=
  ∑ i : Row v, mass k i * g (rows hk i) o a

lemma total (hh : h ≤ k) (hk : k ≤ v) (a : Fin (h + v)) :
    ((h:ℝ)-1)*(k+v:ℝ) ≤ ∑ o : Fin h, points hk o a := by
  have he (o : Fin h) :
      ((k:ℝ)+v) - (if a = left o then (k:ℝ)+v else 0) ≤ points hk o a := by
    split
    · rw [sub_self]
      apply sum_nonneg
      intro i _
      apply mul_nonneg _ (zero _ _ _)
      cases i <;> simp [mass]
    next ha => simpa only [points,sub_zero] using score hh hk o a ha
  have hs := sum_le_sum (s := univ) fun o _ => he o
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hb : (∑ o : Fin h, if a = left o then (k:ℝ)+v else 0) ≤ (k:ℝ)+v := by
    by_cases hl : a.val < h
    · let j : Fin h := ⟨a.val,hl⟩
      have eq (o : Fin h) : a = left o ↔ j = o := by simp [Fin.ext_iff,left,j]
      simp [eq]
    have hn (o : Fin h) : a ≠ left o := by simp [Fin.ext_iff,left]; omega
    simp only [hn,ite_false,sum_const_zero]
    positivity
  linarith

theorem finite (hh : h ≤ k) (hk : k ≤ v) (hp : 1 ≤ k) :
    ((h:ℝ)-1)*(k+v:ℝ) ≤ h * ((optimal k (h + v)-1)/2) * (2*k+v:ℝ) := by
  have hm (i : Row v) : 0 ≤ mass k i := by cases i <;> simp [mass]
  obtain ⟨hd,hg⟩ := (attained hp (show k ≤ h+v by omega)).1
  obtain ⟨p,hp',hs,ht⟩ := (tests (rows (h := h) hk) (mass k) hm hd).mp
    ((weighted_iff hd).mpr hg _ _ _ hm)
  let L := (optimal k (h + v)-1)/2
  have hL : 0 ≤ L := by unfold L; linarith
  have he (o : Fin h) : ∑ a, p a * points hk o a ≤ L * (2*k+v:ℝ) := by
    let S (a : Fin (h + v)) := a = left o
    have hx (a) : 0 ≤ binary S a := by unfold binary; split <;> norm_num
    have hz : binary S (left o) = 0 := by simp [binary,S]
    have he := ht (⟨binary S,hx,left o,hz⟩ : Attack (h + v))
    let F (i : Row v) := base (rows (h := h) hk i) S
    have hf : ∑ i : Row v, mass k i * F i ≤ (2*k+v:ℝ) := by
      apply le_trans (b := ∑ i : Row v, mass k i)
      · apply sum_le_sum
        intro i _
        apply mul_le_of_le_one_right (hm i)
        unfold F base
        split <;> norm_num
      rw [Fintype.sum_sum_type,Fintype.sum_bool]
      simp [mass,two_mul]
    change ∑ a, p a * (∑ i : Row v, mass k i * gain (rows hk i) S a) ≤ _
    simp only [test,suffix_binary,inversion_binary,mul_sub,sum_sub_distrib,
      ← sum_mul,hs,one_mul] at he
    apply (sub_nonpos.mp he).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hf hL)
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have hg' := sum_le_sum (s := univ) fun o _ => he o
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hg'
  simp_rw [← mul_sum] at hg'
  have hu := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left (total hh hk a) (hp' a)
  rw [← sum_mul,hs,one_mul] at hu
  exact (hu.trans hg').trans_eq (mul_assoc _ _ _).symm

variable {n : ℕ} [NeZero n]

lemma apply_bound (hk : 1 ≤ k) (hkn : k < n) (D : ℝ)
    (hu : ∀ t : ℕ, ∀ _ : NeZero t, optimal (k * (t*t)) (n * (t*t)) ≤ D)
    (t : ℕ) (ht : 1 ≤ t) :
    (t:ℝ) * ((k+n:ℝ) - (D-1)/2 * (2*k+n:ℝ)) ≤ k+n+1 := by
  have : NeZero t := ⟨by omega⟩
  have h₁ : t ≤ k * (t*t) :=
    le_trans (Nat.le_mul_of_pos_right _ ht) (Nat.le_mul_of_pos_left _ hk)
  have h₂ : k * (t*t) + t ≤ n * (t*t) := by
    have h := Nat.mul_le_mul_right (t*t) hkn
    rw [Nat.succ_mul] at h
    exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht) _) h
  let v := n * (t*t) - t
  have hv : k * (t*t) ≤ v := by dsimp [v]; omega
  have : NeZero v := ⟨by omega⟩
  have eq : t + v = n * (t*t) := by dsimp [v]; omega
  have hh := finite h₁ hv (by omega)
  have hd := hu t inferInstance
  have hd' : optimal (k*(t*t)) (t+v) ≤ D := by
    have move {a b : ℕ} [NeZero a] [NeZero b] (e : a = b) :
        optimal (k*(t*t)) a = optimal (k*(t*t)) b := by subst b; rfl
    exact (move eq).le.trans hd
  have hl := (attained (by omega : 1 ≤ k*(t*t)) (show k*(t*t) ≤ t+v by omega)).1.1
  have hb : (0:ℝ) ≤ (D-1)/2 := by linarith
  have he : (t:ℝ) + v = (n:ℝ)*(t*t) := by exact_mod_cast eq
  push_cast at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (optimal (k*(t*t)) (t+v)-1)/2 ≤ (D-1)/2 by linarith)
      (Nat.cast_nonneg t)) (by positivity))
  have hval : (v:ℝ) = (n:ℝ)*(t*t)-t := by linarith
  rw [hval] at hh'
  have hp : 0 < (t:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)^2 by positivity)
  linarith only [hh',hp,mul_nonneg (sq_nonneg (t:ℝ)) hb]

theorem curve (hk : 1 ≤ k) (hkn : k < n) :
    ENNReal.ofReal (1 + 2*((k+n:ℝ)/(2*k+n:ℝ))) ≤ Scale.envelope true k n := by
  by_cases ht : Scale.envelope true k n = ⊤
  · simp [ht]
  let D := (Scale.envelope true k n).toReal
  have hu (t : ℕ) (ht' : NeZero t) : optimal (k*(t*t)) (n*(t*t)) ≤ D := by
    have he : Scale.multiple true k n (t*t) ≤ Scale.envelope true k n :=
      le_iSup (fun r => Scale.multiple true k n r) _
    rw [Scale.multiple,dite_eq_right (NeZero.ne (t*t))] at he
    exact (ENNReal.ofReal_le_iff_le_toReal ht).mp he
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  change 1 + 2*((k+n:ℝ)/(2*k+n:ℝ)) ≤ D
  have hp : (0:ℝ) < 2*k+n := by positivity
  rw [← le_sub_iff_add_le',← mul_div_assoc,div_le_iff₀ hp]
  by_contra! he
  have h : 0 < ((k+n:ℝ)-(D-1)/2*(2*k+n:ℝ)) := by linarith
  obtain ⟨t,ht'⟩ := exists_nat_gt (((k:ℝ)+n+1)/((k+n:ℝ)-(D-1)/2*(2*k+n:ℝ)))
  rw [div_lt_iff₀ h] at ht'
  have ht0 : 0 < (t:ℝ) := pos_of_mul_pos_left
    (lt_trans (by positivity : (0:ℝ) < k+n+1) ht') h.le
  exact ht'.not_ge (apply_bound hk hkn D hu t (by exact_mod_cast ht0))

end TopKVoting.Blocks
