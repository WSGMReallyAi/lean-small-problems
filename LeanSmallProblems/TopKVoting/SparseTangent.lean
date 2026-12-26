module

public import LeanSmallProblems.TopKVoting.SparsePerturb
public import LeanSmallProblems.TopKVoting.HalfLayers

/-! # The unique possible supporting price at 5/6

In the half-group family remove a thin strip of early stages on one
side, or place a new first name on a slightly smaller set of voters.
These perturbations have equal and opposite mass imbalances and the
same quadratic error.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseTangent
open HalfLayers SparseBlock SparseSlope SparseCover SparsePerturb

variable {m k : ℕ} [NeZero m] {r : ℝ}

def z (m k : ℕ) : ℝ := k / (2 * m : ℝ)

def strip (k : ℕ) : Stage m → Prop
  | .inl _ => False
  | .inr (b,j) => b = false ∧ j.rev.val < k

open scoped Classical in
def removed (k : ℕ) (a : Name m) := if strip k a.1 then p (family m) a else 0

open scoped Classical in
lemma available (k : ℕ) (a : Name m) : 0 ≤ removed k a ∧ removed k a ≤ p (family m) a := by
  unfold removed
  have h : 0 ≤ p (family m) a := mul_nonneg (by norm_num) ((family m).p0 a)
  split <;> simp [h]

open scoped Classical in
lemma cnt (n k : ℕ) [NeZero n] (hk : k ≤ n) :
    (∑ j : Fin n, if j.val < k then (1:ℝ) else 0) = k := by
  simpa only [zero_add] using HalfLayers.cyclic (0 : Fin n) k hk

open scoped Classical in
omit [NeZero m] in
lemma strip_count (hm : 0 < m) (hk : k ≤ m) :
    (∑ a : Stage m, if strip k a then (1:ℝ) else 0) = k := by
  let _ : NeZero m := ⟨hm.ne'⟩
  have h0 (a : Fin (2*m)) : (if strip k (.inl a) then (1:ℝ) else 0) = 0 :=
    ite_eq_right (by simp [strip])
  have h1 (a : Fin (2*m)) : (if strip k (.inr (true,a)) then (1:ℝ) else 0) = 0 :=
    ite_eq_right (by simp [strip])
  have h2 (a : Fin (2*m)) : (if strip k (.inr (false,a)) then (1:ℝ) else 0) =
      if a.rev.val < k then (1:ℝ) else 0 := by
    by_cases h : a.rev.val < k
    · rw [ite_eq_left (show strip k (.inr (false,a)) from ⟨rfl,h⟩),ite_eq_left h]
    rw [ite_eq_right (show ¬strip k (.inr (false,a)) from fun he => h he.2),ite_eq_right h]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,h0,h1,h2,
    sum_const_zero,zero_add]
  exact (Equiv.sum_comp Fin.revPerm (fun a : Fin (2*m) => if a.val < k then (1:ℝ) else 0)).trans
    (cnt _ k (by omega))

open scoped Classical in
lemma strip_mass (hk : k ≤ m) : (∑ a : Name m, removed k a) = z m k := by
  have hm := NeZero.pos m
  have he (a : Name m) :
      removed k a = (if strip k a.1 then (1:ℝ) else 0) * (3 * (1/(36*(m:ℝ)^2))) := by
    unfold removed p family
    split <;> ring
  simp only [he,← sum_mul]
  rw [Fintype.sum_prod_type]
  change (∑ a : Stage m, ∑ _ : Fin (6*m), if strip k a then (1:ℝ) else 0) * _ = _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,strip_count hm hk,z]
  push_cast
  field_simp
  ring

open scoped Classical in
lemma strip_coverage (a : Name m) (ha : 0 < removed k a) :
    t (family m) a ≤ 1 + z m k := by
  have h : strip k a.1 := by
    by_contra hn
    simp only [removed,ite_eq_right hn,lt_self_iff_false] at ha
  rcases a with ⟨a|⟨b,a⟩,s⟩
  · exact False.elim h
  have hl : 4*m - (a.val+1) ≤ 2*m + k := by
    have ht : a.rev.val < k := h.2
    simp only [Fin.val_rev] at ht
    omega
  have he : (half a:ℝ) ≤ 2*m + k := by
    exact_mod_cast (min_le_right _ _).trans hl
  change (∑ i, (3*(1/(12*m))) * (if useName i (.inr (b,a),s) then (1:ℝ) else 0)) ≤ _
  rw [← mul_sum,voter_half,z]
  have hm := NeZero.pos m
  field_simp
  linarith

def first (v : Voter m) (k : ℕ) := v.1 = false ∧ v.2.val < 4*m - 2*k

def endStage (m : ℕ) [NeZero m] : Stage m :=
  .inr (false,⟨2*m - 1,by have := NeZero.pos m; omega⟩)

open scoped Classical in
lemma first_mass (hk : k ≤ m) :
    (∑ i, w (family m) i * (if first i k then 1 else 0)) = 1 - z m k := by
  have ht (v : Fin (6*m)) : (if first (true,v) k then (1:ℝ) else 0) = 0 :=
    ite_eq_right (by simp [first])
  have hf (v : Fin (6*m)) : (if first (false,v) k then (1:ℝ) else 0) =
      if v.val < 4*m - 2*k then 1 else 0 := by
    by_cases h : v.val < 4*m - 2*k
    · rw [ite_eq_left (show first (false,v) k from ⟨rfl,h⟩),ite_eq_left h]
    rw [ite_eq_right (show ¬first (false,v) k from fun ht => h ht.2),ite_eq_right h]
  change (∑ i : Voter m, (3*(1/(12*m))) * (if first i k then (1:ℝ) else 0)) = _
  rw [← mul_sum,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [ht,hf,sum_const_zero,zero_add,cnt (6*m) (4*m-2*k) (by omega),
    Nat.cast_sub (show 2*k ≤ 4*m by omega),z]
  have hm := NeZero.pos m
  push_cast
  field_simp
  ring

open scoped Classical in
lemma end_mass (m : ℕ) [NeZero m] :
    (∑ a : Name m, p (family m) a * (if later (endStage m) a.1 then 1 else 0)) = 2 := by
  have hm := NeZero.pos m
  change (∑ a : Name m, (3*(1/(36*(m:ℝ)^2))) * (if later (endStage m) a.1 then 1 else 0)) = _
  rw [← mul_sum,Fintype.sum_prod_type]
  change _ * (∑ a : Stage m, ∑ _ : Fin (6*m), if later (endStage m) a then (1:ℝ) else 0) = 2
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,stage_count]
  simp only [endStage,Nat.cast_sub (show 1 ≤ 2*m by omega)]
  push_cast
  field_simp
  ring

open scoped Classical in
def extra (hk : k ≤ m) : Extra (family m) where
  z := z m k
  z0 := by unfold z; positivity
  act i := first i k
  due s := later (endStage m) s.1
  after := by
    rintro i ⟨a|⟨b,a⟩,s⟩ hi hs
    · trivial
    have hb : b = i.1 := hs.1
    exact ⟨hb.trans hi.1,show a.val ≤ 2*m - 1 by omega⟩
  fit := by rw [first_mass hk,end_mass]; linarith

theorem strip_test (hr : price (15 / 4) (5 / 2) r) (hk : k ≤ m) :
    (r - 1 - z m k) * z m k ≤ 1 / (2 * (m:ℝ)) := by
  have he := trim_bound (family m) hr (available k) (strip_coverage (k := k) (m := m))
  rw [strip_mass hk] at he
  apply he.trans
  have hm := NeZero.pos m
  field_simp
  linarith

theorem first_test (hr : price (15 / 4) (5 / 2) r) (hk : k ≤ m) :
    (1 - r - z m k) * z m k ≤ 1 / (2 * (m:ℝ)) := by
  have he := grow_bound (family m) (extra hk) hr (first_mass hk).ge
  change (1 - r - z m k) * z m k ≤ _ at he
  apply he.trans
  have hm := NeZero.pos m
  field_simp
  linarith

lemma squeeze {d : ℝ} (h : ∀ k : ℕ, 0 < k → (d - z (k*k) k) * z (k*k) k ≤
    1 / (2 * ((k*k:ℕ):ℝ))) : d ≤ 0 := by
  by_contra! hd
  obtain ⟨k,hk⟩ := exists_nat_gt (3 / (2*d))
  have hp : (0:ℝ) < k := lt_trans (by positivity) hk
  have he := h k (by exact_mod_cast hp)
  unfold z at he
  push_cast at he
  field_simp at he
  linarith only [he,(div_lt_iff₀ (by positivity : 0 < 2*d)).mp hk]

theorem unique (hr : price (15 / 4) (5 / 2) r) : r = 1 := by
  have hm (k : ℕ) (hk : 0 < k) : k ≤ k*k := Nat.le_mul_of_pos_right k hk
  have hu : r - 1 ≤ 0 := by
    apply squeeze
    intro k hk
    have : NeZero (k*k) := ⟨by positivity⟩
    exact strip_test hr (hm k hk)
  have hl : 1 - r ≤ 0 := by
    apply squeeze
    intro k hk
    have : NeZero (k*k) := ⟨by positivity⟩
    exact first_test hr (hm k hk)
  linarith

/-- One affine inequality on the full, unbalanced, heterogeneous domain.
A strict violation on even one block disproves the proposed coefficient. -/
theorem target_iff : Uniform (5 / 12) ↔
    ∀ P : Block, 14 * P.W ≤ 4 * P.E + 4 * P.b + 15 * P.T := by
  rw [SparseBalance.balanced_target,price_iff]
  constructor
  · rintro ⟨r,_,_,hr⟩ P
    obtain rfl := unique hr
    have he := hr P
    unfold SparseSlope.cost delta at he
    linarith
  intro h
  refine ⟨1,by norm_num,by norm_num,?_⟩
  intro P
  unfold SparseSlope.cost delta
  linarith only [h P]

end TopKVoting.SparseTangent
