module

public import LeanSmallProblems.TopKVoting.PrefixLayers

/-! # A two-level family for sparse randomized distortion

The first set of layers is local to one of two voter halves. The remaining
layers are common. Within a layer, cyclic translation makes all voter loads
equal. The measure of each name is adjusted to its budget of later layers.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.HalfLayers
open PrefixLayers ReportFraction

variable {n m : ℕ}

private lemma ite_irrel (p : Prop) (a b : ℝ) {d e : Decidable p} :
    @ite ℝ p d a b = @ite ℝ p e a b := by
  rw [Subsingleton.elim d e]

lemma cyclic [NeZero n] (x : Fin n) (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n, if (x+i).val < k then (1:ℝ) else 0) = k := by
  let f (i : Fin n) := if i.val < k then (1:ℝ) else 0
  change ∑ i, f ((Equiv.addLeft x) i) = _
  rw [Equiv.sum_comp]
  rcases hk.eq_or_lt with rfl|h
  · simp [f]
  have he : (univ.filter fun i : Fin n => i.val < k) = Iio (⟨k,h⟩ : Fin n) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    rfl
  unfold f
  rw [sum_boole,he,Fin.card_Iio]

lemma initial (x : Fin n) : (∑ i : Fin n, if i ≤ x then (1:ℝ) else 0) = x.val + 1 := by
  have he : (univ.filter fun i : Fin n => i ≤ x) = Iic x := by ext; simp
  rw [sum_boole,he,Fin.card_Iic]
  push_cast
  rfl

lemma triangle (n : ℕ) : 2*(∑ j : Fin n, (j.val:ℝ)) = (n:ℝ)*(n-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ))]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith

def big (j : Fin (2 * m)) := 6*m - (j.val+1)
def half (j : Fin (2 * m)) := min (3*m) (4*m - (j.val+1))

lemma big_total (m : ℕ) : ∑ j : Fin (2*m), (big j:ℝ) = 10 * (m:ℝ)^2 - m := by
  have he (j : Fin (2*m)) : (big j:ℝ) = 6*m-(j.val+1:ℝ) := by
    unfold big
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have ht := triangle (2*m)
  simp only [he,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  push_cast at ht ⊢
  linarith

lemma half_total (m : ℕ) : ∑ j : Fin (2*m), (2*(half j:ℝ)) = 11 * (m:ℝ)^2 - m := by
  let f (j : ℕ) := (2:ℝ) * min ((3:ℝ)*m) (4*m - (j+1:ℝ))
  have he (j : Fin (2*m)) : 2*(half j:ℝ) = f j.val := by
    unfold f half
    rw [Nat.cast_min,Nat.cast_sub (by omega)]
    push_cast
    rfl
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range f, two_mul, sum_range_add]
  have h1 : ∑ j ∈ range m, f j = ∑ _j ∈ range m, (6:ℝ)*m := by
    refine sum_congr rfl fun j hj => ?_
    have h : (j:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hj
    unfold f
    rw [min_eq_left (by linarith : (3:ℝ)*m ≤ 4*m-((j:ℝ)+1))]
    ring
  have h2 : ∑ j ∈ range m, f (m+j) = ∑ j ∈ range m, ((6:ℝ)*m - 2*(j+1:ℝ)) := by
    refine sum_congr rfl fun j _ => ?_
    unfold f
    push_cast
    rw [min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) j] :
      (4:ℝ)*m-(m+j+1:ℝ) ≤ 3*m)]
    ring
  have ht := triangle m
  rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ))] at ht
  rw [h1,h2]
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib]
  linarith

abbrev Stage (m : ℕ) := Fin (2*m) ⊕ (Bool × Fin (2*m))
abbrev Voter (m : ℕ) := Bool × Fin (6*m)
abbrev Name (m : ℕ) := Stage m × Fin (6*m)

def depth : Stage m → ℕ
  | .inl a => 4*m - (a.val+1)
  | .inr (_,a) => 2*m - (a.val+1)

def later : Stage m → Stage m → Prop
  | .inl a,.inl b => b ≤ a
  | .inl _,.inr _ => False
  | .inr _,.inl _ => True
  | .inr (r,a),.inr (s,b) => s = r ∧ b ≤ a

variable [NeZero m]

def useName (v : Voter m) (a : Name m) : Prop :=
  match a.1 with
  | .inl j => (v.2+a.2).val < big j
  | .inr (r,j) => r = v.1 ∧ (v.2+a.2).val < 2*half j

omit [NeZero m] in
lemma allowed (v : Voter m) (a b : Name m) (ha : useName v a) (hb : useName v b)
    (h : depth a.1 ≤ depth b.1) : later a.1 b.1 := by
  rcases a with ⟨a|⟨r,a⟩,s⟩ <;> rcases b with ⟨b|⟨t,b⟩,u⟩ <;>
    simp only [useName,depth,later] at *
  · omega
  · omega
  exact ⟨hb.1.trans ha.1.symm,by omega⟩

open scoped Classical in
lemma active_count (v : Voter m) : (∑ a : Name m, if useName v a then (1:ℝ) else 0) =
    21*(m:ℝ)^2 - 2*m := by
  have hg (j : Fin (2*m)) : (∑ s, if useName v (.inl j,s) then (1:ℝ) else 0) = big j := by
    refine Eq.trans ?_ (cyclic v.2 (big j) (by unfold big; omega))
    apply sum_congr rfl
    intro s _
    simp only [useName]
    exact ite_irrel _ _ _
  have hl (r : Bool) (j : Fin (2*m)) :
      (∑ s, if useName v (.inr (r,j),s) then (1:ℝ) else 0) =
      if r = v.1 then 2*(half j:ℝ) else 0 := by
    by_cases hr : r = v.1
    · simp only [useName,hr,eq_self,true_and,ite_true]
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using cyclic v.2 (2*half j) (by unfold half; omega)
    simp [useName,hr]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [hg,big_total,Fintype.sum_prod_type,hl]
  rw [sum_comm (s := (univ : Finset Bool))]
  simp only [sum_ite_eq',mem_univ,ite_true,half_total]
  ring

open scoped Classical in
lemma voter_big (a : Fin (2 * m)) (s : Fin (6 * m)) :
    (∑ v : Voter m, if useName v (.inl a,s) then (1:ℝ) else 0) = 2 * (big a:ℝ) := by
  simp only [Fintype.sum_prod_type,useName,add_comm _ s,Fintype.sum_bool]
  rw [cyclic s _ (by unfold big; omega)]
  ring

open scoped Classical in
lemma voter_half (r : Bool) (a : Fin (2 * m)) (s : Fin (6 * m)) :
    (∑ v : Voter m, if useName v (.inr (r,a),s) then (1:ℝ) else 0) = 2 * (half a:ℝ) := by
  have he (t : Bool) :
      (∑ j, if useName (t,j) (.inr (r,a),s) then (1:ℝ) else 0) =
      if r = t then 2*(half a:ℝ) else 0 := by
    by_cases ht : r = t
    · simp only [useName,ht,eq_self,true_and,ite_true,add_comm _ s]
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using cyclic s (2*half a) (by unfold half; omega)
    simp [useName,ht]
  rw [Fintype.sum_prod_type]
  simp only [he,sum_ite_eq,mem_univ,ite_true]

open scoped Classical in
omit [NeZero m] in
lemma stage_count (a : Stage m) :
    (∑ b : Stage m, if later a b then (1:ℝ) else 0) =
    match a with
    | .inl j => (j.val:ℝ)+1
    | .inr (_,j) => 2*m+(j.val:ℝ)+1 := by
  rcases a with a|⟨r,a⟩
  · have hz (x : Bool × Fin (2*m)) : (if later (.inl a) (.inr x) then (1:ℝ) else 0) = 0 :=
      ite_eq_right (by simp [later])
    simp only [Fintype.sum_sum_type,hz,sum_const_zero,add_zero]
    apply Eq.trans _ (initial a)
    apply sum_congr rfl
    intro i _
    simp only [later]
    exact ite_irrel _ _ _
  have he (t : Bool) : (∑ j, if t = r ∧ j ≤ a then (1:ℝ) else 0) =
      if t = r then (a.val:ℝ)+1 else 0 := by
    by_cases h : t = r
    · simp only [h,eq_self,true_and,ite_true,initial]
    simp [h]
  have hd (t : Bool) : (∑ j, if later (.inr (r,a)) (.inr (t,j)) then (1:ℝ) else 0) =
      if t = r then (a.val:ℝ)+1 else 0 := by
    refine Eq.trans ?_ (he t)
    apply sum_congr rfl
    intro i _
    simp only [later]
    exact ite_irrel _ _ _
  have hx (i : Fin (2*m)) : (if later (.inr (r,a)) (.inl i) then (1:ℝ) else 0) = 1 := by
    simp [later]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,hx,hd,sum_ite_eq',mem_univ,
    ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

open scoped Classical in
lemma fits (a : Name m) :
    (∑ v : Voter m, (1/(12*m):ℝ) * (if useName v a then 1 else 0)) +
    (∑ b : Name m, (1/(36*(m:ℝ)^2)) * (if later a.1 b.1 then 1 else 0)) ≤ 1 := by
  have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
  have he : (∑ b : Name m, if later a.1 b.1 then (1:ℝ) else 0) =
      (6*m:ℝ) * ∑ i : Stage m, if later a.1 i then (1:ℝ) else 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ i : Stage m, ∑ _s : Fin (6*m), if later a.1 i then (1:ℝ) else 0) = _
    simp only [sum_const,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,
      nsmul_eq_mul,← mul_sum]
  rw [← mul_sum,← mul_sum,he,stage_count]
  rcases a with ⟨a|⟨r,a⟩,s⟩
  · rw [voter_big]
    simp only [big,Nat.cast_sub (show a.val+1 ≤ 6*m by omega)]
    push_cast
    field_simp
    linarith
  rw [voter_half]
  have hl : (half a:ℝ) ≤ 4*m-(a.val+1:ℝ) := by
    unfold half
    rw [Nat.cast_min,Nat.cast_sub (by omega)]
    push_cast
    exact min_le_right _ _
  dsimp only
  field_simp
  linarith

open scoped Classical in
def family (m : ℕ) [NeZero m] : System (Name m) (Voter m)
    (5/12+1/(18*m)) (1/(36*(m:ℝ)^2)) where
  p := fun _ => 1/(36*(m:ℝ)^2)
  w := fun _ => 1/(12*m)
  active := useName
  charge := fun a b => later a.1 b.1
  rank := fun a => depth a.1
  last := 4*m
  early := by
    rintro ⟨a|⟨r,a⟩,s⟩ <;> simp only [depth] <;> omega
  w0 := fun _ => by positivity
  p0 := fun _ => by positivity
  w1 := by
    have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
    simp only [sum_const,card_univ,Voter,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring
  p1 := by
    have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
    simp only [sum_const,card_univ,Name,Stage,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
    ring
  small := fun _ => le_rfl
  self := by rintro ⟨a|⟨r,a⟩,s⟩ <;> simp [later]
  after := allowed
  reward := by
    have hm : (0:ℝ) < m := by exact_mod_cast NeZero.pos m
    intro v
    rw [← mul_sum,active_count]
    field_simp
    linarith
  budget := fits

end TopKVoting.HalfLayers
