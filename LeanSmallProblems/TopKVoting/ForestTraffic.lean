module

public import LeanSmallProblems.TopKVoting.ForestEstimate

/-! # Weighted transitions along distinct coordinate lines

An interior visit to a line uses two different points. This is recorded
by a separate cap for each incidence and an endpoint balance on each line.
The weights may be any nonnegative reals, with no lower bound.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.ForestTraffic
open AxisForest ForestEstimate

variable {A J : Type*} [Fintype A] [Fintype J] [DecidableEq A]

def side (M : J → A → A → ℝ) (j : J) (a : A) := ∑ b, (M j a b + M j b a)

def inside (x : ℝ) := 0.44 < x ∧ x ≤ 0.884

def middle (x e : ℝ) := if 0.44 < x ∧ x ≤ 0.884 then e else 0

/-- The portion of a positive increase left after the height and long gap
terms have been charged. -/
def fare (x y : ℝ) := middle y (min 0.016 (max 0 (y-x)))

lemma fare_le (x y : ℝ) : fare x y ≤ 0.016 := by
  unfold fare middle
  split
  · exact min_le_left _ _
  norm_num

structure Traffic (A J : Type*) [Fintype A] [Fintype J] [DecidableEq A]
    (v H P : ℝ) where
  loc : J → A → ℤ
  neigh : J → Finset A
  inj : Function.Injective loc
  sync : Compatible loc neigh
  degree_min : ∀ j, 2 ≤ #(neigh j)
  scale : 0 < v
  t : A → ℝ
  t_min : ∀ a, 0.37 ≤ t a
  t_max : ∀ a, t a ≤ 0.95
  lost : A → ℝ
  ends : A → ℝ
  lost0 : ∀ a, 0 ≤ lost a
  ends0 : ∀ a, 0 ≤ ends a
  lost_all : ∑ a, lost a ≤ H
  ends_all : ∑ a, ends a ≤ 2+2*H
  ends_mid : ∑ a, middle (t a) (ends a) ≤ 2*P+2*H
  M : J → A → A → ℝ
  M0 : ∀ j a b, 0 ≤ M j a b
  valid : ∀ j a b, 0 < M j a b → a ≠ b ∧ a ∈ neigh j ∧ b ∈ neigh j
  single : ∀ j a, side M j a ≤ v*t a - lost a
  balance : ∀ a, (∑ j, side M j a) + ends a = 2 * (v*t a - lost a)
  visits : ∀ a, ∑ j, ∑ b, M j b a ≤ v*t a

namespace Traffic

variable {v H P : ℝ} (G : Traffic A J v H P)

def deg (a : A) := degree univ G.neigh a
def points (a : A) := univ.filter fun j => a ∈ G.neigh j

lemma side0 (j : J) (a : A) : 0 ≤ side G.M j a :=
  sum_nonneg fun _ _ => add_nonneg (G.M0 ..) (G.M0 ..)

lemma vanish (j : J) (a b : A)
    (h : ¬(a ≠ b ∧ a ∈ G.neigh j ∧ b ∈ G.neigh j)) : G.M j a b = 0 :=
  le_antisymm (not_lt.mp fun ht => h (G.valid j a b ht)) (G.M0 j a b)

lemma side_off (j : J) (a : A) (h : a ∉ G.neigh j) : side G.M j a = 0 := by
  refine sum_eq_zero fun b _ => ?_
  rw [G.vanish j a b (by simp [h]),G.vanish j b a (by simp [h]),add_zero]

lemma restricted (a : A) : ∑ j ∈ G.points a, side G.M j a = ∑ j, side G.M j a := by
  exact sum_subset (subset_univ _) fun j _ h => G.side_off j a fun he =>
    h (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma leaf (a : A) (h : G.deg a = 1) : 0.37*v ≤ G.ends a + G.lost a := by
  have hs := G.balance a
  rw [← G.restricted] at hs
  obtain ⟨j,hj⟩ := card_eq_one.mp (show #(G.points a) = 1 from h)
  rw [hj,sum_singleton] at hs
  linarith only [hs,G.single j a,mul_le_mul_of_nonneg_left (G.t_min a) G.scale.le]

lemma leaves :
    0.37 * v * #{a ∈ univ.biUnion G.neigh | degree univ G.neigh a = 1} ≤ 2+3*H := by
  let L := (univ.biUnion G.neigh).filter fun a => degree univ G.neigh a = 1
  have hu : (∑ _a ∈ L, (0.37:ℝ)*v) ≤ ∑ a ∈ L, (G.ends a + G.lost a) :=
    sum_le_sum fun a ha => G.leaf a (mem_filter.mp ha).2
  have hh := hu.trans (sum_le_sum_of_subset_of_nonneg (subset_univ L) fun a _ _ =>
    add_nonneg (G.ends0 a) (G.lost0 a))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hh
  change 0.37*v*#L ≤ _
  linarith only [hh,G.ends_all,G.lost_all]

lemma at_two (j : J) (a b : A) (hab : a ≠ b) (ha : a ∈ G.neigh j) (hb : b ∈ G.neigh j)
    (hj : #(G.neigh j) ≤ 2) : side G.M j a = G.M j a b + G.M j b a := by
  have he : G.neigh j = {a,b} := by
    refine (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb)) ?_).symm
    simpa [hab] using hj
  unfold side
  apply sum_eq_single_of_mem b (mem_univ _)
  intro c _ hc
  have hn : c ∈ G.neigh j → c = a := by simp [he,hc]
  rw [G.vanish j a c (fun h => h.1 (hn h.2.2).symm),
    G.vanish j c a (fun h => h.1 (hn h.2.1)),add_zero]

lemma regular (j : J) (a b : A) (hm : 0 < G.M j a b)
    (hj : #(G.neigh j) ≤ 2) (hb : G.deg b ≤ 2) :
    v*(G.t b-G.t a) ≤ G.lost b + G.ends b := by
  classical
  obtain ⟨h,ha,hb'⟩ := G.valid j a b hm
  have he : side G.M j b = side G.M j a := by
    rw [G.at_two j b a h.symm hb' ha hj,G.at_two j a b h ha hb' hj,add_comm]
  have hmem : j ∈ G.points b := mem_filter.mpr ⟨mem_univ _,hb'⟩
  have hc : #((G.points b).erase j) ≤ 1 := by
    rw [card_erase_of_mem hmem]
    change #(G.points b) ≤ 2 at hb
    omega
  have hu := sum_le_card_nsmul ((G.points b).erase j) (fun q => side G.M q b)
    (v*G.t b - G.lost b) fun q _ => G.single q b
  rw [nsmul_eq_mul] at hu
  have hm' := hu.trans (mul_le_of_le_one_left ((G.side0 j b).trans (G.single j b))
    (by exact_mod_cast hc))
  have hs := G.balance b
  rw [← G.restricted,← add_sum_erase _ _ hmem,he] at hs
  linarith only [hm',hs,G.single j a,G.lost0 a]

lemma count_point (j : J) :
    (∑ a, ∑ b, G.M j a b) ≤ (#(G.neigh j):ℝ) * (0.95 * v) / 2 := by
  have he : (∑ a ∈ G.neigh j, side G.M j a) = ∑ a, side G.M j a :=
    sum_subset (subset_univ _) fun a _ h => G.side_off j a h
  have hc := sum_le_card_nsmul (G.neigh j) (side G.M j) (0.95*v) (by
    intro a _
    apply (G.single j a).trans
    linarith only [G.lost0 a,mul_le_mul_of_nonneg_left (G.t_max a) G.scale.le])
  rw [he,nsmul_eq_mul] at hc
  simp only [side,sum_add_distrib] at hc
  have hh : (∑ a, ∑ b, G.M j b a) = ∑ a, ∑ b, G.M j a b := sum_comm
  linarith only [hh,hc]

def flag (d : ℕ) : ℝ := if 3 ≤ d then 1 else 0

def charge (a : A) := middle (G.t a) (G.lost a + G.ends a) / v

lemma charge0 (a : A) : 0 ≤ G.charge a := by
  refine div_nonneg ?_ G.scale.le
  unfold middle
  split
  · exact add_nonneg (G.lost0 _) (G.ends0 _)
  exact le_rfl

lemma flag0 (d : ℕ) : 0 ≤ flag d := by unfold flag; split <;> norm_num

lemma pointwise (j : J) (a b : A) (hm : 0 < G.M j a b) :
    fare (G.t a) (G.t b) ≤ 0.016 * ((flag (G.deg a) + flag (G.deg b)) +
      flag #(G.neigh j)) + G.charge b := by
  by_cases h : 3 ≤ #(G.neigh j)
  · rw [show flag #(G.neigh j) = 1 by simp [flag,h]]
    linarith only [fare_le (G.t a) (G.t b),flag0 (G.deg a),flag0 (G.deg b),G.charge0 b]
  by_cases hb : 3 ≤ G.deg b
  · rw [show flag (G.deg b) = 1 by simp [flag,hb]]
    linarith only [fare_le (G.t a) (G.t b),flag0 (G.deg a),flag0 #(G.neigh j),G.charge0 b]
  have hh := G.regular j a b hm (by omega) (by omega)
  have he : fare (G.t a) (G.t b) ≤ G.charge b := by
    unfold fare charge middle
    split
    · apply (min_le_right _ _).trans
      apply max_le
      · exact div_nonneg (add_nonneg (G.lost0 _) (G.ends0 _)) G.scale.le
      rw [le_div_iff₀ G.scale,mul_comm]
      exact hh
    simp
  linarith only [he,flag0 (G.deg a),flag0 (G.deg b),flag0 #(G.neigh j)]

def total (x : J → A → A → ℝ) := ∑ j, ∑ a, ∑ b, G.M j a b * x j a b

lemma total_add (x y : J → A → A → ℝ) :
    G.total (fun j a b => x j a b + y j a b) = G.total x + G.total y := by
  simp only [total,mul_add,sum_add_distrib]

lemma total_mul (x : J → A → A → ℝ) (c : ℝ) :
    G.total (fun j a b => c * x j a b) = c * G.total x := by
  simp only [total,mul_sum,mul_left_comm (G.M ..) c]

lemma both (f : A → ℝ) : G.total (fun _ a b => f a + f b) =
    ∑ a, (∑ j, side G.M j a) * f a := by
  unfold total
  simp only [side,sum_mul,add_mul,mul_add,sum_add_distrib]
  congr 1
  · exact sum_comm
  rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset J))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma branches :
    G.total (fun j a b => (flag (G.deg a) + flag (G.deg b)) + flag #(G.neigh j)) ≤
      (190/37)*(2+3*H) := by
  let ea (a : A) := (∑ j, side G.M j a) * flag (G.deg a)
  let ej (j : J) := (∑ a, ∑ b, G.M j a b) * flag #(G.neigh j)
  have he : ∑ a ∈ univ.biUnion G.neigh, ea a = ∑ a, ea a := by
    apply sum_subset (subset_univ _)
    intro a _ hn
    have hc : G.points a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hn (mem_biUnion.mpr ⟨j,mem_univ _,(mem_filter.mp hj).2⟩)
    simp [ea,← G.restricted,hc]
  have h1 (a : A) : ea a ≤ if 3 ≤ G.deg a then 2*(0.95*v) else 0 := by
    unfold ea flag
    split
    · rw [mul_one]
      linarith only [G.balance a,G.lost0 a,G.ends0 a,
        mul_le_mul_of_nonneg_left (G.t_max a) G.scale.le]
    rw [mul_zero]
  have h2 (j : J) : ej j ≤ if 3 ≤ #(G.neigh j) then (#(G.neigh j):ℝ)*(0.95*v)/2 else 0 := by
    unfold ej flag
    split
    · rw [mul_one]
      exact G.count_point j
    rw [mul_zero]
  have h3 := branch_mass G.inj G.sync univ (fun j _ => G.degree_min j) ea ej G.scale
    (fun a _ => h1 a) (fun j _ => h2 j) G.leaves
  rw [he] at h3
  rw [total_add,G.both]
  simpa only [ea,ej,total,sum_mul] using h3

lemma charges : G.total (fun _ _ a => G.charge a) ≤ 0.95 * (3 * H + 2 * P) := by
  have he : G.total (fun _ _ a => G.charge a) =
      ∑ a, (∑ j, ∑ b, G.M j b a) * G.charge a := by
    simp only [total,sum_mul]
    rw [sum_comm (s := (univ : Finset A)) (t := (univ : Finset J))]
    exact sum_congr rfl fun _ _ => sum_comm
  have hb (a : A) : (∑ j, ∑ b, G.M j b a) * G.charge a ≤
      0.95 * (G.lost a + middle (G.t a) (G.ends a)) := by
    apply (mul_le_mul_of_nonneg_right (G.visits a) (G.charge0 a)).trans
    have hv := G.scale
    unfold charge middle
    split
    · rw [mul_comm v,mul_assoc,mul_div_cancel₀ _ hv.ne']
      exact mul_le_mul_of_nonneg_right (G.t_max _) (add_nonneg (G.lost0 _) (G.ends0 _))
    rw [zero_div,mul_zero,add_zero]
    exact mul_nonneg (by norm_num) (G.lost0 a)
  rw [he]
  apply (sum_le_sum (s := univ) fun a _ => hb a).trans
  rw [← mul_sum,sum_add_distrib]
  linarith only [G.lost_all,G.ends_mid]

theorem variation :
    G.total (fun _ a b => fare (G.t a) (G.t b)) ≤
      0.016 * ((190 / 37) * (2 + 3 * H)) + 0.95 * (3 * H + 2 * P) := by
  let f (j : J) (a b : A) := flag (G.deg a) + flag (G.deg b) + flag #(G.neigh j)
  apply le_trans (b := G.total (fun j a b => 0.016 * f j a b + G.charge b))
  · refine sum_le_sum fun j _ => sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    rcases (G.M0 j a b).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (G.pointwise _ _ _ h) h.le
  rw [total_add,total_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left G.branches (by norm_num)) G.charges

end Traffic
end TopKVoting.ForestTraffic
