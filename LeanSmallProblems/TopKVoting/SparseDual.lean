module

public import LeanSmallProblems.TopKVoting.Mixed

/-! # The finite game underlying the sparse coefficient

The electorate and the ordered reports are fixed. The adverse player
may use any finite weighted family of common radius vectors. A single
distribution q and a single coefficient of the omitted name suffice on
the other side, even with the minimum-radius normalization.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseDual
open Ballots Paper Mixed Biased Decision

variable {V : Type} [Fintype V] {n k : ℕ}

structure Election (V : Type) [Fintype V] (k n : ℕ) where
  b : V → Report k n
  w : V → ℝ
  w0 : ∀ i, 0 ≤ w i
  w1 : ∑ i, w i = 1
  d : Fin n
  omit_d : ∀ i j, b i j ≠ d

namespace Election
variable (E : Election V k n)

def t (a : Fin n) := ∑ i, E.w i * if a ∈ univ.map (E.b i) then (1:ℝ) else 0

lemma t0 (a : Fin n) : 0 ≤ E.t a :=
  sum_nonneg fun i _ => mul_nonneg (E.w0 i) (by split <;> norm_num)

lemma t1 (a : Fin n) : E.t a ≤ 1 := by
  unfold t
  apply le_trans _ E.w1.le
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (E.w0 i) (by split <;> norm_num)

@[simp] lemma td : E.t E.d = 0 := by
  unfold t
  apply sum_eq_zero
  intro i _
  have hn : E.d ∉ univ.map (E.b i) := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_map.mp h
    exact E.omit_d i j hj
  simp [hn]

variable [NeZero n]

def drop (x : Fin n → ℝ) := ∑ i, E.w i * inversion (E.b i) x

lemma drop0 (x : Fin n → ℝ) : 0 ≤ E.drop x :=
  sum_nonneg fun i _ => mul_nonneg (E.w0 i) (le_max_left _ _)

def baseline : Attack n :=
  ⟨fun a => if a = E.d then 0 else 1,fun _ => by dsimp only; split <;> norm_num,⟨E.d,by simp⟩⟩

lemma baseline_le : E.drop E.baseline.val ≤ 1 := by
  apply le_trans _ E.w1.le
  refine sum_le_sum fun i _ => mul_le_of_le_one_right (E.w0 i) ?_
  apply max_le zero_le_one
  apply sup'_le
  rintro ⟨a,b⟩ _
  simp only [baseline]
  split_ifs <;> norm_num

variable {S : Type} [Fintype S]

def total (x : S → Attack n) (z : S → ℝ) (a : Fin n) := ∑ s, z s * (x s).val a

def cost (x : S → Attack n) (z : S → ℝ) := ∑ s, z s * E.drop (x s).val

/-- The literal finite-object lower bound, in unscaled units M-G. -/
def Lower (c : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] (x : S → Attack n) (z : S → ℝ), (∀ s, 0 ≤ z s) →
    total x z E.d = 1 → (∀ a, 1 ≤ total x z a) →
    ∃ a, total x z a ≤ E.cost x z + E.t a - c

/-- A strict separating family can be made into a normalized finite
object. One additional radius vector is enough. -/
theorem normalize {c : ℝ}
    (x : S → Attack n) (z : S → ℝ) (hz : ∀ s, 0 ≤ z s)
    (h : ∀ a, E.cost x z + (E.t a - c) * total x z E.d < total x z a) :
    ¬ E.Lower c := by
  let D := total x z E.d
  have hd : 0 < D := by
    have hb : 0 ≤ E.cost x z := sum_nonneg fun s _ => mul_nonneg (hz s) (E.drop0 _)
    have h0 : 0 ≤ D := sum_nonneg fun s _ => mul_nonneg (hz s) ((x s).property.1 E.d)
    refine h0.lt_of_ne fun he => ?_
    have hu := h E.d
    change E.cost x z + (E.t E.d - c) * D < D at hu
    rw [← he,mul_zero,add_zero] at hu
    exact hu.not_ge hb
  obtain ⟨a,_,ha⟩ := exists_min_image univ (total x z) univ_nonempty
  let u := D - total x z a
  have hu : 0 ≤ u := sub_nonneg.mpr (ha E.d (mem_univ _))
  let y : Option S → Attack n := fun s => s.elim E.baseline x
  let p : Option S → ℝ := fun s => s.elim u z / D
  have hp : ∀ s, 0 ≤ p s := by
    rintro (_|s)
    · exact div_nonneg hu hd.le
    exact div_nonneg (hz s) hd.le
  have ht (b : Fin n) : total y p b = ((if b = E.d then 0 else u) + total x z b)/D := by
    simp only [total,Fintype.sum_option,p,y,Option.elim_none,Option.elim_some,
      div_mul_eq_mul_div,← sum_div,baseline]
    split <;> ring
  have hm : E.cost y p ≤ (u + E.cost x z)/D := by
    simp only [cost,Fintype.sum_option,p,y,Option.elim_none,Option.elim_some,
      div_mul_eq_mul_div,← sum_div]
    exact div_le_div_of_nonneg_right (add_le_add_left
      (mul_le_of_le_one_right hu E.baseline_le) _) hd.le
  have hD : total y p E.d = 1 := by rw [ht,ite_eq_left rfl,zero_add]; exact div_self hd.ne'
  have hmin (b : Fin n) : 1 ≤ total y p b := by
    by_cases he : b = E.d
    · rw [he,hD]
    rw [ht,ite_eq_right he,le_div_iff₀ hd]
    unfold u
    linarith [ha b (mem_univ _)]
  intro hl
  obtain ⟨b,hb⟩ := hl _ y p hp hD hmin
  rw [ht] at hb
  have hh := (div_le_iff₀ hd).mp (hb.trans (add_le_add_left (add_le_add_left hm _) _))
  rw [add_mul,add_mul,div_mul_cancel₀ _ hd.ne'] at hh
  split at hh
  next he =>
    subst b
    rw [td] at hh
    have hb' := mul_nonneg (E.t0 a) hd.le
    have h' := h a
    change E.cost x z + (E.t a - c) * D < _ at h'
    unfold u at hh
    change 0 + D ≤ _ at hh
    linarith
  have h' := h b
  change E.cost x z + (E.t b - c) * D < _ at h'
  linarith

def payoff (c : ℝ) (x : Attack n) (a : Fin n) :=
  x.val a - E.drop x.val - (E.t a - c) * x.val E.d

def valueAt (q : Fin n → ℝ) := ∑ a, q a * E.t a

def Valid (q : Fin n → ℝ) (r : ℝ) : Prop :=
  ∀ x : Attack n, ∑ a, q a * x.val a ≤ E.drop x.val + r * x.val E.d

variable {c r : ℝ} {q : Fin n → ℝ}

lemma blocker :
    Blocker (E.payoff c) q ↔ q ∈ simplex (Fin n) ∧ E.Valid q (E.valueAt q - c) := by
  have he (hp : ∑ a, q a = 1) (x : Attack n) :
      ∑ a, q a * E.payoff c x a =
      (∑ a, q a * x.val a) - (E.drop x.val + (E.valueAt q - c) * x.val E.d) := by
    simp only [payoff,mul_sub,← mul_assoc,sum_sub_distrib,
      ← sum_mul,hp,valueAt]
    ring
  constructor
  · rintro ⟨hp,hs,h⟩
    exact ⟨⟨hp,hs⟩,fun x => sub_nonpos.mp (by rw [← he hs]; exact h x)⟩
  rintro ⟨⟨hp,hs⟩,h⟩
  exact ⟨hp,hs,fun x => by rw [he hs]; exact sub_nonpos.mpr (h x)⟩

/-- Exact max-min dual before replacing tests by a finite transport problem. -/
theorem alternative :
    E.Lower c ↔ ∃ q ∈ simplex (Fin n), E.Valid q (E.valueAt q - c) := by
  rw [show (∃ q ∈ simplex (Fin n), E.Valid q (E.valueAt q - c)) ↔
    ∃ q, Blocker (E.payoff c) q from exists_congr fun _ => E.blocker.symm]
  constructor
  · intro hl
    by_contra he
    obtain ⟨t,_,p,hp,h⟩ := (Decision.obstruction _).mp he
    apply E.normalize (fun x : t => x.val) (fun x => p x.val)
      (fun x => hp _ x.property) _ hl
    intro a
    have hh := h a
    rw [← sum_attach] at hh
    rw [attach_eq_univ] at hh
    simp only [payoff,mul_sub,sum_sub_distrib,mul_left_comm (p _) (E.t a - c),← mul_sum] at hh
    unfold cost total
    linarith only [hh]
  rintro ⟨q,hq,hq',h⟩ S _ x z hz hd _
  by_contra! he
  have hs := sum_le_sum (s := univ) fun s _ => mul_nonpos_of_nonneg_of_nonpos (hz s) (h (x s))
  rw [sum_const_zero] at hs
  have hpos : 0 < ∑ a, q a * ∑ s, z s * E.payoff c (x s) a := by
    have hb (a : Fin n) : 0 < ∑ s, z s * E.payoff c (x s) a := by
      simp only [payoff,mul_sub,sum_sub_distrib,mul_left_comm (z _) (E.t a - c),← mul_sum]
      unfold total at hd
      rw [hd]
      have hu := he a
      unfold total cost at hu
      linarith
    obtain ⟨a,ha⟩ : ∃ a, 0 < q a := by
      by_contra! hq0
      linarith [sum_nonpos (s := univ) fun a _ => hq0 a]
    exact sum_pos' (fun a _ => mul_nonneg (hq _) (hb a).le) ⟨a,mem_univ _,mul_pos ha (hb _)⟩
  simp only [mul_sum] at hpos hs
  rw [sum_comm] at hpos
  apply hpos.not_ge
  exact le_trans (sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_of_eq (mul_left_comm _ _ _)) hs

lemma rate_bounds (hc : 0 ≤ c) (hq : q ∈ simplex (Fin n)) (hv : E.Valid q (E.valueAt q - c))
    (hne : ∃ a, a ≠ E.d) :
    0 ≤ E.valueAt q - c ∧ E.valueAt q - c ≤ 1 := by
  obtain ⟨b,hb⟩ := hne
  let x : Attack n := ⟨fun a => if a = E.d then 1 else 0,
    fun _ => by dsimp only; split <;> norm_num, ⟨b,by simp [hb]⟩⟩
  have hi (i) : inversion (E.b i) x.val ≤ 0 := by
    apply max_le le_rfl
    apply sup'_le
    rintro ⟨a,u⟩ _
    simp only
    split
    next h =>
      obtain ⟨j,rfl,_⟩ := h
      simpa only [x,ite_eq_right (E.omit_d i j),zero_sub,neg_nonpos] using x.property.1 u
    exact le_rfl
  have hh : E.drop x.val ≤ 0 :=
    sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (E.w0 i) (hi i)
  have hx := hv x
  rw [show x.val E.d = 1 by simp [x],mul_one] at hx
  have ht : E.valueAt q ≤ 1 := by
    apply le_trans _ hq.2.le
    exact sum_le_sum fun a _ => mul_le_of_le_one_right (hq.1 a) (E.t1 a)
  have h0 : 0 ≤ ∑ a, q a * x.val a :=
    sum_nonneg fun a _ => mul_nonneg (hq.1 a) (x.property.1 a)
  constructor <;> linarith

end Election
end TopKVoting.SparseDual
