module

public import LeanSmallProblems.TopKVoting.RandomUpper

/-! # A common mixture and a continuous retained weight on each ballot -/

@[expose] public section
noncomputable section
open Finset Real
namespace TopKVoting.SparseFailure
open Paper Biased Ballots Mixed TwoOmissions RandomUpper LogBudget
open Cycles (avg_mul avg_add avg_sub avg_const)

variable {k n : ℕ} [NeZero n] {σ : Profile k n} {u : ℝ}

structure Model (σ : Profile k n) (u : ℝ) where
  hk : 0 < k
  hu : 0 < u
  hu' : u < 1
  d : Fin n
  s : Finset (Attack n)
  z : Attack n → ℝ
  hz : ∀ x ∈ s, 0 ≤ z x
  hx : ∀ a, 1 ≤ ∑ x ∈ s, z x * x.val a
  hd : ∑ x ∈ s, z x * x.val d = 1
  gain : ∀ a, (1-u) * share σ (fun i => ∑ x ∈ s, z x * inversion (σ.report i) x.val) <
    share σ (fun i => ∑ x ∈ s, z x * suffix (σ.report i) x.val a)

lemma from_failure (hk : 0 < k) (hu : 0 < u) (hu' : u < 1)
    (bad : ¬solves σ.report (fun _ => 1) (3-2*u)) : Nonempty (Model σ u) := by
  obtain ⟨s,z,d,hz,hx,hd,hg⟩ := normalized σ (by linarith : 1 ≤ 3-2*u) bad
  exact ⟨hk,hu,hu',d,s,z,hz,hx,hd,hg⟩

namespace Model
variable (P : Model σ u)

def X (a : Fin n) := ∑ x ∈ P.s, P.z x * x.val a
def Z (i : σ.voters) (a : Fin n) := ∑ x ∈ P.s, P.z x * suffix (σ.report i) x.val a
def B (i : σ.voters) := ∑ x ∈ P.s, P.z x * inversion (σ.report i) x.val
def M := share σ P.B
def g := (1-u) * P.M
def p := mass P.s P.z P.d
def start (i : σ.voters) := 1 - P.g / P.B i
def pre (i : σ.voters) := before (σ.report i) (weight P.p P.d) k
def stop (i : σ.voters) := min 1 (P.start i + P.pre i)
def keep (i : σ.voters) := 1 - P.stop i

lemma x1 (a) : 1 ≤ P.X a := P.hx _
lemma xd : P.X P.d = 1 := P.hd
lemma wins (a) : P.g < share σ (fun i => P.Z i a) := P.gain _
lemma p1 : ∑ a, P.p a = 1 := (mass_sum _ _ _).trans P.hd
lemma p0 (a) : 0 ≤ P.p a := by
  apply sum_nonneg
  intro x hx
  split
  · exact mul_nonneg (P.hz x hx) (x.property.1 P.d)
  exact le_rfl

lemma zx (i a) : P.Z i a ≤ P.X a := sum_le_sum fun x hx =>
  mul_le_mul_of_nonneg_left (suffix_le (Or.inl rfl)) (P.hz x hx)

lemma gap (i a) : P.X a - P.Z i a ≤ P.B i := by
  unfold X Z B
  rw [← sum_sub_distrib]
  exact sum_le_sum fun x hx => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (suffix_gap _) (P.hz x hx)

lemma prior_bound (i) (j : Fin k) (he : ¬Slots.early (σ.report i) j P.d) :
    P.Z i (σ.report i j) ≤ before (σ.report i) (weight P.p P.d) j.val :=
  prefix_le _ _ _ _ P.hz j he

lemma b1 (i) : 1 ≤ P.B i := by
  let j : Fin k := ⟨0,P.hk⟩
  have he := P.prior_bound i j (by rintro ⟨l,h,_⟩; exact Nat.not_lt_zero _ h)
  simp only [j,before,range_zero,sum_empty] at he
  linarith [P.gap i (σ.report i j),P.x1 (σ.report i j)]

lemma m1 : 1 ≤ P.M := (avg_const (σ := σ) 1).symm.le.trans (mono σ P.b1)
lemma mpos : 0 < P.M := one_pos.trans_le P.m1
lemma g0 : 0 ≤ P.g := mul_nonneg (sub_nonneg.mpr P.hu'.le) P.mpos.le
lemma g1 : P.g < 1 := (P.wins P.d).trans_le ((mono σ fun i => P.zx i P.d).trans
    ((avg_const (σ := σ) (P.X P.d)).le.trans P.xd.le))
lemma reserve : 1-P.g ≤ u := by
  unfold g
  nlinarith only [P.m1,P.hu']

lemma start0 (i) : 0 < P.start i :=
  sub_pos.mpr ((div_lt_one (one_pos.trans_le (P.b1 i))).mpr (P.g1.trans_le (P.b1 i)))
lemma start1 (i) : P.start i ≤ 1 :=
  sub_le_self _ (div_nonneg P.g0 (zero_le_one.trans (P.b1 i)))

lemma pre0 (i) : 0 ≤ P.pre i := by
  have h := grows (σ.report i) (weight_nonneg P.p0 P.d) (Nat.zero_le k)
  simpa only [before,pre,range_zero,sum_empty] using h

lemma rises (i) : P.start i ≤ P.stop i :=
  le_min (P.start1 i) (le_add_of_nonneg_right (P.pre0 i))
lemma stop0 (i) : 0 < P.stop i := (P.start0 i).trans_le (P.rises i)
lemma stop1 (i) : P.stop i ≤ 1 := min_le_left _ _
lemma keep0 (i) : 0 ≤ P.keep i := sub_nonneg.mpr (P.stop1 i)
lemma keep1 (i) : P.keep i ≤ 1 := sub_le_self _ (P.stop0 i).le

lemma paid (i) (hi : 0 < P.keep i) : P.start i + P.pre i < 1 := by
  by_contra! h
  simp [keep,stop,min_eq_left h] at hi

lemma omitted (i) (hi : 0 < P.keep i) (j : Fin k) : σ.report i j ≠ P.d := by
  intro h
  have hw := weight_nonneg P.p0 P.d
  have ht := grows (σ.report i) hw (Nat.zero_le j.val)
  rw [show before (σ.report i) (weight P.p P.d) 0 = 0 by simp [before]] at ht
  have hs := grows (σ.report i) hw (show j.val+1 ≤ k from j.isLt)
  rw [step,h] at hs
  change _ ≤ P.pre i at hs
  rw [weight,ite_eq_left rfl] at hs
  linarith only [P.paid i hi,P.start0 i,P.p0 P.d,hs,ht]

/-- One retained weight works simultaneously for every reported name. -/
lemma retained (i) (j : Fin k) : P.keep i ≤ P.X (σ.report i j) - P.Z i (σ.report i j) := by
  by_cases hi : 0 < P.keep i
  · have hh : ¬Slots.early (σ.report i) j P.d :=
      fun ⟨l,_,hl⟩ => P.omitted i hi l hl
    have hp : P.Z i (σ.report i j) ≤ P.pre i :=
      (P.prior_bound i j hh).trans (grows _ (weight_nonneg P.p0 P.d) j.isLt.le)
    rw [keep,stop,min_eq_right (P.paid i hi).le]
    linarith only [P.x1 (σ.report i j),P.start0 i,hp]
  exact (le_of_not_gt hi).trans (sub_nonneg.mpr (P.zx _ _))

end Model
end TopKVoting.SparseFailure
