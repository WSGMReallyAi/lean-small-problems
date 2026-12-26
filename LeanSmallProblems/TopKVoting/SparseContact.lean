module

public import LeanSmallProblems.TopKVoting.SparseTransport

/-! # Contacts in the common-radius game

An exact remainder formula for an arbitrary adverse family and any
feasible common distribution with a transport plan for each used zero.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseContact
open SparseDual SparseDual.Election SparseTransport Decision Mixed Biased

lemma weighted_zero {A : Type} [Fintype A] {p f : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a, p a * f a) = 0 ↔ ∀ a, 0 < p a → f a = 0 := by
  rw [sum_eq_zero_iff_of_nonneg (fun a _ => mul_nonneg (hp a) (hf a))]
  constructor
  · intro h a ha
    exact (mul_eq_zero.mp (h a (mem_univ _))).resolve_left ha.ne'
  intro h a _
  rcases (hp a).eq_or_lt with he|he
  · rw [← he,zero_mul]
  rw [h a he,mul_zero]

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {k n : ℕ} [NeZero n]
  (E : Election V k n) {q : Fin n → ℝ} {r : ℝ} {π : Plan V n → ℝ}

omit [DecidableEq V] in
lemma local_zero (x : Fin n → ℝ) (m : Plan V n) :
    E.drop x - score E m x = 0 ↔
      ∀ i, 0 < E.w i → gain (E.b i) (m i) x = inversion (E.b i) x := by
  simp only [Election.drop,score,← sum_sub_distrib,← mul_sub]
  rw [weighted_zero E.w0 (fun _ => sub_nonneg.mpr (edge_le _ _ _))]
  simp only [sub_eq_zero]
  simp only [eq_comm (a := inversion _ _)]

lemma payment {s : Fin n} (x : Fin n → ℝ) (hs : x s = 0)
    (hπ : π ∈ simplex (Plan V n)) (hv : ∀ a, ∑ m, π m * vector E m a = demand E q r s a) :
    ∑ m, π m * (E.drop x - score E m x) =
      E.drop x - (∑ a, q a * x a) + r * x E.d := by
  have hh := dot E q r s x
  simp only [← hv,mul_sum,hs,mul_zero,zero_add] at hh
  rw [sum_comm] at hh
  simp only [mul_left_comm (x _) (π _),← mul_sum,score_eq] at hh
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hπ.2,one_mul,hh]
  ring

variable {x : S → Attack n} {z : S → ℝ} {g : ℝ} {o : S → Fin n}
  {p : S → Plan V n → ℝ}

def residue (x : S → Attack n) (p : S → Plan V n → ℝ) (s : S) :=
  ∑ m, p s m * (E.drop (x s).val - score E m (x s).val)

omit [Fintype S] in
lemma nonneg (hp : ∀ s, p s ∈ simplex (Plan V n)) (s : S) : 0 ≤ residue E x p s :=
  sum_nonneg fun m _ => mul_nonneg ((hp s).1 _) (sub_nonneg.mpr (score_le E m _))

theorem gap (hq : q ∈ simplex (Fin n)) (hd : total x z E.d = 1)
    (ho : ∀ s, (x s).val (o s) = 0) (hp : ∀ s, p s ∈ simplex (Plan V n))
    (hv : ∀ s a, ∑ m, p s m * vector E m a = demand E q r (o s) a) :
    E.cost x z - g - (E.valueAt q - r) =
      (∑ a, q a * (total x z a - E.t a - g)) + ∑ s, z s * residue E x p s := by
  have ht : (∑ a, q a * total x z a) = ∑ s, z s * ∑ a, q a * (x s).val a := by
    simp only [total,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hr (s) : residue E x p s =
      E.drop (x s).val - (∑ a, q a * (x s).val a) + r * (x s).val E.d :=
    payment E _ (ho s) (hp s) (hv s)
  simp only [hr,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,ht,
    mul_left_comm (z _) r,← mul_sum,← sum_mul,hq.2,valueAt,Election.cost]
  unfold total at hd
  rw [hd]
  ring

/-- The duality gap vanishes precisely when the common distribution is
supported on tight names and each transported unit attains a row maximum. -/
theorem equality (hq : q ∈ simplex (Fin n)) (hz : ∀ s, 0 ≤ z s) (hd : total x z E.d = 1)
    (hg : ∀ a, g ≤ total x z a - E.t a) (ho : ∀ s, (x s).val (o s) = 0)
    (hp : ∀ s, p s ∈ simplex (Plan V n))
    (hv : ∀ s a, ∑ m, p s m * vector E m a = demand E q r (o s) a) :
    E.cost x z - g = E.valueAt q - r ↔
      (∀ a, 0 < q a → total x z a - E.t a = g) ∧
      (∀ s, 0 < z s → ∀ m, 0 < p s m → ∀ i, 0 < E.w i →
        gain (E.b i) (m i) (x s).val = inversion (E.b i) (x s).val) := by
  have hc (a) := sub_nonneg.mpr (hg a)
  have h1 := sum_nonneg (s := univ) fun a _ => mul_nonneg (hq.1 a) (hc a)
  have h2 := sum_nonneg (s := univ) fun s _ => mul_nonneg (hz s) (nonneg E (x := x) hp s)
  rw [← sub_eq_zero,gap E hq hd ho hp hv,add_eq_zero_iff_of_nonneg h1 h2,
    weighted_zero hq.1 hc,weighted_zero hz (nonneg E hp)]
  simp only [sub_eq_zero]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro s
  apply forall_congr'
  intro _
  unfold residue
  rw [weighted_zero (hp s).1 (fun m => sub_nonneg.mpr (score_le E m _))]
  simp only [local_zero]

end TopKVoting.SparseContact
