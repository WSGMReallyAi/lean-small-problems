module

public import LeanSmallProblems.TopKVoting.SparseSigned

/-! # Paying for a shared reference with voter-specific allowances

The same unit of slack cannot pay again at another height. At height
z it is only available on the half-open interval (I i, I i + p].
Both sides of the reference level are handled by the same cut.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseAllowance
open SparseGate SparseGreedy

variable {A V : Type} [Fintype A] [Fintype V]
  (R : A → Finset V) (k : V → A → ℕ) (w : V → ℝ)

/-- A single price vector, backed by local votes, for many different allowances. -/
structure Prices where
  q : A → ℝ
  S : A → Finset V
  q0 : ∀ a, 0 ≤ q a
  sub : ∀ a, S a ⊆ R a
  own : ∀ a, 0 < q a → (S a).Nonempty
  fit : ∀ a, 0 < q a → (∑ b ∈ prefixSet R k a (S a), q b) ≤ ∑ i ∈ S a, w i

def Covers (s : A) (q : A → ℝ) (r : V → ℝ) :=
  ∀ B ⊆ R s, (∑ i ∈ B, (w i - r i)) ≤ ∑ a ∈ prefixSet R k s B, q a

variable {R k w}
namespace Prices
variable (G : Prices R k w)

def P (a : A) := prefixSet R k a (G.S a)

omit [Fintype V] in
lemma history : History G.S G.P k := by
  intro i a b ha hb hab
  exact mem_prefix.mpr ⟨i,hb,G.sub a ha,hab⟩

omit [Fintype V] in
lemma self {a : A} (ha : 0 < G.q a) : a ∈ G.P a :=
  self_prefix (G.sub a) (G.own a ha)

theorem total (hw : ∀ i, 0 ≤ w i) : (∑ a, G.q a) ≤ ∑ i, w i := by
  apply amount G.history hw G.q0 _ (fun _ ha => G.self ha)
  intro a ha
  exact (zero_add _).le.trans (G.fit a ha)

variable {s : A} {r : V → ℝ} {X : A → ℝ} {I : V → ℝ} {H p : ℝ}

/-- Above the reference, each price can be paid by high voters and
the part of the allowance whose interval reaches this height. -/
theorem upper (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (pay : Covers R k w s G.q r)
    (front : SparseSigned.Front (R := R) (k := k) s X I)
    (bound : ∀ i a, i ∈ R a → X a ≤ I i + p)
    (z : ℝ) :
    (∑ a ∈ univ.filter (fun a => z ≤ X a), G.q a) ≤
      ∑ i, if z ≤ I i then w i else if z ≤ I i + p then r i else 0 := by
  classical
  let L := univ.filter fun a => z ≤ X a
  let N := univ.filter fun i => z ≤ I i
  let x (a : A) := if a ∈ L then G.q a else 0
  let v (i : V) := if z ≤ I i then w i else if z ≤ I i + p then r i else 0
  have hx (a) : 0 ≤ x a := by unfold x; split <;> first | exact G.q0 _ | exact le_rfl
  have hv (i) : 0 ≤ v i := by unfold v; split_ifs <;> first | exact hw _ | exact hr _ | exact le_rfl
  have hx' (a) (ha : 0 < x a) : a ∈ L ∧ 0 < G.q a := by
    unfold x at ha
    split at ha
    · exact ⟨by assumption,ha⟩
    exact False.elim (lt_irrefl _ ha)
  have cover (a : A) (ha : a ∈ L) (i : V) (hi : i ∈ R a) (hn : i ∉ N) :
      i ∈ R s ∧ k i s < k i a := by
    have h : ¬(i ∉ R s ∨ k i a ≤ k i s) :=
      fun he => hn (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans (front i a hi he)⟩)
    push Not at h
    exact h
  have hf : Fits G.S G.P v 0 x := by
    intro a ha
    obtain ⟨haL,hqa⟩ := hx' a ha
    have hb (i) (hi : i ∈ G.S a \ N) : i ∈ R s ∧ k i s < k i a :=
      cover a haL i (G.sub a (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2
    have hsub : prefixSet R k s (G.S a \ N) ⊆ G.P a \ L := by
      intro b hmem
      obtain ⟨i,hi,hiR,hk⟩ := mem_prefix.mp hmem
      exact mem_sdiff.mpr ⟨mem_prefix.mpr
        ⟨i,(mem_sdiff.mp hi).1,hiR,hk.trans (hb i hi).2.le⟩,
        fun hl => (cover b hl i hiR (mem_sdiff.mp hi).2).2.not_ge hk⟩
    have hp := (pay _ (fun _ hi => (hb _ hi).1 : G.S a \ N ⊆ R s)).trans
      (sum_le_sum_of_subset_of_nonneg hsub fun b _ _ => G.q0 b)
    have he : (∑ b ∈ G.P a, G.q b) ≤ ∑ i ∈ G.S a, w i := G.fit a hqa
    have hv' : (∑ i ∈ G.S a ∩ N, v i) = ∑ i ∈ G.S a ∩ N, w i :=
      sum_congr rfl fun i hi => ite_eq_left (mem_filter.mp (mem_inter.mp hi).2).2
    have hr' : (∑ i ∈ G.S a \ N, v i) = ∑ i ∈ G.S a \ N, r i := by
      refine sum_congr rfl fun i hi => ?_
      have hn : ¬ z ≤ I i := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      have ha' := (mem_filter.mp haL).2.trans (bound _ _ (G.sub a (mem_sdiff.mp hi).1))
      simp only [v,ite_eq_right hn,ite_eq_left ha']
    rw [zero_add,← sum_inter_add_sum_sdiff (G.S a) N v,hv',hr']
    simp only [x,← sum_filter,filter_mem_eq_inter]
    rw [sum_sub_distrib] at hp
    linarith only [he,hp,sum_inter_add_sum_sdiff (G.P a) L G.q,
      sum_inter_add_sum_sdiff (G.S a) N w]
  have hq := amount G.history hv hx hf (fun a ha => G.self (hx' a ha).2)
  simpa only [x,v,L,← sum_filter,filter_mem_eq_inter,univ_inter] using hq

theorem tail (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (pay : Covers R k w s G.q r) (hp : 0 ≤ p)
    (front : SparseSigned.Front (R := R) (k := k) s X I)
    (bound : ∀ i a, i ∈ R a → X a ≤ I i + p)
    (room : ∀ i, I i < H → i ∈ R s ∧ H ≤ I i + p)
    (z : ℝ) :
    (∑ a ∈ univ.filter (fun a => z ≤ X a), G.q a) +
      (if z ≤ H then (∑ i, w i) - ∑ a, G.q a else 0) ≤
      (∑ i ∈ univ.filter (fun i => z ≤ I i), (w i - r i)) +
        ∑ i ∈ univ.filter (fun i => z ≤ I i + p), r i := by
  classical
  by_cases hz : z ≤ H
  · let B := univ.filter fun i => ¬ z ≤ I i
    let L := univ.filter fun a => z ≤ X a
    have hb (i) (hi : i ∈ B) := room i ((lt_of_not_ge (mem_filter.mp hi).2).trans_le hz)
    have hc (i) : z ≤ I i + p := by
      by_cases hi : z ≤ I i
      · exact hi.trans (le_add_of_nonneg_right hp)
      exact hz.trans (hb i (mem_filter.mpr ⟨mem_univ _,hi⟩)).2
    have hs : prefixSet R k s B ⊆ univ \ L := by
      intro a ha
      obtain ⟨i,hi,hiR,hk⟩ := mem_prefix.mp ha
      exact mem_sdiff.mpr ⟨mem_univ _,fun hl => (mem_filter.mp hi).2
        ((mem_filter.mp hl).2.trans (front _ _ hiR (Or.inr hk)))⟩
    have hpay := (pay B (fun _ hi => (hb _ hi).1 : B ⊆ R s)).trans
      (sum_le_sum_of_subset_of_nonneg hs fun b _ _ => G.q0 b)
    have hc' : univ.filter (fun i => z ≤ I i + p) = univ :=
      filter_true_of_mem fun i _ => hc i
    have hi : (∑ i ∈ univ.filter (fun i => z ≤ I i), (w i - r i)) +
        (∑ i ∈ B, (w i - r i)) = (∑ i, w i) - ∑ i, r i := by
      rw [← sum_sub_distrib]
      exact sum_filter_add_sum_filter_not _ _ _
    have he := sum_inter_add_sum_sdiff univ L G.q
    rw [univ_inter] at he
    rw [hc',ite_eq_left hz]
    change (∑ a ∈ L, G.q a) + _ ≤ _
    linarith only [hi,he,hpay]
  rw [ite_eq_right hz,add_zero]
  refine (G.upper hw hr pay front bound z).trans_eq ?_
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : z ≤ I i
  · simp only [ite_eq_left hi,ite_eq_left (hi.trans (le_add_of_nonneg_right hp)),sub_add_cancel]
  simp only [ite_eq_right hi,zero_add]

/-- The allowance is charged only once, regardless of the number of
thresholds and even if the payoff changes sign relative to H. -/
theorem row (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (pay : Covers R k w s G.q r) (hp : 0 ≤ p)
    (front : SparseSigned.Front (R := R) (k := k) s X I)
    (bound : ∀ i a, i ∈ R a → X a ≤ I i + p)
    (room : ∀ i, I i < H → i ∈ R s ∧ H ≤ I i + p)
    (hX : ∀ a, 0 ≤ X a) (hI : ∀ i, 0 ≤ I i) (hH : 0 ≤ H) :
    (∑ a, G.q a * X a) + ((∑ i, w i) - ∑ a, G.q a) * H ≤
      (∑ i, w i * I i) + (∑ i, r i) * p := by
  let T := insert H (univ.image X ∪ (univ.image I ∪ univ.image fun i => I i + p))
  have hX' (a) : X a ∈ T := mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have hI' (i) : I i ∈ T := mem_insert_of_mem (mem_union_right _ (mem_union_left _
    (mem_image_of_mem _ (mem_univ _))))
  have hP' (i) : (fun j => I j + p) i ∈ T := mem_insert_of_mem (mem_union_right _
    (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
  obtain ⟨d,hd,_,hx,_⟩ := SparseIntegral.increments T
  have hs := sum_le_sum (s := T) fun z hz =>
    mul_le_mul_of_nonneg_right (G.tail hw hr pay hp front bound room z) (hd z hz)
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib] at hs
  rw [SparseIntegral.integrate hx G.q X hX',
    SparseIntegral.integrate hx (fun i => w i - r i) I hI',
    SparseIntegral.integrate hx r (fun i => I i + p) hP'] at hs
  have hmax (i) := max_eq_left (add_nonneg (hI i) hp)
  simp only [fun a => max_eq_left (hX a),fun i => max_eq_left (hI i),hmax,
    sub_mul,mul_add,sum_add_distrib,sum_sub_distrib] at hs
  have hh := hx H (mem_insert_self _ _)
  rw [max_eq_left hH] at hh
  have ht : (∑ z ∈ T, if z ≤ H then ((∑ i, w i) - ∑ a, G.q a) * d z else 0) =
      ((∑ i, w i) - ∑ a, G.q a) * H := by
    simpa only [mul_sum,mul_ite,mul_zero] using congrArg (fun x => ((∑ i, w i) - ∑ a, G.q a) * x) hh
  simp only [sub_mul] at ht
  rw [sum_mul,sub_mul]
  linarith only [hs,ht]

end Prices
end TopKVoting.SparseAllowance
