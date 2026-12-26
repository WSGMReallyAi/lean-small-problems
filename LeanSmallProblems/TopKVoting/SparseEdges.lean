module

public import LeanSmallProblems.TopKVoting.SparseRegions

/-! # Overlap pays in at least one direction

The only pairs which can escape the quadratic charge are disjoint
pairs of active sets. Their weighted degree is limited by the capacity
of the complementary voter region.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseEdges
open SparseGreedy SparseRegions

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

def cost (P : A → Finset A) (x : A → ℝ) := ∑ a, x a * ∑ b ∈ P a, x b
def edges (S : A → Finset V) (x : A → ℝ) := ∑ a, x a * away S x a

omit [Fintype V] in
theorem orient (hk : History S P k) (hx : ∀ a, 0 ≤ x a) :
    (∑ a, x a)^2 ≤ 2 * cost P x + edges S x := by
  classical
  let F (a b : A) := x a * if b ∈ P a then x b else 0
  have h (a b : A) :
      x a * x b ≤ F a b + F b a + x a * (if Disjoint (S b) (S a) then x b else 0) := by
    have hr : Disjoint (S b) (S a) ∨ b ∈ P a ∨ a ∈ P b := by
      by_cases hdis : Disjoint (S b) (S a)
      · exact Or.inl hdis
      obtain ⟨i,hib,hia⟩ := not_disjoint_iff.mp hdis
      exact Or.inr ((le_total (k i b) (k i a)).imp
        (hk i _ _ hib hia) (hk i _ _ hia hib))
    unfold F
    split_ifs <;> first | nlinarith only [mul_nonneg (hx a) (hx b)] | tauto
  have hg := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => h a b
  have fe : (∑ a, ∑ b, F a b) = cost P x := by
    simp only [F,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,cost]
  have ff : (∑ a, ∑ b, F b a) = cost P x := by rw [sum_comm]; exact fe
  simp only [sum_add_distrib,fe,ff] at hg
  simpa only [← mul_sum,← sum_mul,← sq,two_mul,edges,away] using hg

omit [Fintype V] in
lemma degree0 (hx : ∀ a, 0 ≤ x a) (S : A → Finset V) (a : A) : 0 ≤ away S x a :=
  sum_nonneg fun b _ => by split <;> first | exact hx b | exact le_rfl

theorem outside (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (a : A) (hd : 0 < away S x a) :
    (∑ i ∈ S a, w i) + h + away S x a ≤ ∑ i, w i := by
  classical
  let y (b : A) := if Disjoint (S b) (S a) then x b else 0
  let v (i : V) := if i ∈ S a then 0 else w i
  have hv (i : V) : 0 ≤ v i := by unfold v; split <;> first | exact hw i | exact le_rfl
  have hy (b : A) : 0 ≤ y b ∧ y b ≤ x b := by unfold y; split <;> simp [hx b]
  have hn : ∃ b, 0 < y b := by
    by_contra! h
    exact hd.not_ge (sum_nonpos fun b _ => h b)
  have hyf : Fits S P v h y := by
    intro b hb
    have hd' : Disjoint (S b) (S a) := by
      by_contra he
      simp [y,he] at hb
    refine (add_le_add le_rfl (sum_le_sum fun j _ => (hy j).2)).trans
      ((hf b (hb.trans_le (hy b).2)).trans_eq ?_)
    exact sum_congr rfl fun i hi => (ite_eq_right (disjoint_left.mp hd' hi)).symm
  have hq := arbitrary_region hk hv (fun b => (hy b).1) hyf hh hn
  have he : (∑ i ∈ S a, w i) + ∑ i, v i = ∑ i, w i := by
    rw [← show (∑ i, if i ∈ S a then w i else 0) = ∑ i ∈ S a, w i by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter],← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold v; split <;> simp
  change _ + _ + (∑ b, y b) ≤ _
  linarith only [he,hq]

def endpoint (S : A → Finset V) (x : A → ℝ) (a : A) :=
  if 0 < away S x a then x a else 0

omit [Fintype V] in
lemma endpoint_le (hx : ∀ a, 0 ≤ x a) (S : A → Finset V) (a : A) :
    0 ≤ endpoint S x a ∧ endpoint S x a ≤ x a := by
  unfold endpoint
  split <;> simp [hx a]

omit [Fintype V] in
lemma degree_endpoint (hx : ∀ a, 0 ≤ x a) (S : A → Finset V) {a : A} (ha : 0 < x a) :
    away S (endpoint S x) a = away S x a := by
  classical
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : Disjoint (S b) (S a)
  · have hp : 0 < away S x b := by
      apply lt_of_lt_of_le _ (single_le_sum (s := univ)
        (f := fun j => if Disjoint (S j) (S b) then x j else 0)
        (fun j _ => by split <;> first | exact hx _ | exact le_rfl) (mem_univ a))
      simpa [hb.symm] using ha
    simp [endpoint,hp]
  simp [hb]

omit [Fintype V] in
lemma edges_endpoint (hx : ∀ a, 0 ≤ x a) (S : A → Finset V) :
    edges S (endpoint S x) = edges S x := by
  refine sum_congr rfl fun a _ => ?_
  rcases (hx a).eq_or_lt with ha|ha
  · simp [endpoint,← ha]
  rw [degree_endpoint hx S ha]
  rcases (degree0 hx S a).eq_or_lt with hd|hd
  · simp [← hd]
  simp [endpoint,hd]

theorem endpoint_charge (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) :
    cost P (endpoint S x) + edges S x ≤ ((∑ i, w i) - 2*h) * ∑ a, endpoint S x a := by
  rw [cost,edges,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rcases (degree0 hx S a).eq_or_lt with hd|hd
  · simp [endpoint,← hd]
  rcases (hx a).eq_or_lt with ha|ha
  · simp [endpoint,← ha]
  have hs : (∑ b ∈ P a, endpoint S x b) ≤ ∑ b ∈ P a, x b :=
    sum_le_sum fun b _ => (endpoint_le hx S b).2
  have bound : (∑ b ∈ P a, endpoint S x b) + away S x a ≤ (∑ i, w i) - 2*h := by
    linarith only [outside hk hw hx hf hh a hd,hf a ha,hs]
  rw [show endpoint S x a = x a from ite_eq_left hd,← mul_add,mul_comm _ (x a)]
  exact mul_le_mul_of_nonneg_left bound ha.le

theorem budget (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) :
    (∑ a, endpoint S x a)^2 + edges S x ≤
      2 * ((∑ i, w i) - 2*h) * ∑ a, endpoint S x a := by
  have he := orient hk (fun a => (endpoint_le hx S a).1)
  rw [edges_endpoint hx] at he
  linarith only [he,endpoint_charge hk hw hx hf hh]

end TopKVoting.SparseEdges
