module

public import LeanSmallProblems.TopKVoting.SparseWitness

/-! # Four marks and nine demands separating the two reserve criteria -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseMasks
open SparseWitness SparsePairUnion

abbrev V := Fin 8
abbrev J := Fin 4
abbrev B := Fin 9
abbrev A := J ⊕ B

def w : V → ℝ := ![71,51,135,165,22,20,84,10]
def mark : J → Finset V := ![{0,4,6,7},{1,4,5,6,7},{2,4,5,7},{3,4}]
def tile : B → Finset V :=
  ![{1,2,3,5},{2,3},{0,1,3,6},{1,3},{0,3},{0,1,2,5,6,7},{1,2,5},{0,2},{0,1,6}]

def S : A → Finset V := Sum.elim mark tile
def q : B → ℝ := ![10,64,54,10,20,64,10,10,10]
def x : A → ℝ := Sum.elim (fun _ => 1/40) (fun b => 99/100 * q b)

lemma wpos (i : V) : 0 < w i := by fin_cases i <;> norm_num [w]
lemma total : (∑ i, w i) = 558 := by norm_num [w,V,Fin.sum_univ_succ]
lemma xpos (a : A) : 0 < x a := by
  cases a with
  | inl j => norm_num [x]
  | inr b => fin_cases b <;> norm_num [x,q]

lemma covers (i : V) : ∃ j, i ∈ mark j := by
  revert i
  decide

lemma sizes (j : J) : (∑ i ∈ mark j, w i) = 187 := by
  fin_cases j <;> norm_num [mark,w,sum_insert]

lemma degrees (j : J) : avoid S x (mark j) = 9306/100 := by
  classical
  fin_cases j <;>
    norm_num [avoid,S,x,q,mark,tile,Fintype.sum_sum_type,Fin.sum_univ_succ,J,B,V,
      disjoint_insert_left,disjoint_singleton_left]

lemma high (j : J) : Heavy S w x 186 (.inl j) := by
  refine ⟨xpos _,?_⟩
  change SparseDescent.slope 186 (∑ i, w i) < 2 * avoid S x (mark j)
  rw [degrees,total]
  norm_num [SparseDescent.slope]

def r : Fin 3 → V → ℝ := ![![71,-20,78,108,22,20,27,10],
  ![24,24,24,162,22,20,84,10],![61,41,125,165,22,20,84,10]]
def p : J → ℝ := ![1,1,1,2]

lemma le (l : Fin 3) (i : V) : r l i ≤ w i := by
  fin_cases l <;> fin_cases i <;> norm_num [r,w]

lemma cost : (∑ l, bill w (r l)) = 460 := by
  norm_num [bill,w,r,V,Fin.sum_univ_succ]

set_option maxHeartbeats 1100000 in
-- Verify the incidences and all three reserve evaluations one support at a time.
lemma cover_test (a : A) :
    (∑ j, p j * feature (mark j) (S a)) ≤ ∑ l, (1:ℝ) * SparseWitness.hit (r l) 186 (S a) := by
  cases a with
  | inl j =>
    have hh (l : J) : ¬Disjoint (mark j) (mark l) := by
      exact not_disjoint_iff.mpr ⟨4,by fin_cases j <;> decide,by fin_cases l <;> decide⟩
    simp only [S,Sum.elim_inl,feature,hh,ite_false,mul_zero,sum_const_zero]
    refine sum_nonneg fun l _ => ?_
    unfold SparseWitness.hit
    split <;> norm_num
  | inr b =>
    simp only [J, Fin.sum_univ_succ]
    fin_cases b <;> norm_num [feature,SparseWitness.hit,mark,tile,S,p,r,
      disjoint_insert_left,disjoint_singleton_left,sum_insert]

theorem upper {P : A → Finset A} {k : V → A → ℕ} {y : A → ℝ}
    (hk : SparseGreedy.History S P k) (hy : ∀ a, 0 ≤ y a)
    (hf : SparseGreedy.Fits S P w 186 y) :
    ∑ j, p j * avoid S y (mark j) ≤ 460 := by
  have he := mixture hk hy hf (by norm_num) mark p r (fun _ => 1) le
    (fun _ => by norm_num) (fun a _ => cover_test a)
  simpa only [one_mul,cost] using he

theorem impossible {P : A → Finset A} {k : V → A → ℕ}
    (hk : SparseGreedy.History S P k) : ¬SparseGreedy.Fits S P w 186 x := by
  intro hf
  have hu := upper hk (fun a => (xpos a).le) hf
  norm_num [degrees,J,Fin.sum_univ_succ,p] at hu

end TopKVoting.SparseMasks
