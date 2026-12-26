module

public import LeanSmallProblems.TopKVoting.SparseBlock

/-! # A five-name obstruction to dropping internal comparisons

Ballot groups are CF, BF, F, AC, DBF with masses 2,1,2,1,1.
The full optimum of E+b is 33. Keeping only the reference and
weak-prefix constraints gives 32. Both values have integer witnesses.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseRelay
open SparseBlock

abbrev N := Fin 5
def key : N → N → ℕ :=
  ![![0,0,2,0,1], ![0,2,0,0,1], ![0,0,0,0,1], ![2,0,1,0,0], ![0,2,0,3,1]]
def w : N → ℝ := ![2,1,2,1,1]
def t : N → ℝ := ![1,2,3,1,6]
def u : N → ℝ := ![0,0,1,0,1]

structure Data where
  p : N → ℝ
  x : N → N → ℝ
  I : N → N → ℝ

namespace Data
variable (D : Data)

def b := ∑ s, D.p s
def bill (s : N) := 2 * D.I s 0 + D.I s 1 + 2 * D.I s 2 + D.I s 3 + D.I s 4
def score := (∑ s, D.bill s) - 6 * D.b

structure Prefix : Prop where
  p0 : ∀ s, 0 ≤ D.p s
  x0 : ∀ s a, 0 ≤ D.x s a
  I0 : ∀ s i, 0 ≤ D.I s i
  col : ∀ a, D.b + t a ≤ ∑ s, D.x s a
  ref : ∀ s i a, 0 < key i a → D.x s a - D.p s ≤ D.I s i
  front : ∀ s i a, 0 < key i a → key i s ≤ key i a → D.x s a ≤ D.I s i

def Inside := ∀ s i a b, 0 < key i a → key i b ≤ key i a → D.x s a - D.x s b ≤ D.I s i

variable {D}

lemma prefix_row (h : D.Prefix) (s : N) :
    D.x s 1 + 2 * D.x s 2 + 4 * D.x s 4 ≤ D.bill s + D.p s := by
  have hc := h.front s 0 2 (by decide) (by fin_cases s <;> decide)
  have hf := h.front s 2 4 (by decide) (by fin_cases s <;> decide)
  have h₀ := h.p0 s
  unfold bill
  fin_cases s
  · linarith! only [hc,hf,h.ref 0 3 2 (by decide),h.front 0 0 4 (by decide) (by decide),
      h.front 0 1 4 (by decide) (by decide),h.front 0 4 1 (by decide) (by decide)]
  · linarith! only [hc,hf,h.ref 1 1 4 (by decide),h.front 1 0 4 (by decide) (by decide),
      h.front 1 3 2 (by decide) (by decide),h.front 1 4 1 (by decide) (by decide)]
  · linarith! only [hc,hf,h.ref 2 0 4 (by decide),h.front 2 1 4 (by decide) (by decide),
      h.front 2 3 2 (by decide) (by decide),h.front 2 4 1 (by decide) (by decide)]
  · linarith! only [hc,hf,h.ref 3 4 1 (by decide),h.front 3 0 4 (by decide) (by decide),
      h.front 3 1 4 (by decide) (by decide),h.front 3 3 2 (by decide) (by decide)]
  · linarith! only [hc,hf,h₀,h.front 4 0 4 (by decide) (by decide),
      h.front 4 1 4 (by decide) (by decide),h.front 4 3 2 (by decide) (by decide),
      h.front 4 4 1 (by decide) (by decide)]

/-- To send to B use F → D on BF and D → B on DBF.
To send to C use F → A on CF and A → C on AC. -/
lemma relay_row (h : D.Prefix) (g : D.Inside) (s : N) :
    D.x s 2 + 5 * D.x s 4 ≤ D.bill s := by
  have hf := h.front s 2 4 (by decide) (by fin_cases s <;> decide)
  unfold bill
  fin_cases s
  · linarith! only [hf,h.I0 0 3,h.front 0 0 2 (by decide) (by decide),
      h.front 0 0 4 (by decide) (by decide),h.front 0 1 4 (by decide) (by decide),
      h.front 0 4 4 (by decide) (by decide)]
  · linarith! only [hf,h.front 1 3 2 (by decide) (by decide),
      h.front 1 0 4 (by decide) (by decide),g 1 1 4 3 (by decide) (by decide),
      h.front 1 4 3 (by decide) (by decide)]
  · linarith! only [hf,h.front 2 0 2 (by decide) (by decide),
      h.front 2 1 4 (by decide) (by decide),g 2 0 4 0 (by decide) (by decide),
      h.front 2 3 0 (by decide) (by decide),h.front 2 4 4 (by decide) (by decide)]
  · linarith! only [hf,h.I0 3 4,h.front 3 0 4 (by decide) (by decide),
      h.front 3 1 4 (by decide) (by decide),h.front 3 3 2 (by decide) (by decide)]
  · linarith! only [hf,h.I0 4 4,h.front 4 0 4 (by decide) (by decide),
      h.front 4 1 4 (by decide) (by decide),h.front 4 3 2 (by decide) (by decide)]

theorem prefix_bound (h : D.Prefix) : 32 ≤ D.score := by
  have hh := sum_le_sum (s := univ) fun s _ => prefix_row h s
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib] at hh
  have h₁ : D.b + 2 ≤ ∑ s, D.x s 1 := h.col 1
  have h₂ : D.b + 3 ≤ ∑ s, D.x s 2 := h.col 2
  have h₄ : D.b + 6 ≤ ∑ s, D.x s 4 := h.col 4
  change _ ≤ _ + D.b at hh
  unfold score
  linarith only [hh,h₁,h₂,h₄]

theorem full_bound (h : D.Prefix) (g : D.Inside) : 33 ≤ D.score := by
  have hh := sum_le_sum (s := univ) fun s _ => relay_row h g s
  rw [sum_add_distrib,← mul_sum] at hh
  have h₂ : D.b + 3 ≤ ∑ s, D.x s 2 := h.col 2
  have h₄ : D.b + 6 ≤ ∑ s, D.x s 4 := h.col 4
  unfold score
  linarith only [hh,h₂,h₄]

def block (h : D.Prefix) (g : D.Inside) : Block where
  A := N
  V := N
  key := key
  w := w
  p := D.p
  u := u
  x := D.x
  I i s := D.I s i
  w0 i := by fin_cases i <;> norm_num [w]
  p0 := h.p0
  u0 a := by fin_cases a <;> norm_num [u]
  x0 := h.x0
  I0 i s := h.I0 s i
  cover i := by fin_cases i <;> norm_num [u,key,N,Fin.sum_univ_succ]
  col a := by
    refine le_trans (add_le_add le_rfl ?_) (h.col a)
    fin_cases a <;> norm_num [w,key,t,N,Fin.sum_univ_succ]
  ref i s := h.ref s i
  front i s := h.front s i
  order i s := g s i

lemma cost_eq (h : D.Prefix) (g : D.Inside) :
    (block h g).E + (block h g).b = D.score := by
  change (∑ s, ∑ i, w i * (D.I s i - D.p s)) + D.b = D.score
  have he (s : N) : ∑ i, w i * (D.I s i - D.p s) = D.bill s - 7 * D.p s := by
    norm_num [w,N,Fin.sum_univ_succ,bill]
    ring
  simp only [he,sum_sub_distrib,← mul_sum,score,b]
  ring

end Data

def loose : Data where
  p := ![0,4,3,0,0]
  x := ![0,![10,6,10,6,10],![0,3,0,3,3],0,0]
  I := ![0,![10,6,10,10,6],![0,3,3,0,3],0,0]

def tight : Data where
  p := ![0,3,3,0,0]
  x := ![0,![4,2,6,3,6],![3,6,3,6,6],0,0]
  I := ![0,![6,3,6,6,3],![3,6,6,3,6],0,0]

theorem loose_ok : loose.Prefix := by
  constructor <;> norm_num [loose,Data.b,t,key,N,Fin.forall_fin_succ,Fin.sum_univ_succ]

theorem tight_ok : tight.Prefix := by
  constructor <;> norm_num [tight,Data.b,t,key,N,Fin.forall_fin_succ,Fin.sum_univ_succ]

theorem tight_inside : tight.Inside := by
  norm_num [Data.Inside,tight,key,N,Fin.forall_fin_succ]

theorem optima :
    IsLeast {v : ℝ | ∃ D : Data, D.Prefix ∧ D.score = v} 32 ∧
    IsLeast {v : ℝ | ∃ D : Data, D.Prefix ∧ D.Inside ∧ D.score = v} 33 := by
  constructor
  · refine ⟨⟨loose,loose_ok,?_⟩,?_⟩
    · norm_num [Data.score,Data.bill,Data.b,loose,N,Fin.sum_univ_succ]
    rintro _ ⟨D,h,rfl⟩
    exact Data.prefix_bound h
  refine ⟨⟨tight,tight_ok,tight_inside,?_⟩,?_⟩
  · norm_num [Data.score,Data.bill,Data.b,tight,N,Fin.sum_univ_succ]
  rintro _ ⟨D,h,g,rfl⟩
  exact Data.full_bound h g

end TopKVoting.SparseRelay
