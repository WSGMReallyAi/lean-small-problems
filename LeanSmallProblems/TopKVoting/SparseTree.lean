module

public import LeanSmallProblems.TopKVoting.SparseBlock

/-! # A path of reported pairs with an arbitrarily large relay gain

The positive-weight reports are CF, BF, F, AC, DB. Ignoring the
one-name leaf, their incidence tree is the subdivided path A-C-F-B-D.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseTree
open SparseBlock

abbrev N := Fin 5
def key : N → N → ℕ :=
  ![![0,0,2,0,1], ![0,2,0,0,1], ![0,0,0,0,1], ![2,0,1,0,0], ![0,1,0,2,0]]
def w (L : ℝ) : N → ℝ := ![2,2,2*L-4,1,1]
def t (L : ℝ) : N → ℝ := ![1,3,3,1,2*L]
def u : N → ℝ := ![0,1,1,0,1]

structure Data where
  p : N → ℝ
  x : N → N → ℝ
  I : N → N → ℝ

namespace Data
variable (D : Data) (L : ℝ)

def b := ∑ s, D.p s
def bill (s : N) := 2 * D.I s 0 + 2 * D.I s 1 + (2*L-4) * D.I s 2 + D.I s 3 + D.I s 4
def score := (∑ s, D.bill L s) - (2*L+1) * D.b

structure Rows : Prop where
  p0 : ∀ s, 0 ≤ D.p s
  x0 : ∀ s a, 0 ≤ D.x s a
  I0 : ∀ s i, 0 ≤ D.I s i
  ref : ∀ s i a, 0 < key i a → D.x s a - D.p s ≤ D.I s i
  front : ∀ s i a, 0 < key i a → key i s ≤ key i a → D.x s a ≤ D.I s i

structure Prefix : Prop extends D.Rows where
  col : ∀ a, D.b + t L a ≤ ∑ s, D.x s a

def Inside := ∀ s i a b, 0 < key i a → key i b ≤ key i a → D.x s a - D.x s b ≤ D.I s i

variable {D L}

lemma prefix_row (hl : 3 ≤ L) (h : D.Rows) (s : N) :
    2 * D.x s 1 + 2 * D.x s 2 + (2*L-2) * D.x s 4 ≤ D.bill L s + D.p s := by
  have hc := h.front s 0 2 (by decide) (by fin_cases s <;> decide)
  have hb := h.front s 1 1 (by decide) (by fin_cases s <;> decide)
  have hf := mul_le_mul_of_nonneg_left (h.front s 2 4 (by decide) (by fin_cases s <;> decide))
    (by linarith : 0 ≤ 2*L-4)
  have h₀ := h.p0 s
  unfold bill
  fin_cases s
  · linarith! only [hc,hb,hf,h.ref 0 3 2 (by decide),h.front 0 0 4 (by decide) (by decide),
      h.front 0 1 4 (by decide) (by decide),h.front 0 4 1 (by decide) (by decide)]
  · linarith! only [hc,hb,hf,h.ref 1 1 4 (by decide),h.front 1 0 4 (by decide) (by decide),
      h.front 1 3 2 (by decide) (by decide),h.front 1 4 1 (by decide) (by decide)]
  · linarith! only [hc,hb,hf,h.ref 2 0 4 (by decide),h.front 2 1 4 (by decide) (by decide),
      h.front 2 3 2 (by decide) (by decide),h.front 2 4 1 (by decide) (by decide)]
  · linarith! only [hc,hb,hf,h.ref 3 4 1 (by decide),h.front 3 0 4 (by decide) (by decide),
      h.front 3 1 4 (by decide) (by decide),h.front 3 3 2 (by decide) (by decide)]
  · linarith! only [hc,hb,hf,h₀,h.front 4 0 4 (by decide) (by decide),
      h.front 4 1 4 (by decide) (by decide),h.front 4 3 2 (by decide) (by decide),
      h.front 4 4 1 (by decide) (by decide)]

lemma relay_row (hl : 3 ≤ L) (h : D.Rows) (g : D.Inside) (s : N) :
    D.x s 1 + D.x s 2 + (2*L-1) * D.x s 4 ≤ D.bill L s := by
  have hf := mul_le_mul_of_nonneg_left (h.front s 2 4 (by decide) (by fin_cases s <;> decide))
    (by linarith : 0 ≤ 2*L-4)
  unfold bill
  fin_cases s
  · linarith! only [hf,h.I0 0 3,h.front 0 0 2 (by decide) (by decide),
      h.front 0 0 4 (by decide) (by decide),h.front 0 1 4 (by decide) (by decide),
      h.front 0 4 1 (by decide) (by decide)]
  · linarith! only [hf,h.front 1 3 2 (by decide) (by decide),
      h.front 1 0 4 (by decide) (by decide),h.front 1 1 1 (by decide) (by decide),
      g 1 1 4 3 (by decide) (by decide),h.front 1 4 3 (by decide) (by decide)]
  · linarith! only [hf,h.front 2 0 2 (by decide) (by decide),
      h.front 2 1 4 (by decide) (by decide),h.front 2 4 1 (by decide) (by decide),
      g 2 0 4 0 (by decide) (by decide),h.front 2 3 0 (by decide) (by decide)]
  · linarith! only [hf,h.I0 3 4,h.front 3 0 4 (by decide) (by decide),
      h.front 3 1 4 (by decide) (by decide),h.front 3 1 1 (by decide) (by decide),
      h.front 3 3 2 (by decide) (by decide)]
  · linarith! only [hf,h.I0 4 4,h.front 4 0 4 (by decide) (by decide),
      h.front 4 1 4 (by decide) (by decide),h.front 4 1 1 (by decide) (by decide),
      h.front 4 3 2 (by decide) (by decide)]

theorem prefix_bound (hl : 3 ≤ L) (h : D.Prefix L) :
    12 + (2*L-2)*(2*L) ≤ D.score L := by
  have hh := sum_le_sum (s := univ) fun s _ => prefix_row hl h.toRows s
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib] at hh
  have h₁ : D.b + 3 ≤ ∑ s, D.x s 1 := h.col 1
  have h₂ : D.b + 3 ≤ ∑ s, D.x s 2 := h.col 2
  have h₄ : D.b + 2*L ≤ ∑ s, D.x s 4 := h.col 4
  change _ ≤ _ + D.b at hh
  unfold score
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ 2*L-2)]

theorem full_bound (hl : 3 ≤ L) (h : D.Prefix L) (g : D.Inside) :
    6 + (2*L-1)*(2*L) ≤ D.score L := by
  have hh := sum_le_sum (s := univ) fun s _ => relay_row hl h.toRows g s
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hh
  have h₁ : D.b + 3 ≤ ∑ s, D.x s 1 := h.col 1
  have h₂ : D.b + 3 ≤ ∑ s, D.x s 2 := h.col 2
  have h₄ : D.b + 2*L ≤ ∑ s, D.x s 4 := h.col 4
  unfold score
  linarith only [hh,h₁,h₂,mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ 2*L-1)]
def block (hl : 3 ≤ L) (h : D.Prefix L) (g : D.Inside) : Block where
  A := N
  V := N
  key := key
  w := w L
  p := D.p
  u := u
  x := D.x
  I i s := D.I s i
  w0 i := by fin_cases i <;> norm_num [w]; linarith
  p0 := h.p0
  u0 a := by fin_cases a <;> norm_num [u]
  x0 := h.x0
  I0 i s := h.I0 s i
  cover i := by fin_cases i <;> norm_num [u,key,N,Fin.sum_univ_succ]
  col a := by
    refine le_trans (add_le_add le_rfl ?_) (h.col a)
    fin_cases a <;> norm_num [w,key,t,N,Fin.sum_univ_succ]; linarith
  ref i s := h.ref s i
  front i s := h.front s i
  order i s := g s i

lemma cost_eq (hl : 3 ≤ L) (h : D.Prefix L) (g : D.Inside) :
    (block hl h g).E + (block hl h g).b = D.score L := by
  change (∑ s, ∑ i, w L i * (D.I s i - D.p s)) + D.b = D.score L
  have he (s : N) : ∑ i, w L i * (D.I s i - D.p s) = D.bill L s - (2*L+2) * D.p s := by
    norm_num [w,N,Fin.sum_univ_succ,bill]
    ring
  simp only [he,sum_sub_distrib,← mul_sum,score,b]
  ring

end Data

def loose (L : ℝ) : Data where
  p := ![0,2*L-3,2*L-3,0,0]
  x := ![0,![3*L-5,L,3*L-3,L,3*L-3],![L,3*L-3,L,3*L-5,3*L-3],0,0]
  I := ![0,![3*L-3,L,3*L-3,3*L-3,L],![L,3*L-3,3*L-3,L,3*L-3],0,0]

def tight (L : ℝ) : Data where
  p := ![0,L,L,0,0]
  x := ![0,![L+1,L,L+3,L,2*L],![L,L+3,L,L+1,2*L],0,0]
  I := ![0,![2*L,L,2*L,L+3,L],![L,2*L,2*L,L,L+3],0,0]

variable {L : ℝ}

theorem loose_ok (hl : 3 ≤ L) : (loose L).Prefix L := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;>
    norm_num [loose,Data.b,t,key,N,Fin.forall_fin_succ,Fin.sum_univ_succ] <;>
    grind

theorem tight_ok (hl : 3 ≤ L) : (tight L).Prefix L := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩ <;>
    norm_num [tight,Data.b,t,key,N,Fin.forall_fin_succ,Fin.sum_univ_succ] <;>
    grind

theorem tight_inside (hl : 3 ≤ L) : (tight L).Inside := by
  norm_num [Data.Inside,tight,key,N,Fin.forall_fin_succ]
  grind

theorem optima (hl : 3 ≤ L) :
    IsLeast {v : ℝ | ∃ D : Data, D.Prefix L ∧ D.score L = v} (12+(2*L-2)*(2*L)) ∧
    IsLeast {v : ℝ | ∃ D : Data, D.Prefix L ∧ D.Inside ∧ D.score L = v} (6+(2*L-1)*(2*L)) := by
  constructor
  · refine ⟨⟨loose L,loose_ok hl,?_⟩,?_⟩
    · norm_num [Data.score,Data.bill,Data.b,loose,N,Fin.sum_univ_succ]
      ring
    rintro _ ⟨D,h,rfl⟩
    exact Data.prefix_bound hl h
  refine ⟨⟨tight L,tight_ok hl,tight_inside hl,?_⟩,?_⟩
  · norm_num [Data.score,Data.bill,Data.b,tight,N,Fin.sum_univ_succ]
    ring
  rintro _ ⟨D,h,g,rfl⟩
  exact Data.full_bound hl h g

end TopKVoting.SparseTree
