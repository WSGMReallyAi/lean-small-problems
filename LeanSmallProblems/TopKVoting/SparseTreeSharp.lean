module

public import LeanSmallProblems.TopKVoting.SparseExchange
public import LeanSmallProblems.TopKVoting.SparseTree

/-! # Sharp linear tradeoff between deficit and common column score -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseTreeSharp
open SparseTree SparseBlock SparsePotential SparseOffers SparseCoalitions SparseFine
open SparseRegroup SparseScalar SparseRows

variable {L : ℝ} (hl : 3 ≤ L)

def rep := Data.block hl (tight_ok hl) (tight_inside hl)

def x : N → N → ℝ :=
  ![![0,1,1,1,1],![1,0,1,0,1],![0,1,0,1,1],![1,1,1,0,1],0]
def z : N → N → ℝ :=
  ![![1,1,1,0,1],![1,0,1,1,0],![0,1,1,0,1],![1,1,1,1,0],0]

def H : Potentials (rep hl) where
  x := x
  z := z
  x0 i a := by fin_cases i <;> fin_cases a <;> norm_num [x]
  x1 i a := by fin_cases i <;> fin_cases a <;> norm_num [x]
  z0 i a := by fin_cases i <;> fin_cases a <;> norm_num [z]
  z1 i a := by fin_cases i <;> fin_cases a <;> norm_num [z]
  edge := by
    change ∀ s i a : N, 0 < key i a →
      x s a - z s i = if key i a < key i s then (1:ℝ) else 0
    norm_num [N,x,z,key,Fin.forall_fin_succ]

def e (L : ℝ) : N → ℝ := ![3,3,2*L,3,3]
def p (L : ℝ) : N → ℝ := ![0,2*L-3,2*L-3,0,0]

def value (L d : ℝ) := 12 + (2*L-2)*(2*L) + d*(2*L-6)
def q (L d : ℝ) : N → ℝ := ![0,2-d,2-d,0,2*L-2+d]

lemma paid (i a : N) (ha : 0 < key i a) :
    t L a ≤ e L i + preceding (rep hl) (p L) i a := by
  change t L a ≤ e L i + ∑ s : N, if key i a < key i s then p L s else 0
  fin_cases i <;> fin_cases a <;>
    norm_num [key,t,e,p,N,Fin.sum_univ_succ] at ha <;> norm_num [key,t,e,p,N,Fin.sum_univ_succ]

lemma covered (i : N) :
    lifted (B := rep hl) (p L) (H hl).z i ≤ e L i + (2*L-6) := by
  change ∑ s : N, p L s * z s i ≤ _
  fin_cases i <;> norm_num [e,p,z,N,Fin.sum_univ_succ] <;> linarith

lemma exact_scalar : totalCost (rep hl) (w L) 1 (e L) (p L) = value L 0 := by
  change (∑ i : N, w L i * e L i) + 1 * ∑ a : N, p L a = _
  norm_num [e,p,w,value,N,Fin.sum_univ_succ]
  ring

theorem upper {g : N → ℝ} (hg : Common (rep hl) true (fine (rep hl)) (w L) 1 g) :
    dot g (t L) ≤ value L (deficit (rep hl) (w L) g) := by
  have he := relay_bound (B := rep hl) (w := w L) (g := g) (D := 2*L-6)
    (p := p L) (e := e L) (t := t L) (h := 1) (H hl) (rep hl).w0 hg ⟨(0:N)⟩
    (fun s => by fin_cases s <;> norm_num [p] <;> linarith)
    (paid hl) (covered hl)
  rw [exact_scalar] at he
  unfold value at *
  exact he.trans_eq (by ring)

def one (s : N) (u : ℝ) (X I : N → ℝ) : Data where
  p a := if s = a then u else 0
  x a := if s = a then X else 0
  I a := if s = a then I else 0

lemma witness (s : N) (u : ℝ) (X I : N → ℝ) (hu : Allowed (rep hl) s u X I) :
    (one s u X I).Rows ∧ (one s u X I).Inside := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro j; by_cases hsj : s = j <;> simp [one,hsj,hu.p0]
  · intro j a; by_cases hsj : s = j <;> simp [one,hsj,show 0 ≤ X a from hu.X0 a]
  · intro j i; by_cases hsj : s = j <;> simp [one,hsj,show 0 ≤ I i from hu.I0 i]
  · intro j i a ha
    by_cases hsj : s = j
    · simpa [one,hsj] using hu.ref i a ha
    simp [one,hsj]
  · intro j i a ha hj
    by_cases hsj : s = j
    · subst j; simpa [one] using hu.front i a ha hj
    simp [one,hsj]
  intro j i a b ha hb
  by_cases hsj : s = j
  · simpa [one,hsj] using hu.order i a b ha hb
  simp [one,hsj]

lemma delta (d : ℝ) : deficit (rep hl) (w L) (q L d) = d := by
  change (∑ i : N, w L i) - (∑ a : N, q L d a) = _
  norm_num [w,q,N,Fin.sum_univ_succ]
  ring

lemma trade {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (s : N) (u : ℝ) (X I : N → ℝ)
    (hu : Allowed (rep hl) s u X I) :
    0 ≤ row (rep hl) (SparseCone.original (rep hl)) (q L d) u X I := by
  have hz := witness hl s u X I hu
  have h1 := Data.prefix_row hl hz.1 s
  have h2 := Data.relay_row hl hz.1 hz.2 s
  simp only [one,Data.bill,ite_true] at h1 h2
  change 0 ≤ (∑ i : N, w L i * I i) + (1 + ∑ a : N, q L d a - ∑ i : N, w L i) * u -
    ∑ a : N, q L d a * X a
  norm_num [w,q,N,Fin.sum_univ_succ]
  linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hd.2),
    mul_le_mul_of_nonneg_left h2 hd.1]

lemma feasible {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    Common (rep hl) true (fine (rep hl)) (w L) 1 (q L d) := by
  have hf := (flexible_iff (rep hl) (SparseCone.original (rep hl)) (q L d)
    (rep hl).w0).mpr (trade hl hd)
  refine ⟨fun a => ?_,?_⟩
  · fin_cases a <;> norm_num [q] <;> linarith [hd.1,hd.2]
  rintro _ ⟨s,rfl⟩
  have hh : capacity (rep hl) (w L) 1 (q L d) =
      quota (rep hl) (SparseCone.original (rep hl)) (q L d) := by
    ext a
    change 1 + (∑ b : N, q L d b) - ∑ i : N, w L i =
      1 - ((∑ i : N, w L i) - ∑ b : N, q L d b)
    ring
  rw [hh]
  exact hf s

theorem sharp {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    IsGreatest {v | ∃ g : N → ℝ, Common (rep hl) true (fine (rep hl)) (w L) 1 g ∧
      deficit (rep hl) (w L) g = d ∧ v = dot g (t L)} (value L d) := by
  refine ⟨⟨q L d,feasible hl hd,delta hl d,?_⟩,?_⟩
  · norm_num [value,dot,t,q,N,Fin.sum_univ_succ]
    ring
  rintro _ ⟨g,hg,he,rfl⟩
  rw [← he]
  exact upper hl hg

end TopKVoting.SparseTreeSharp
