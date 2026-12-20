module

public import LeanSmallProblems.FairAccessUnit
public import LeanSmallProblems.FairDivision
public import Mathlib.Data.Fin.Tuple.Basic

/-! A path of pairs. Each person has an anchor, shares one pin with
their partner, and approves at most one link to a neighboring pair. -/
@[expose] public section
namespace FairMany.Access.Path
open Set

abbrev Row (s : ℕ) := Fin (s+1)
abbrev Agent (s : ℕ) := Row s × Bool
abbrev Stock (s : ℕ) := Agent s ⊕ Row s ⊕ Fin s ⊕ Bool

variable {s : ℕ}

def anchor (a : Agent s) : Stock s := .inl a
def pin (i : Row s) : Stock s := .inr (.inl i)
def link (j : Fin s) : Stock s := .inr (.inr (.inl j))
def extra (s : ℕ) (b : Bool) : Stock s := .inr (.inr (.inr b))

def first (s : ℕ) : Agent s := (0,false)
def last (s : ℕ) : Agent s := (Fin.last s,true)

def before : Stock s → Agent s
  | .inl a => a
  | .inr (.inl i) => (i,true)
  | .inr (.inr (.inl j)) => (j.succ,false)
  | .inr (.inr (.inr _)) => first s

def after : Stock s → Agent s
  | .inl a => a
  | .inr (.inl i) => (i,false)
  | .inr (.inr (.inl j)) => (j.castSucc,true)
  | .inr (.inr (.inr _)) => last s

def start (a : Agent s) := {x | before x = a}
def finish (a : Agent s) := {x | after x = a}

theorem full (s : ℕ) : Partitioned (start (s := s)) :=
  ⟨fun _ _ _ h t ↦ h.symm.trans t,fun x ↦ ⟨before x,rfl⟩⟩

theorem final_full (s : ℕ) : Partitioned (finish (s := s)) :=
  ⟨fun _ _ _ h t ↦ h.symm.trans t,fun x ↦ ⟨after x,rfl⟩⟩

def own (a : Agent s) : Set (Stock s) := {anchor a,pin a.1}
def eligible (a : Agent s) : Set (Stock s) :=
  {x | ∃ j, x = link j ∧ (a = (j.succ,false) ∨ a = (j.castSucc,true))}

def links (s : ℕ) : Finset (Stock s) := Finset.univ.image link

lemma stock_size (s : ℕ) : (links s).card = s := by
  have inj : Function.Injective (link (s := s)) := by intro i j h; simpa [link] using h
  rw [links,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

lemma shared (s : ℕ) : Flow.Shared eligible Prod.fst (links s) := by
  rintro _ _ x ⟨j,rfl,_⟩ _ _
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma private_rows (s : ℕ) : Pool.Private (own (s := s)) Prod.fst := by
  intro i j x l r
  simp only [own,mem_insert_iff,mem_singleton_iff] at l r
  rcases l with rfl|rfl
  · exact congrArg Prod.fst (show i = j by simpa [anchor,pin] using r)
  simpa [anchor,pin] using r

lemma separate (a b : Agent s) : Disjoint (own a) (eligible b) := by
  apply disjoint_left.mpr
  rintro _ h ⟨j,rfl,_⟩
  simp [own,anchor,pin,link] at h

lemma single (a : Agent s) : (eligible a).Subsingleton := by
  rintro _ ⟨i,rfl,l|l⟩ _ ⟨j,rfl,r|r⟩ <;> rw [l] at r <;>
    simp only [Prod.mk.injEq, Fin.succ_inj, Fin.castSucc_inj, and_true, Bool.false_eq_true,
      Bool.true_eq_false, and_false] at r
  all_goals exact congrArg link r

lemma load (i : Row s) : Pool.load Prod.fst (fun _ : Agent s ↦ 1) i = 2 := by
  rw [Pool.load,Finset.sum_filter,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ n; simp [n]
  simp

lemma start_first (s : ℕ) :
    start (first s) = {anchor (first s),extra s true,extra s false} := by
  ext (a|i|j|b) <;> simp [start,first,before,anchor,extra]

lemma start_right (i : Row s) : start (i,true) = {anchor (i,true),pin i} := by
  ext (a|t|j|b) <;> simp [start,before,anchor,pin,first]

lemma start_left (j : Fin s) : start (j.succ,false) = {anchor (j.succ,false),link j} := by
  ext (a|t|l|b) <;> simp [start,before,anchor,link,first,eq_comm]

lemma finish_last (s : ℕ) :
    finish (last s) = {anchor (last s),extra s true,extra s false} := by
  ext (a|i|j|b) <;> simp [finish,last,after,anchor,extra]

lemma finish_left (i : Row s) : finish (i,false) = {anchor (i,false),pin i} := by
  ext (a|t|j|b) <;> simp [finish,after,anchor,pin,last]

lemma finish_right (j : Fin s) :
    finish (j.castSucc,true) = {anchor (j.castSucc,true),link j} := by
  ext (a|i|l|b) <;> simp [finish,after,anchor,link,last,eq_comm]

end FairMany.Access.Path
