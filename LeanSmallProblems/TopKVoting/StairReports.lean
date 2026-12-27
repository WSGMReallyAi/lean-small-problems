module

public import LeanSmallProblems.TopKVoting.StairNumbers

/-! # Disjoint alternating ballots sharing one last name

The free names are private to a group, while 'none' is present on
all ballots. Every group is an exact copy of SparseStairs up to
renaming and omission of foreign private names.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.StairReports
open SparseBlock SparseHeights SparseOffers StairNumbers

abbrev Local (k : ℕ) := Fin (2 * k + 1)
abbrev A (k R : ℕ) := Option (Fin R × Local k)
abbrev V (R : ℕ) := Fin R × Bool
variable {k R : ℕ}

def embed (v : Fin R) (a : SparseStairs.Name k) : A k R :=
  if ha : a.val < 2*k+1 then some (v,⟨a.val,ha⟩) else none
def rank (i : V R) (a : A k R) : ℕ :=
  match a with
  | none => SparseStairs.key k i.2 (SparseStairs.last k)
  | some (v,j) => if i.1 = v then SparseStairs.key k i.2 j.castSucc else 0
def wt (k : ℕ) (i : V R) : ℝ := SparseStairs.w (c k) i.2

lemma zero (k : ℕ) (v : Fin R) : embed v (0:SparseStairs.Name k) = some (v,0) := by
  simp [embed]
lemma final (k : ℕ) (v : Fin R) : embed v (SparseStairs.last k) = none := by
  simp [embed,SparseStairs.last]
lemma local_name (v : Fin R) (j : Local k) :
    embed v (j.castSucc : SparseStairs.Name k) = some (v,j) := by
  simp [embed,j.isLt]
lemma copy (v : Fin R) (i : Bool) (a : SparseStairs.Name k) :
    rank (v,i) (embed v a) = SparseStairs.key k i a := by
  unfold embed
  split
  · simp [rank,Fin.castSucc]
  next h =>
    have he : a = SparseStairs.last k := by
      apply Fin.ext
      have := a.isLt
      simp only [SparseStairs.last]
      omega
    simp [rank,he]
lemma seen (i : V R) : 0 < rank i (none : A k R) := SparseStairs.reported _ _ _
lemma seen_iff (i : V R) (v : Fin R) (j : Local k) :
    0 < rank i (some (v,j)) ↔ i.1 = v := by
  by_cases h : i.1 = v <;> simp [rank,h,SparseStairs.reported]
lemma distinct (i : V R) (a b : A k R) (ha : 0 < rank i a) (he : rank i a = rank i b) :
    a = b := by
  obtain ⟨v,i⟩ := i
  have hem (x : A k R) (h : 0 < rank (v,i) x) : ∃ a, embed v a = x := by
    rcases x with _ | ⟨u,j⟩
    · exact ⟨_,final k v⟩
    have h' : v = u := (seen_iff _ _ _).mp h
    subst u
    exact ⟨_,local_name v j⟩
  obtain ⟨a,rfl⟩ := hem a ha
  obtain ⟨b,rfl⟩ := hem b (he ▸ ha)
  rw [copy,copy] at he
  exact congrArg (embed v) (SparseStairs.distinct _ _ he)

lemma wt0 (hk : 0 < k) (i : V R) : 0 ≤ wt k i := by
  have := cpos hk
  simp only [wt,SparseStairs.w]; split <;> positivity
lemma total (k R : ℕ) : ∑ i : V R, wt k i = W k R := by
  rw [Fintype.sum_prod_type]
  simp [wt,SparseStairs.w,W]; ring

lemma w0mass (hk : 0 < k) (R) : 0 ≤ W k R := by
  rw [← total]; exact sum_nonneg fun _ _ => wt0 hk _

abbrev B (hk : 0 < k) (R : ℕ) : Block where
  A := A k R
  V := V R
  key := rank
  w := wt k
  p _ := 0
  u a := if a = none then 1 else 0
  x s _ := if s = none then W k R else 0
  I _ s := if s = none then W k R else 0
  w0 := wt0 hk
  p0 _ := le_rfl
  u0 := by intro a; split <;> norm_num
  x0 := by intro s a; split <;> [exact w0mass hk R;exact le_rfl]
  I0 := by intro i s; split <;> [exact w0mass hk R;exact le_rfl]
  cover := by
    intro i
    rw [Fintype.sum_option]
    simp [seen]
  col := by
    intro a
    simp only [sum_const_zero,zero_add,sum_ite_eq',mem_univ,↓reduceIte]
    rw [← total]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (wt0 hk i) (by split <;> norm_num)
  ref := by intro i s a _; simp
  front := by intro i s a _ _; exact le_rfl
  order := by
    intro i s a b _ _
    rw [sub_self]
    split <;> [exact w0mass hk R;exact le_rfl]

lemma cost (hk : 0 < k) (R) : (B hk R).T = 1 := by simp [B,Block.T]
lemma mass (hk : 0 < k) (R) : (B hk R).W = W k R := total k R
lemma private_t (hk : 0 < k) (v : Fin R) (a : Local k) :
    SparseCone.t (B hk R) (SparseCone.original (B hk R)) (some (v,a)) = 3 * c k := by
  change (∑ i : V R, wt k i * if 0 < rank i (some (v,a)) then (1:ℝ) else 0) = _
  rw [Fintype.sum_prod_type]
  simp [seen_iff,wt,SparseStairs.w]
  ring
lemma common_t (hk : 0 < k) (R) :
    SparseCone.t (B hk R) (SparseCone.original (B hk R)) none = W k R := by
  change (∑ i : V R, wt k i * if 0 < rank i (none:A k R) then (1:ℝ) else 0) = _
  simp only [seen,↓reduceIte,mul_one,total]

def group (g : A k R → ℝ) (v : Fin R) := ∑ j : Local k, g (some (v,j))
def score (hk : 0 < k) (g : A k R → ℝ) :=
  dot g (SparseCone.t (B hk R) (SparseCone.original (B hk R)))

lemma gamma (g : A k R → ℝ) : ∑ a, g a = g none + ∑ v, group g v := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]; rfl
lemma score_eq (hk : 0 < k) (g : A k R → ℝ) :
    score hk g = W k R * (∑ a, g a) - (W k R - 3 * c k) * (∑ v, group g v) := by
  rw [gamma]
  change (∑ a : A k R, g a * SparseCone.t (B hk R) _ a) = _
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [common_t,private_t,← sum_mul,group]
  ring

variable {hk : 0 < k} {X : A k R → ℝ} {I : V R → ℝ} {d : ℝ}
lemma restrict (v : Fin R) (s : SparseStairs.Name k) (h : Row (B hk R) true (embed v s) d X I) :
    Row (SparseStairs.B k (cpos hk).le) true s d (fun j => X (embed v j)) (fun i => I (v,i)) := by
  refine ⟨h.d0,fun j => h.x0 _,fun i => h.i0 _,?_,?_⟩
  · intro i a ha
    have h' : 0 < rank (v,i) (embed v a) := by rw [copy]; exact ha
    have he := h.listed (v,i) (embed v a) h'
    change X _ ≤ I _ + if rank _ _ < rank _ _ then d else 0 at he
    rw [copy,copy] at he
    exact he
  intro _ i a b ha hb
  have h' : 0 < rank (v,i) (embed v a) := by rw [copy];exact ha
  exact h.relay rfl _ _ _ h' (show rank (v,i) (embed v b) ≤ rank (v,i) (embed v a) by
    rw [copy,copy];exact hb)

lemma bounds (v : Fin R) (s : SparseStairs.Name k) (h : Row (B hk R) true (embed v s) d X I) :
    X (some (v,0)) ≤ I (v,true) ∧ X none ≤ I (v,false) + d ∧ X none ≤ I (v,true) + d ∧
    X none ≤ ((k: ℝ) + 1) * I (v,false) + k * I (v,true) := by
  have hr := restrict v s h
  have hz := hr.listed true 0 (SparseStairs.reported _ _ _)
  have he : ¬ SparseStairs.key k true 0 < SparseStairs.key k true s := by
    simp [SparseStairs.key,SparseStairs.order]
  change X _ ≤ I _ + if SparseStairs.key k true 0 < SparseStairs.key k true s then d else 0 at hz
  have hl : X (embed v (SparseStairs.last k)) ≤ ((k:ℝ)+1)*I (v,false)+k*I (v,true) :=
    SparseStairs.step hr k le_rfl
  exact ⟨by simpa [zero,he] using hz,by simpa [final] using SparseStairs.final hr false,
    by simpa [final] using SparseStairs.final hr true,by simpa [final] using hl⟩

end TopKVoting.StairReports
