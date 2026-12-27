module

public import LeanSmallProblems.TopKVoting.SparseUnit

/-! # Two opposite adjacent swaps force an arbitrarily high price

Voter false orders 1,0,3,2,... and voter true orders 0,2,1,4,3,...
All names are present. A unit of demand is concentrated at the last
odd name. The order comparisons link every other step of one path.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseStairs
open SparseBlock SparseHeights SparseBatch SparseOffers SparseFine SparseCoalitions

abbrev Name (k : ℕ) := Fin (2*k + 2)
def last (k : ℕ) : Name k := ⟨2*k+1,by omega⟩
def price (k : ℕ) : Name k → ℕ := fun a => (a.val+1)/2
def pay (i : Bool) : ℕ := if i then 0 else 1
def order (i : Bool) (x : ℕ) : ℕ :=
  if i then if x%2 = 0 then x-1 else x+1
  else if x%2 = 0 then x+1 else x-1
def key (k : ℕ) (i : Bool) (a : Name k) := (2*k+3) - order i a.val

lemma reported (k : ℕ) (i : Bool) (a : Name k) : 0 < key k i a := by
  unfold key order
  have ha := a.isLt
  cases i <;> simp <;> split <;> omega

lemma distinct (k : ℕ) (i : Bool) : Function.Injective (key k i) := by
  intro a b he
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  cases i <;> simp only [key,order,Bool.false_eq_true,↓reduceIte] at he <;>
    split_ifs at he <;> omega

def w (c : ℝ) (i : Bool) := if i then 2*c else c
def g (k : ℕ) (c : ℝ) (a : Name k) := if a = last k then c else 0

lemma mass (c : ℝ) : ∑ i, w c i = 3*c := by simp [w]; ring
lemma demand (k : ℕ) (c : ℝ) : ∑ a, g k c a = c := by simp [g]

variable {c : ℝ}
abbrev B (k : ℕ) (hc : 0 ≤ c) : Block where
  A := Name k
  V := Bool
  key := key k
  w := w c
  p _ := 0
  u a := if a = last k then 1 else 0
  x s _ := g k (3*c) s
  I _ s := g k (3*c) s
  w0 := by intro i; cases i <;> simp [w] <;> linarith
  p0 _ := le_rfl
  u0 := by intro a; split <;> norm_num
  x0 := by intro s a; unfold g; split <;> linarith
  I0 := by intro i s; unfold g; split <;> linarith
  cover := by intro i; simp [reported]
  col := by intro a; simp [reported,w,demand]; linarith
  ref := by intro i s a _; simp
  front := by intro i s a _ _; exact le_rfl
  order := by intro i s a b _ _; rw [sub_self]; unfold g; split <;> linarith

variable {k : ℕ} {hc : 0 ≤ c} {s : Name k} {d : ℝ} {X : Name k → ℝ} {I : Bool → ℝ}

lemma step (h : Row (B k hc) true s d X I) (l : ℕ) (hl : l ≤ k) :
    X ⟨2*l+1,by omega⟩ ≤ ((l:ℝ)+1)*I false + l*I true := by
  induction l with
  | zero =>
    have he := h.listed false (⟨1,by omega⟩ : Name k) (reported _ _ _)
    have hq : ¬ key k false ⟨1,by omega⟩ < key k false s := by
      simp [key,order]
    change _ ≤ _ + (if key k false ⟨1,by omega⟩ < key k false s then d else 0) at he
    rw [ite_eq_right hq] at he; simpa using he
  | succ l ih =>
    let a : Name k := ⟨2*(l+1)+1,by omega⟩
    let b : Name k := ⟨2*(l+1),by omega⟩
    let t : Name k := ⟨2*l+1,by omega⟩
    have h1 : key k false b ≤ key k false a := by
      simp only [a,b,key,order,Bool.false_eq_true,↓reduceIte]; split_ifs <;> omega
    have h2 : key k true t ≤ key k true b := by
      simp only [t,b,key,order,↓reduceIte]; split_ifs <;> omega
    have h3 : X t ≤ ((l:ℝ)+1)*I false + l*I true := ih (by omega)
    change X a ≤ _
    push_cast
    linarith only [h3,h.relay rfl false a b (reported _ _ _) h1,
      h.relay rfl true b t (reported _ _ _) h2]

lemma final (h : Row (B k hc) true s d X I) (i : Bool) :
    X (last k) ≤ I i + d := by
  have he := h.listed i (last k) (reported _ _ _)
  exact he.trans (add_le_add le_rfl (by split <;> [exact le_rfl;exact h.d0]))

lemma realizes (k : ℕ) (hc : 0 ≤ c) :
    Row (B k hc) true (0:Name k) ((k:ℝ)+1) (fun a => price k a) (fun i => pay i) := by
  refine ⟨by positivity,fun a => by positivity,fun i => by positivity,?_,?_⟩
  · change ∀ i a, 0 < key k i a → (price k a : ℝ) ≤ pay i +
      if key k i a < key k i 0 then (k:ℝ)+1 else 0
    intro i a _
    have ha := a.isLt
    cases i <;> simp only [pay,price,key,order,Fin.val_zero,Bool.false_eq_true,↓reduceIte] <;>
      split_ifs <;> norm_cast <;> omega
  change _ → ∀ i a b, 0 < key k i a → key k i b ≤ key k i a →
    (price k a : ℝ) ≤ pay i + (price k b : ℝ)
  intro _ i a b _ hb
  have ha := a.isLt
  have hbj := b.isLt
  cases i <;> simp only [pay,price,key,order,Bool.false_eq_true,↓reduceIte] at hb ⊢ <;>
    split_ifs at hb <;> norm_cast <;> omega

lemma score (k : ℕ) (c : ℝ) (X : Name k → ℝ) :
    dot (g k c) X = c*X (last k) := by simp [g,dot]
lemma cost (c : ℝ) (I : Bool → ℝ) :
    dot (w c) I = 2*c*I true + c*I false := by simp [w,dot]
lemma end_price (k : ℕ) : price k (last k) = k+1 := by unfold price last; dsimp; omega

end TopKVoting.SparseStairs
