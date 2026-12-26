module

public import LeanSmallProblems.FairMarginGlue

/-! Any person who can occupy a large position has an explicit
obstruction to claiming the whole layer of somebody else's large
package, even at unrelated maximum profiles. -/
@[expose] public section
namespace FairMany.Margin
open Set Growing Front Raise Scale Ceiling

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {F X Y : I → Set G} {i j : I} {S T D : Set I} {h k r : ℕ}
  {A B : Set G}

/-- The positions and allocations can vary with the person. -/
def possible (u : I → Set G → R) (F : I → Set G) (k r h : ℕ) :=
  {j | ∃ T X, Camp u F h T X ∧ (X j).ncard = k + r + 1}

def demands (u : I → Set G → R) (F : I → Set G) (r : ℕ) (j : I) (B : Set G) :=
  {A | A ⊆ B ∧ A.ncard = r + 1 ∧ u j (F j) < u j A}

structure Blocker (u : I → Set G → R) (F : I → Set G) (r : ℕ)
    (j : I) (B P : Set G) : Prop where
  sub : P ⊆ B
  hit : ∀ A ∈ demands u F r j B, (A ∩ P).Nonempty

variable [Finite I] [Finite G]

lemma bar (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h T X) (y : Camp u F h S Y) (d : Cut X Y i j D)
    (c : (X j).ncard = k + r + 1) (e : (Y i).ncard = k + r + 1)
    (m : Nat.card G < Nat.card I * r + h + 2 * k)
    (s : Disjoint A (Items X D)) (o : ∀ q, q ∉ D → q ≠ j → Disjoint A (Y q))
    (v : u j (F j) ≤ u j A) (g : units u F j A ≤ r) : False := by
  obtain ⟨W,w,l,b,t⟩ := d.glue x.feasible y.feasible s o
  have p : Meets u F W := by
    intro q
    by_cases h : q = i
    · rw [h,l]; exact x.pay i
    by_cases n : q = j
    · rw [n,b]; exact v
    rcases t q h n with r|r
    · rw [r]; exact x.pay q
    rw [r]; exact y.pay q
  have n : i ≠ j := fun p ↦ d.outside (p ▸ d.inside)
  exact prohibit a z hu x y n c e m w p l (by rwa [b]) t

theorem hits (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h T X) (y : Camp u F h S Y) (d : Cut X Y i j D)
    (c : (X j).ncard = k + r + 1) (e : (Y i).ncard = k + r + 1)
    (m : Nat.card G < Nat.card I * r + h + 2 * k) :
    Blocker u F r j (Y i) (Y i ∩ Items X D) := by
  refine ⟨inter_subset_left,?_⟩
  rintro A ⟨p,v,t⟩
  by_contra n
  apply bar a z hu x y d c e m (A := A) _ _ t.le (cheap t v).le
  · exact disjoint_left.mpr fun l g b ↦ n ⟨l,g,p g,b⟩
  intro q b _
  exact disjoint_left.mpr fun l g r ↦ b (y.feasible (p g) r ▸ d.inside)

theorem touch_price (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h T X) (y : Camp u F h S Y) (d : Cut X Y i j D)
    (c : (X j).ncard = k + r + 1) (e : (Y i).ncard = k + r + 1)
    (m : Nat.card G < Nat.card I * r + h + 2 * k) (s : units u F j (Y j) ≤ r) :
    (Y j ∩ Items X D).Nonempty := by
  by_contra n
  exact bar a z hu x y d c e m (A := Y j) (disjoint_left.mpr fun l g b ↦ n ⟨l,g,b⟩)
    (fun q _ v ↦ disjoint_left.mpr fun _ g l ↦ v (y.feasible l g)) (y.pay _)
    s

omit [Finite I] [Finite G] in
lemma budget (a : Window u k r F) (p : 0 < h)
    (m : Nat.card G ≤ Nat.card I + 2 * k) :
    Nat.card G < Nat.card I * r + h + 2 * k := by
  have := Nat.mul_le_mul_left (Nat.card I) a.pos
  rw [Nat.mul_one] at this
  omega

theorem block (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (y : Camp u F h S Y) (e : (Y i).ncard = k + r + 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (l : j ∈ possible u F k r h) (n : i ≠ j) :
    ∃ P, Blocker u F r j (Y i) P ∧ P.ncard + r + Nat.card I + k ≤ Nat.card G + 1 := by
  obtain ⟨T,X,x,c⟩ := l
  have p := (ncard_pos (s := T) (by toFinite_tac)).mpr ⟨j,x.big hu a c⟩
  rw [x.size] at p
  obtain ⟨D,d⟩ := cut x.feasible y.feasible n
  refine ⟨_,hits a z hu x y d c e (budget a p m),?_⟩
  have q := d.size (δ := 0) x.feasible (fun l ↦ (ncard_pos (by toFinite_tac)).mp
    (a.pos.trans_le (a.paid hu x.pay l))) (by
      have := d.weight
      have := ncard_le_ncard (show (Items X D \ Y i) \ Y j ⊆ Items X D \ Y i from sdiff_subset)
      omega)
  omega


theorem tight_price (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (y : Camp u F h S Y) (e : (Y i).ncard = k + r + 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (l : j ∈ possible u F k r h)
    (n : i ≠ j) (s : units u F j (Y j) ≤ r) :
    ∃ P, Blocker u F r j (Y i) P ∧ P.ncard + r + Nat.card I + k ≤ Nat.card G := by
  obtain ⟨T,X,x,c⟩ := l
  have p := (ncard_pos (s := T) (by toFinite_tac)).mpr ⟨j,x.big hu a c⟩
  rw [x.size] at p
  obtain ⟨D,d⟩ := cut x.feasible y.feasible n
  refine ⟨_,hits a z hu x y d c e (budget a p m),?_⟩
  obtain ⟨u',v,w⟩ := touch_price a z hu x y d c e (budget a p m) s
  have q : ((Items X D \ Y i) \ Y j).ncard < (Items X D \ Y i).ncard :=
    ncard_lt_ncard ⟨sdiff_subset,fun g ↦
      (g (a := u') ⟨w,fun z ↦ n (y.feasible z v)⟩).2 v⟩
  have t := d.size (δ := 1) x.feasible (fun l ↦ (ncard_pos (by toFinite_tac)).mp
    (a.pos.trans_le (a.paid hu x.pay l))) (by have := d.weight; omega)
  omega

theorem touch (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (x : Camp u F h T X) (y : Camp u F h S Y) (d : Cut X Y i j D)
    (c : (X j).ncard = k + r + 1) (e : (Y i).ncard = k + r + 1)
    (m : Nat.card G < Nat.card I * r + h + 2 * k) (s : (Y j).ncard = r) :
    (Y j ∩ Items X D).Nonempty :=
  touch_price a z hu x y d c e m (units_le.trans s.le)

theorem tight_block (a : Window u k r F) (z : Limit u F h) (hu : ∀ i, StrictMono (u i))
    (y : Camp u F h S Y) (e : (Y i).ncard = k + r + 1)
    (m : Nat.card G ≤ Nat.card I + 2 * k) (l : j ∈ possible u F k r h)
    (s : (Y j).ncard = r) :
    ∃ P, Blocker u F r j (Y i) P ∧ P.ncard + r + Nat.card I + k ≤ Nat.card G :=
  tight_price a z hu y e m l (by rintro rfl; omega) (units_le.trans s.le)

end FairMany.Margin
