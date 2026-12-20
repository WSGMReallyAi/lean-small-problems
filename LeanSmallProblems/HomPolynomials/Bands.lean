module
public import LeanSmallProblems.HomPolynomials.Layers
public import Mathlib.Algebra.Group.Subgroup.Defs

/-! # Canonical narrow cuts and comparisons with bounded memory

The flow certificate is stated for edge instances with signed unit flow.
The ordering tests concern finite arrays, independently of the implementation
by graph homomorphism polynomials in notes/hom-bands.md.
-/

@[expose] public section
namespace HomBands
open Finset
variable {V E I G H : Type*}

section Coset
variable [Group G] [Group H]

def Closed (s : Set G) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x * y⁻¹ * z ∈ s

/-- The set of orders for the new interface is the projection of an
intersection. Both the input set and the letter fibre can be cosets. -/
theorem projectOrders (s : Set G) (r : Set (G × H)) (hs : Closed s) (hr : Closed r) :
    Closed {v | ∃ u ∈ s, (u,v) ∈ r} := by
  rintro a ⟨x,hx,xa⟩ b ⟨y,hy,yb⟩ c ⟨z,hz,zc⟩
  exact ⟨_,hs _ hx _ hy _ hz,hr _ xa _ yb _ zc⟩

theorem asCoset (s : Set G) (cl : Closed s) (a : G) (ha : a ∈ s) :
    ∃ K : Subgroup G, ∀ x, x ∈ s ↔ a⁻¹ * x ∈ K := by
  let K : Subgroup G :=
    { carrier := {x | a * x ∈ s}
      one_mem' := by simpa
      mul_mem' := by
        intro x y hx hy
        change a * (x * y) ∈ s
        simpa only [mul_assoc,inv_mul_cancel_left] using cl (a * x) hx a ha (a * y) hy
      inv_mem' := by
        intro x hx
        change a * x⁻¹ ∈ s
        simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] using cl a ha (a * x) hx a ha }
  exact ⟨K,fun x => by change x ∈ s ↔ a * (a⁻¹ * x) ∈ s; rw [mul_inv_cancel_left]⟩

end Coset

section Bands
/-- Distance slack is readable from residues if the entire uncertainty
interval is shorter than the period. -/
theorem slack {x y L u P d : ℤ} (lo : L ≤ x + y) (hi : x + y ≤ L + 2 * u)
    (short : 2 * u < P) (d0 : 0 ≤ d) (du : d ≤ 2 * u)
    (cong : P ∣ (x + y - L) - d) : x + y - L = d :=
  HomLayers.unwrap cong (by omega) (by omega)

/-- In a potential transition band, the clipped distance to the right
end suffices for both the activation and terminal tests. -/
theorem clip {x y L u t : ℤ} (hu : 1 ≤ u) (hi : x + y ≤ L + 2 * u)
    (xl : t + 19 * u ≤ x) (xh : x ≤ t + 43 * u) :
    let d := x + y - L
    let r := x - t
    let c := min y (100 * u)
    (t + 60 * u ≤ L ↔ 60 * u ≤ r + c - d) ∧ (y ≤ L - (t + 40 * u) ↔ 40 * u ≤ r - d) := by
  dsimp
  omega

/-- If h is the first bag minimum above the midpoint, its predecessor
lies beyond the left ball and the new bag still precedes the right ball. -/
theorem middle {t u h prev : ℤ}
    (rise : h ≤ prev + u) (before : prev ≤ t + 30 * u) (after : t + 30 * u < h) :
    t + 20 * u < prev ∧ h + u < t + 40 * u := by omega

end Bands

section Cut
variable [DecidableEq V]

def delta (s : Finset V) (x y : V) : ℤ :=
  (if x ∈ s then 1 else 0) - (if y ∈ s then 1 else 0)

def load (e : Finset E) (p q : E → V) (f : E → ℤ) (s : Finset V) :=
  ∑ i ∈ e, delta s (p i) (q i) * f i

def capacity (e : Finset E) (p q : E → V) (s : Finset V) :=
  ∑ i ∈ e, |delta s (p i) (q i)|

def div (e : Finset E) (p q : E → V) (f : E → ℤ) (x : V) :=
  ∑ i ∈ e, delta {x} (p i) (q i) * f i

theorem flux (e : Finset E) (p q : E → V) (f : E → ℤ) (s : Finset V) :
    (∑ x ∈ s, div e p q f x) = load e p q f s := by
  unfold div load
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]
  simp [delta,sum_sub_distrib,eq_comm]

theorem sameLoad (e : Finset E) (p q : E → V) (f : E → ℤ) (s t : Finset V)
    (conserve : ∀ x, (x ∈ s ↔ x ∈ t) ∨ div e p q f x = 0) :
    load e p q f s = load e p q f t := by
  rw [← flux,← flux]
  have keep (u : Finset V) (h : ∀ x ∈ u, x ∉ s ∩ t → div e p q f x = 0)
      (sub : s ∩ t ⊆ u) : (∑ x ∈ s ∩ t, div e p q f x) = ∑ x ∈ u, div e p q f x :=
    sum_subset sub h
  have h₁ := keep s (fun x hx h => (conserve x).resolve_left fun eq =>
    h (mem_inter.mpr ⟨hx,eq.mp hx⟩)) inter_subset_left
  have h₂ := keep t (fun x hx h => (conserve x).resolve_left fun eq =>
    h (mem_inter.mpr ⟨eq.mpr hx,hx⟩)) inter_subset_right
  exact h₁.symm.trans h₂

def Saturated (s : Finset V) (x y : V) (v : ℤ) :=
  (x ∈ s → y ∉ s → v = 1) ∧ (y ∈ s → x ∉ s → v = -1)

theorem edgeBound (s : Finset V) (x y : V) (v : ℤ) (h : -1 ≤ v ∧ v ≤ 1) :
    delta s x y * v ≤ |delta s x y| ∧
    (delta s x y * v = |delta s x y| ↔ Saturated s x y v) := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;>
    simp [delta,Saturated,hx,hy,show |(1 : ℤ)| = 1 by decide] <;> omega

/-- A saturated cut minimizes capacity. Every equally small cut is also saturated. -/
theorem optimal (e : Finset E) (p q : E → V) (f : E → ℤ) (s t : Finset V)
    (unit : ∀ i ∈ e, -1 ≤ f i ∧ f i ≤ 1)
    (sat : ∀ i ∈ e, Saturated s (p i) (q i) (f i))
    (conserve : ∀ x, (x ∈ s ↔ x ∈ t) ∨ div e p q f x = 0) :
    capacity e p q s ≤ capacity e p q t ∧
    (capacity e p q s = capacity e p q t → ∀ i ∈ e, Saturated t (p i) (q i) (f i)) := by
  have eq : capacity e p q s = load e p q f t := by
    rw [← sameLoad e p q f s t conserve]
    exact sum_congr rfl fun i hi => ((edgeBound s _ _ _ (unit i hi)).2.mpr (sat i hi)).symm
  rw [eq]
  have h := fun i hi => (edgeBound t (p i) (q i) (f i) (unit i hi)).1
  exact ⟨sum_le_sum h,fun he i hi => (edgeBound t _ _ _ (unit i hi)).2.mp
    ((sum_eq_sum_iff_of_le h).mp he i hi)⟩

omit [DecidableEq V] in
/-- The predecessor part of the certificate forces inclusion in every
other minimum cut. A residual step cannot exit a saturated side. -/
theorem least (s t : Finset V) (rank : V → ℕ) (arc : V → V → Prop)
    (pred : ∀ x ∈ s, x ∈ t ∨ ∃ y ∈ s, rank y < rank x ∧ arc y x)
    (closed : ∀ y ∈ t, ∀ x, arc y x → x ∈ t) : s ⊆ t := by
  classical
  by_contra bad
  obtain ⟨x,hx,hmin⟩ := exists_min_image (s \ t) rank
    (sdiff_nonempty.mpr bad)
  obtain ⟨h,n⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,l,r⟩ := (pred x h).resolve_left n
  exact l.not_ge (hmin y (mem_sdiff.mpr ⟨hy,fun ht => n (closed y ht x r)⟩))

end Cut

/-- In a rooted forest, reaching the minimum possible number of roots
forces one tree per nonempty piece. -/
theorem oneTree (s : Finset I) (roots : I → ℕ)
    (one : ∀ i ∈ s, 1 ≤ roots i) (cost : ∑ i ∈ s, roots i = s.card) :
    ∀ i ∈ s, roots i = 1 :=
  HomRing.noSplit s roots one cost.le

/-- Two branches have disjoint ranges when the earlier child's interval
ends no later than the start of the later one. -/
theorem apart {a b c d x y : ℕ} (ordered : a + b ≤ c)
    (left : a ≤ x ∧ x < a + b) (right : c ≤ y ∧ y < c + d) :
    x < y := by omega

/-- Strict descent or equality of the node suffices for unique ranks
by induction up a common tree. -/
theorem uniqueRanks (rank depth : V → ℕ) (below : V → V → Prop)
    (root : V) (all : ∀ x, below root x)
    (next : ∀ v x y, below v x → below v y → rank x = rank y →
      x = y ∨ ∃ w, depth w < depth v ∧ below w x ∧ below w y) :
    Function.Injective rank := by
  intro x y eq
  have aux (n : ℕ) (v : V) (h : depth v ≤ n) (u : below v x) (w : below v y) : x = y := by
    induction n generalizing v with
    | zero =>
      rcases next v x y u w eq with he|⟨_,lt,_⟩
      · exact he
      · omega
    | succ n ih =>
      rcases next v x y u w eq with he|⟨a,lt,ha,hb⟩
      · exact he
      · exact ih a (by omega) ha hb
  exact aux _ root le_rfl (all x) (all y)

/-- Comparing two large codes without passing either code across an edge.
The three choices are left, tie and right. -/
def score (x y : ℕ) : Ordering → ℕ
  | .gt => 2 * x
  | .eq => x + y
  | .lt => 2 * y

def bonus (r : Ordering) : ℕ := if r = .eq then 1 else 0

theorem upper (x y : ℕ) (r : Ordering) :
    score x y r ≤ 2 * max x y := by
  cases r <;> simp [score]; omega

theorem sharp (x y : ℕ) :
    score x y (compare x y) = 2 * max x y := by
  rcases lt_trichotomy x y with h|h|h
  · rw [compare_lt_iff_lt.mpr h,score]; omega
  · subst y; simp [score]; omega
  · rw [compare_gt_iff_gt.mpr h,score]; omega

theorem tie (x y : ℕ) (r : Ordering) (fit : score x y r = 2 * max x y) :
    bonus r ≤ bonus (compare x y) ∧ (bonus r = bonus (compare x y) → r = compare x y) := by
  rcases lt_trichotomy x y with h|h|h
  · rw [compare_lt_iff_lt.mpr h]
    cases r <;> simp [score,bonus] at * <;> omega
  · subst y
    cases r <;> simp [bonus]
  · rw [compare_gt_iff_gt.mpr h]
    cases r <;> simp [score,bonus] at * <;> omega

/-- Global extraction at the two prescribed degrees forces every weak
comparison, even when individual certificates understate the score. -/
theorem rankTable (s : Finset I) (x y achieved : I → ℕ) (r : I → Ordering)
    (bound : ∀ i ∈ s, achieved i ≤ score (x i) (y i) (r i))
    (main : ∑ i ∈ s, achieved i = ∑ i ∈ s, 2 * max (x i) (y i))
    (ties : ∑ i ∈ s, bonus (r i) = ∑ i ∈ s, bonus (compare (x i) (y i))) :
    ∀ i ∈ s, r i = compare (x i) (y i) := by
  have full := (sum_eq_sum_iff_of_le (fun i hi => (bound i hi).trans (upper _ _ _))).mp main
  have hit (i) (hi : i ∈ s) := tie (x i) (y i) (r i)
    (le_antisymm (upper _ _ _) ((full i hi).symm.le.trans (bound i hi)))
  have eq := (sum_eq_sum_iff_of_le (fun i hi => (hit i hi).1)).mp ties
  exact fun i hi => (hit i hi).2 (eq i hi)

end HomBands
