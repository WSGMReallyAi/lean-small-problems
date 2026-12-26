module

public import LeanSmallProblems.HomPolynomials.Lift
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Perm

/-!
# Narrow witnesses in arbitrary finite simple base graphs

Breadth-first levels are chosen separately in each component. A path from
a vertex to its root has at most one edge in each band. One failed edge
per possible root permutation gives a narrow witness of incompatibility.
-/
@[expose] public section

namespace HomBand
open Finset Equiv HomLift
variable {I E D : Type*} {a : E → Bool → I}

/-- A simple graph given by an arbitrary choice of orientation of each edge. -/
structure Simple (a : E → Bool → I) : Prop where
  diff : ∀ e, a e false ≠ a e true
  unique : ∀ e f, (∀ i, ∃ j, a e i = a f j) → e = f

def band (a : E → Bool → I) (h : I → ℕ) (e : E) :=
  min (h (a e false)) (h (a e true))

structure Levels (a : E → Bool → I) (n : ℕ) where
  h : I → ℕ
  root : I → I
  bound : ∀ i, h i < n
  zero : ∀ i, h i = 0 → root i = i
  near : ∀ e t, band a h e ≤ h (a e t) ∧ h (a e t) ≤ band a h e + 1
  same : ∀ e, root (a e false) = root (a e true)
  down : ∀ i, h i ≠ 0 → ∃ e t, a e t = i ∧ h (a e (!t)) + 1 = h i

open SimpleGraph in
theorem levels [Fintype I] (ha : Simple a) : Nonempty (Levels a (Fintype.card I)) := by
  classical
  let G : SimpleGraph I :=
    { Adj := fun i j => ∃ e t, a e t = i ∧ a e (!t) = j
      symm := ⟨by
        rintro i j ⟨e,t,rfl,rfl⟩
        exact ⟨e,!t,rfl,by simp⟩⟩
      loopless := ⟨by
        rintro i ⟨e,t,rfl,eq⟩
        cases t
        · exact ha.diff e eq.symm
        · exact ha.diff e eq⟩ }
  let root (i : I) :=
    Classical.choose (show ∃ j, G.connectedComponentMk j = G.connectedComponentMk i from ⟨i,rfl⟩)
  have reach (i : I) : G.Reachable i (root i) :=
    ConnectedComponent.eq.mp (Classical.choose_spec
      (show ∃ j, G.connectedComponentMk j = G.connectedComponentMk i from ⟨i,rfl⟩)).symm
  have same (i j : I) (h : G.Adj i j) : root i = root j := by
    unfold root
    congr 1
    rw [ConnectedComponent.sound h.reachable]
  have edge (e : E) : G.Adj (a e false) (a e true) := ⟨e,false,rfl,rfl⟩
  refine ⟨fun i => G.dist i (root i),root,?_,?_,?_,fun e => same _ _ (edge e),?_⟩
  · intro i
    obtain ⟨p,ip,lp⟩ := (reach i).exists_path_of_dist
    rw [← lp]
    exact ip.length_lt
  · intro i hi
    exact ((reach i).dist_eq_zero_iff.mp hi).symm
  · intro e t
    have d := (edge e).diff_dist_adj (u := root (a e true))
    rw [SimpleGraph.dist_comm (u := root (a e true)) (v := a e false),
      SimpleGraph.dist_comm (u := root (a e true)) (v := a e true)] at d
    cases t <;> simp only [band,same _ _ (edge e)] <;> omega
  · intro i ne
    obtain ⟨w,hw⟩ := (reach i).exists_walk_length_eq_dist
    have tri0 (j : I) (h : G.Adj i j) := h.reachable.dist_triangle_left (root i)
    generalize hz : root i = z at w hw
    cases w with
    | nil => exact False.elim (ne (by rw [hz]; exact hw.symm))
    | @cons _ j _ h w =>
      have eq := same _ _ h
      have le := G.dist_le w
      have tri := tri0 j h
      rw [hz] at tri
      rw [dist_eq_one_iff_adj.mpr h] at tri
      rw [Walk.length_cons] at hw
      obtain ⟨e,t,he,hj⟩ := h
      exact ⟨e,t,he,by rw [hj,← eq,hz]; omega⟩

variable {n : ℕ}

def Thin (L : Levels a n) (S : Finset E) (w : ℕ) : Prop :=
  ∀ l, (S.filter fun e => band a L.h e = l).card ≤ w

theorem union [DecidableEq E] (L : Levels a n) {S T : Finset E} {w z : ℕ}
    (hs : Thin L S w) (ht : Thin L T z) : Thin L (S ∪ T) (w + z) := by
  intro l
  rw [filter_union]
  exact (card_union_le _ _).trans (Nat.add_le_add (hs l) (ht l))

theorem many [DecidableEq E] {X : Type*} (L : Levels a n) (t : Finset X)
    (f : X → Finset E) (w : ℕ) (h : ∀ x ∈ t, Thin L (f x) w) :
    Thin L (t.biUnion f) (t.card * w) := by
  intro l
  rw [filter_biUnion]
  exact card_biUnion_le.trans (by simpa using sum_le_sum (fun x hx => h x hx l))

def Fits (a : E → Bool → I) (p q : E → Perm D) (u : I → Perm D) (e : E) : Prop :=
  ∀ t, q e (u (a e false) t) = u (a e true) (p e t)

def moveAlong (p q : E → Perm D) (e : E) (t : Bool) (g : Perm D) : Perm D :=
  if t then q e * g * (p e)⁻¹ else (q e)⁻¹ * g * p e

theorem moveEq {p q : E → Perm D} {u : I → Perm D} {e : E}
    (h : Fits a p q u e) (t : Bool) :
    u (a e t) = moveAlong p q e t (u (a e (!t))) := by
  ext x
  cases t
  · simpa [moveAlong] using congrArg (q e).symm (h x)
  · simpa [moveAlong] using (h ((p e).symm x)).symm

theorem route (L : Levels a n) (p q : E → Perm D) (i : I) :
    ∃ (S : Finset E) (f : Perm D → Perm D), Thin L S 1 ∧
      (∀ e ∈ S, band a L.h e < L.h i) ∧
      ∀ u, (∀ e ∈ S, Fits a p q u e) → u i = f (u (L.root i)) := by
  classical
  by_cases z : L.h i = 0
  · exact ⟨∅,id,by intro; simp,by simp,by simp [L.zero i z]⟩
  obtain ⟨e,t,rfl,h⟩ := L.down i z
  have lt : L.h (a e (!t)) < L.h (a e t) := by omega
  obtain ⟨S,f,hs,low,det⟩ := route L p q (a e (!t))
  have be : band a L.h e = L.h (a e (!t)) := by
    have b := L.near e t
    have d := L.near e (!t)
    omega
  refine ⟨insert e S,moveAlong p q e t ∘ f,?_,?_,?_⟩
  · intro l
    rw [filter_insert]
    split
    next hl =>
      have eq : (S.filter fun j => band a L.h j = l) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have ⟨h1,h2⟩ := mem_filter.mp hj
        have := low j h1
        omega
      simp [eq]
    · exact hs l
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · omega
    · exact (low j hj).trans lt
  · intro u hu
    have same : L.root (a e (!t)) = L.root (a e t) := by
      cases t <;> simp [L.same e]
    rw [moveEq (hu e (mem_insert_self _ _)) t,
      det u (fun j hj => hu j (mem_insert_of_mem hj)),same]
    rfl
termination_by L.h i

variable [Fintype E] [Fintype D] [DecidableEq D]

open Classical in
/-- If every thin restriction can be matched then the full covers can be
matched. For each possible root value, a single failing edge and the two
paths leading to its endpoints suffice. -/
theorem global (L : Levels a n) (p q : E → Perm D)
    (localFits : ∀ S, Thin L S (Fintype.card (Perm D) * 3) → Matches a S p q) :
    Matches a univ p q := by
  choose S f hs _ determine using route L p q
  let g := fun (t : Perm D) (i : I) => f i t
  have ok : ∀ r : I, ∃ t, ∀ e, L.root (a e false) = r → Fits a p q (g t) e := by
    intro r
    by_contra! bad
    choose e he no using bad
    let test := fun t => S (a (e t) false) ∪ S (a (e t) true) ∪ {e t}
    have thin : ∀ t, Thin L (test t) 3 := by
      intro t
      exact union L (union L (hs _) (hs _))
        (show Thin L {e t} 1 from fun l => (card_filter_le _ _).trans (by simp))
    obtain ⟨u,hu⟩ := localFits (univ.biUnion test)
      (many L univ test 3 (fun t _ => thin t))
    let x := u r
    have pos : ∀ j ∈ test x, Fits a p q u j :=
      fun j hj => hu j (mem_biUnion.mpr ⟨x,mem_univ _,hj⟩)
    have hl := determine (a (e x) false) u
      (fun j hj => pos j (mem_union_left _ (mem_union_left _ hj)))
    have hr := determine (a (e x) true) u
      (fun j hj => pos j (mem_union_left _ (mem_union_right _ hj)))
    rw [he x] at hl
    rw [← L.same,he x] at hr
    apply no x
    have step := pos (e x) (mem_union_right _ (mem_singleton_self _))
    unfold Fits at step
    rw [hl,hr] at step
    exact step
  choose t good using ok
  refine ⟨fun i => g (t (L.root i)) i,fun e _ => ?_⟩
  dsimp only
  rw [← L.same]
  exact good _ e rfl

section Packing
omit [Fintype E]
variable {w B : ℕ} (L : Levels a n) (S : Finset E)

/-- Number the members of each finite set separately. Values outside the
relevant set can be arbitrary. -/
theorem positions {X : Type*} (s : ℕ → Finset X) (cap : ∀ i, (s i).card ≤ w)
    (pos : 0 < w) :
    ∃ num : ℕ → X → Fin w, ∀ i, Set.InjOn (num i) (s i) := by
  classical
  have ex (i : ℕ) : Nonempty (↥(s i) ↪ Fin w) :=
    Function.Embedding.nonempty_of_card_le (by simpa using cap i)
  let f := fun i => Classical.choice (ex i)
  refine ⟨fun i x => if h : x ∈ s i then f i ⟨x,h⟩ else ⟨0,pos⟩,?_⟩
  intro i x hx y hy eq
  simp only [dite_eq_left (show x ∈ s i from hx), dite_eq_left (show y ∈ s i from hy)] at eq
  exact congrArg Subtype.val ((f i).injective eq)

def edges (l : ℕ) := S.filter fun e => band a L.h e = l

open Classical in
noncomputable def points (l : ℕ) :=
  (((edges L S l) ∪ (edges L S (l-1))) ×ˢ (univ : Finset Bool)).image
    (fun z => a z.1 z.2)

theorem inside (e : E) (he : e ∈ S) (t : Bool) :
    a e t ∈ points L S (L.h (a e t)) := by
  classical
  apply mem_image.mpr
  refine ⟨(e,t),mem_product.mpr ⟨?_,mem_univ _⟩,rfl⟩
  have := L.near e t
  simp only [mem_union,edges,mem_filter,he,true_and]
  omega

theorem pointCount (thin : Thin L S w) (l : ℕ) : (points L S l).card ≤ 4 * w := by
  classical
  unfold points
  apply card_image_le.trans
  rw [card_product,card_univ,Fintype.card_bool]
  have sub := (card_union_le (edges L S l) (edges L S (l-1))).trans
    (Nat.add_le_add (thin l) (thin (l-1)))
  omega

theorem sameLevel {x y i j : ℕ} (pos : 0 < B)
    (li : i ≤ x) (ui : x ≤ i + 1) (lj : j ≤ y) (uj : y ≤ j + 1)
    (div : i / B = j / B) (mod : x % (B + 1) = y % (B + 1)) : x = y := by
  have lo := Nat.div_mul_le_self i B
  have lo' := Nat.div_mul_le_self j B
  have hi := Nat.lt_mul_div_succ i pos
  have hi' := Nat.lt_mul_div_succ j pos
  rw [div,Nat.mul_comm] at lo
  rw [Nat.mul_comm] at lo'
  rw [div,Nat.mul_add,Nat.mul_one] at hi
  rw [Nat.mul_add,Nat.mul_one] at hi'
  apply Nat.ModEq.eq_of_abs_lt (m := B + 1) mod
  rw [abs_lt]
  omega

abbrev Rows (B w : ℕ) := Fin (B + 1) × Fin (4 * w)
abbrev Cols (n B w : ℕ) := Fin (n / B + 1) × Fin 3 × Fin w

/-- Recycle the row names across blocks and the column names inside
blocks. Bands congruent modulo three cannot have a cross-edge. -/
theorem pack (ha : Simple a) (thin : Thin L S w) (pos : 0 < B) (pw : 0 < w) :
    ∃ P : Pack a (Rows B w) (Cols n B w), P.take = S := by
  classical
  obtain ⟨r,hr⟩ := positions (points L S) (pointCount L S thin) (by omega)
  obtain ⟨c,hc⟩ := positions (edges L S) thin pw
  let m := band a L.h
  have small (e : E) : m e ≤ n := le_trans (min_le_left _ _) (L.bound _).le
  let row : I → Rows B w := fun i =>
    (⟨L.h i % (B + 1),Nat.mod_lt _ (by omega)⟩,r (L.h i) i)
  let col : E → Cols n B w := fun e =>
    (⟨m e / B,Nat.lt_succ_of_le (Nat.div_le_div_right (small e))⟩,
     ⟨m e % 3,Nat.mod_lt _ (by decide)⟩,c (m e) e)
  have distinct (e f : E) (he : e ∈ S) (hf : f ∈ S) (ce : col e = col f)
      (u : m e ≤ m f + 2) (v : m f ≤ m e + 2) : e = f := by
    have cong : m e ≡ m f [MOD 3] := congrArg (fun z : Cols n B w => z.2.1.val) ce
    have eq : m e = m f := cong.eq_of_abs_lt (by rw [abs_lt]; omega)
    have num : c (m e) e = c (m f) f := congrArg (fun z => z.2.2) ce
    rw [eq] at num
    exact hc (m f) (mem_filter.mpr ⟨he,eq⟩) (mem_filter.mpr ⟨hf,rfl⟩) num
  refine ⟨⟨S,row,col,?_,?_⟩,rfl⟩
  · intro e he f hf i j ce re
    obtain ⟨l,u⟩ := L.near e i
    obtain ⟨l',u'⟩ := L.near f j
    have eq := sameLevel pos l u l' u' (congrArg (fun z => z.1.val) ce)
      (congrArg (fun z => z.1.val) re)
    have ef := distinct e f he hf ce (by unfold m; omega) (by unfold m; omega)
    have nums : r (L.h (a e i)) (a e i) = r (L.h (a f j)) (a f j) := congrArg Prod.snd re
    have mem := inside L S e he i
    rw [eq] at nums mem
    have vert := hr _ mem (inside L S f hf j) nums
    subst f
    refine ⟨rfl,?_⟩
    cases i <;> cases j <;>
      first | rfl | exact (ha.diff e vert).elim | exact (ha.diff e vert.symm).elim
  · intro e z he
    obtain ⟨f,hf,cf,i,ei⟩ := he false
    obtain ⟨g,hg,cg,j,ej⟩ := he true
    have e1 := L.near e false
    have e2 := L.near e true
    rw [ei] at e1
    rw [ej] at e2
    have f1 := L.near f i
    have g1 := L.near g j
    have fg := distinct f g hf hg (cf.trans cg.symm) (by unfold m; omega) (by unfold m; omega)
    subst g
    have ef := ha.unique e f (by
      rintro (_|_)
      · exact ⟨i,ei⟩
      · exact ⟨j,ej⟩)
    exact ef.symm ▸ (show f ∈ S ∧ col f = z from ⟨hf,cf⟩)

end Packing
section Main
omit [Fintype E] [Fintype D] [DecidableEq D]
variable {S T : Finset E} {p q r : E → Perm D}

theorem identical (p : E → Perm D) (a : E → Bool → I) (S : Finset E) :
    Matches a S p p := ⟨fun _ => 1,fun _ _ _ => rfl⟩

theorem inverse (h : Matches a S p q) : Matches a S q p := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => (u i).symm,fun e he t => ?_⟩
  simpa using (congrArg (u (a e true)).symm
    (hu e he ((u (a e false)).symm t))).symm

theorem chain (h : Matches a S p q) (g : Matches a S q r) : Matches a S p r := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := g
  refine ⟨fun i => u i |>.trans (v i),fun e he t => ?_⟩
  simp only [Equiv.trans_apply,hv e he,hu e he]

theorem shrink (h : Matches a S p q) (sub : T ⊆ S) : Matches a T p q := by
  obtain ⟨u,hu⟩ := h
  exact ⟨u,fun e he => hu e (sub he)⟩

end Main

variable {U K : Type*} [Fintype I] [Field K] [CharZero K]

/-- Uniform budget for the number of edges to read between successive levels. -/
def width (D : Type*) [Fintype D] [DecidableEq D] (t : ℕ) :=
  (t + 1) * (Fintype.card (Perm D) * 3)

abbrev Table (I D : Type*) [Fintype I] [Fintype D] [DecidableEq D] (B t : ℕ) :=
  (Rows B (width D t) × D) × Option (Cols (Fintype.card I) B (width D t) × D) → ℕ

/-- Arbitrary finite simple bases, all component and cycle lengths, arbitrary
sheet permutations, arbitrary signed coefficients. The output is a single
rectangular exponent table with nonzero total coefficient. -/
theorem covers (ha : Simple a) (b : Tags I)
    (s : Finset U) (ne : s.Nonempty)
    (lift : U → E → Perm D) (c : U → K) (nz : ∀ i ∈ s, c i ≠ 0)
    (diff : ∀ i ∈ s, ∀ j ∈ s, Matches a univ (lift i) (lift j) → i = j)
    (B t : ℕ) (pos : 0 < B) (size : s.card < 2 ^ (t + 1)) :
    ∃ M : Table I D B t, ∑ i ∈ s, c i * (coeff a b (lift i) M : K) ≠ 0 := by
  classical
  obtain ⟨L⟩ := levels ha
  let k := Fintype.card (Perm D) * 3
  let J := {S : Finset E // Thin L S k}
  let word := fun i (A : J) => {p | Matches a A.val p (lift i)}
  have ih : Set.InjOn word s := by
    intro i hi j hj eq
    apply diff i hi j hj
    apply global L
    intro S small
    have m : lift i ∈ word i ⟨S,small⟩ := identical _ _ _
    rw [eq] at m
    exact m
  apply separate b s ne lift c nz word ih
  intro i hi Q small
  have hq : Q.card ≤ t := by
    by_contra! bad
    exact (not_le.mpr size) ((Nat.pow_le_pow_right (by decide : 0 < 2) bad).trans small)
  let S := Q.biUnion Subtype.val
  have thin : Thin L S (width D t) := by
    intro l
    exact (many L Q Subtype.val k (fun z _ => z.property) l).trans
      (Nat.mul_le_mul_right k (by omega : Q.card ≤ t + 1))
  have wpos : 0 < width D t := by
    unfold width
    exact Nat.mul_pos (by omega) (Nat.mul_pos Fintype.card_pos (by decide))
  obtain ⟨P,hP⟩ := pack L S ha thin pos wpos
  refine ⟨P,fun j _ matched A hA => ?_⟩
  rw [hP] at matched
  have sub : A.val ⊆ S := subset_biUnion_of_mem Subtype.val hA
  have h := shrink matched sub
  exact Set.ext fun p => ⟨fun hp => chain hp (inverse h),fun hp => chain hp h⟩

end HomBand
