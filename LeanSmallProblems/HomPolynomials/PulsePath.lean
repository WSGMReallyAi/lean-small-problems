module
public import LeanSmallProblems.HomPolynomials.PulseAlign
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Different predecessor paths for different tests
The recursion sums the images from all preceding classes. Each test
that survives this sum survives some single chain. -/
@[expose] public section
namespace HomPulse
open Finset

/-- Pin one class in each of a maximal collection of disjoint large closed
neighbourhoods. Every other large class is then within two steps of a pin. -/
theorem pin_dense {I : Type*} [Fintype I] (ball : I → Finset I)
    (self : ∀ i, i ∈ ball i) (D : ℕ) :
    ∃ S : Finset I, S.card * D ≤ Fintype.card I ∧
      ∀ i, D ≤ (ball i).card → ∃ j ∈ S, ∃ z ∈ ball i, z ∈ ball j := by
  classical
  let good (S : Finset I) := (∀ i ∈ S, D ≤ (ball i).card) ∧
    ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ ball i, z ∈ ball j → i = j
  obtain ⟨S,hS,hm⟩ := exists_max_image (univ.filter good) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good]⟩⟩
  obtain ⟨big,sep⟩ := (mem_filter.mp hS).2
  refine ⟨S,?_,?_⟩
  · have dis : (↑S : Set I).PairwiseDisjoint ball := by
      intro i hi j hj ne
      exact disjoint_left.mpr fun {z} hz hz' => ne (sep i hi j hj z hz hz')
    calc
      S.card * D = ∑ _i ∈ S, D := by simp
      _ ≤ ∑ i ∈ S, (ball i).card := sum_le_sum big
      _ = (S.biUnion ball).card := (card_biUnion dis).symm
      _ ≤ Fintype.card I := card_le_univ _
  · intro i hi
    by_contra! absent
    have out : i ∉ S := fun e => absent i e i (self i) (self i)
    have bigger : good (insert i S) := by
      constructor
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact hi
        · exact big j hj
      · intro j hj k hk z hz he
        rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hk with rfl|hks
        · rfl
        · exact (absent k hks z hz he).elim
        · exact (absent j hjs z he hz).elim
        · exact sep j hjs k hks z hz he
    have h := hm _ (mem_filter.mpr ⟨mem_univ _,bigger⟩)
    rw [card_insert_of_notMem out] at h
    exact (Nat.not_succ_le_self _) h

section Route
variable {I K : Type*} [AddCommMonoid K]
variable {X : I → Type*} [∀ i, AddCommMonoid (X i)]
variable (start : I → Prop) (pred : I → Finset I)
  (M : ∀ i j, X j →+ X i) (source : ∀ i, X i → Prop)

/-- A single chain on which a test pulls back to a live source test. -/
inductive Live : ∀ i, (X i →+ K) → Prop where
  | base (i) (g : X i →+ K) (hi : start i) (x : X i) (hx : source i x)
      (nz : g x ≠ 0) : Live i g
  | edge (i j) (g : X i →+ K) (hj : j ∈ pred i)
      (ok : Live j (g.comp (M i j))) : Live i g

theorem route (height : I → ℕ) (down : ∀ i, ∀ j ∈ pred i, height j < height i)
    (W : ∀ i, X i → Prop)
    (split : ∀ i x, W i x → (start i ∧ source i x) ∨
      ∃ y : ∀ j, X j, (∀ j ∈ pred i, W j (y j)) ∧ x = ∑ j ∈ pred i, M i j (y j))
    (i : I) (g : X i →+ K) (x : X i) (hx : W i x) (nz : g x ≠ 0) :
    Live start pred M source i g := by
  rcases split i x hx with ⟨hi,hs⟩|⟨y,hy,e⟩
  · exact .base i g hi x hs nz
  · rw [e,map_sum] at nz
    obtain ⟨j,hj,ok⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact .edge i j g hj (route height down W split j
      (g.comp (M i j)) (y j) (hy j hj) ok)
termination_by height i
decreasing_by exact down i j hj
end Route

section Example
variable {K : Type*} [Field K] [CharZero K]

/-- The two directions of I plus a cyclic shift act invertibly on
(a,b,-a,-b), though both kill the alternating vector. -/
theorem plane (u v : K) :
    ∃ a b : K, a + b = u ∧ b + -a = v ∧ -a + -b = -u ∧ -b + a = -v := by
  refine ⟨(u-v)/2,(u+v)/2,?_⟩
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem reverse_plane (u v : K) :
    ∃ a b : K, a + -b = u ∧ b + a = v ∧ -a + b = -u ∧ -b + -a = -v := by
  refine ⟨(u+v)/2,(v-u)/2,?_⟩
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

end Example
section Triples
variable {I Z : Type*}

/-- Delete the union of a maximal packing of bad triples. -/
theorem triple_cover (bad : Finset (Finset I))
    (three : ∀ e ∈ bad, e.card = 3) :
    ∃ F ⊆ bad, (↑F : Set (Finset I)).PairwiseDisjoint id ∧
      ∃ X : Finset I, X.card = F.card * 3 ∧ ∀ e ∈ bad, ∃ i ∈ e, i ∈ X := by
  classical
  let good (F : Finset (Finset I)) := (↑F : Set (Finset I)).PairwiseDisjoint id
  obtain ⟨F,hF,hm⟩ := exists_max_image (bad.powerset.filter good) card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [good]⟩⟩
  obtain ⟨sub,sep⟩ := mem_filter.mp hF
  have sub' := mem_powerset.mp sub
  refine ⟨F,sub',sep,F.biUnion id,?_,?_⟩
  · rw [card_biUnion sep]
    calc
      _ = ∑ _e ∈ F, 3 := sum_congr rfl fun e he => three e (sub' he)
      _ = _ := by simp
  · intro e he
    by_contra! miss
    have apart (j) (hj : j ∈ F) : Disjoint e j :=
      disjoint_left.mpr fun {i} hi hij => miss i hi (mem_biUnion.mpr ⟨j,hj,hij⟩)
    have out : e ∉ F := by
      intro h
      have z := disjoint_self.mp (apart e h)
      have := three e he
      simp [show e = ∅ from z] at this
    have ok : good (insert e F) := by
      intro j hj k hk ne
      change j ∈ insert e F at hj
      change k ∈ insert e F at hk
      rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hk with rfl|hks
      · exact (ne rfl).elim
      · exact apart k hks
      · exact (apart j hjs).symm
      · exact sep hjs hks ne
    have h := hm _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset he sub'),ok⟩)
    rw [card_insert_of_notMem out] at h
    exact (Nat.not_succ_le_self _) h

/-- If large discrepancy sets are hit, every surviving name fibre has size
at most two, using a cover of the exceptional triples. -/
theorem at_most_pair {A : Type*} (name : I → A) (near : Finset I → Prop)
    (X : Finset I) (read : I → Z → ℕ) (pins : Finset Z)
    (cover : ∀ e : Finset I, e.card = 3 → near e → ∃ i ∈ e, i ∈ X)
    (hit : ∀ e : Finset I, e.card = 3 → (∀ i ∈ e, i ∉ X) →
      (∀ i ∈ e, ∀ j ∈ e, name i = name j) → ¬ near e →
        ∃ z ∈ pins, ∃ i ∈ e, ∃ j ∈ e, read i z ≠ read j z)
    (seen : ∀ i j, name i = name j → ∀ z ∈ pins, read i z = read j z)
    (s : Finset I) (free : ∀ i ∈ s, i ∉ X)
    (same : ∀ i ∈ s, ∀ j ∈ s, name i = name j) : s.card ≤ 2 := by
  by_contra! h
  obtain ⟨e,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ s.card from h)
  have unpinned (i) (hi : i ∈ e) := free i (sub hi)
  have eq (i) (hi : i ∈ e) (j) (hj : j ∈ e) := same i (sub hi) j (sub hj)
  by_cases hn : near e
  · obtain ⟨i,hi,hx⟩ := cover e sz hn
    exact unpinned i hi hx
  · obtain ⟨z,hz,i,hi,j,hj,ne⟩ := hit e sz unpinned eq hn
    exact ne (seen i j (eq i hi j hj) z hz)

end Triples
end HomPulse
