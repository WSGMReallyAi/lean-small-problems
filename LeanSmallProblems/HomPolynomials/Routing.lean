module

public import LeanSmallProblems.HomPolynomials.Words
public import LeanSmallProblems.HomPolynomials.Packets
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # Routing component profiles

The available small-component evaluations must separate sparse sums of
distinct restricted words. Only one coefficient needs to be nonzero on
the large-component span. See notes/hom-routing.md for the graph inputs.
-/
@[expose] public section

namespace HomRouting
open Finset Polynomial
variable {K I A E U : Type*} [Field K]

/-- Read only the selected profile classes. Each letter may itself be a multiset. -/
def read (J : Finset I) (w : I → A) : (↥J → A) := fun i => w i

/-- Aggregate coefficients after forgetting all untested profiles. -/
noncomputable def mass {B : Type*} [DecidableEq B] (s : Finset E)
    (g : E → B) (c : E → K) (b : B) : K :=
  ∑ e ∈ s with g e = b, c e

theorem regroup {B : Type*} [DecidableEq B] (s : Finset E)
    (g : E → B) (c : E → K) (f : B → K) :
    ∑ b ∈ s.image g, mass s g c b * f b = ∑ e ∈ s, c e * f (g e) := by
  apply Finset.sum_image'
  intro e _
  rw [mass, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

open Classical in
/-- Inactive words may enter the same fibre, but they add zero. -/
theorem visible (s : Finset (I → A)) (c : (I → A) → K) (nz : ∃ w ∈ s, c w ≠ 0) :
    ∃ J : Finset I, 2 ^ J.card ≤ s.card ∧
      ∃ b ∈ s.image (read J), mass s (read J) c b ≠ 0 := by
  obtain ⟨w,hw,hc⟩ := nz
  let t := s.filter fun v => c v ≠ 0
  obtain ⟨u,hu,J,hJ,uniq⟩ := HomWords.isolate t ⟨w,mem_filter.mpr ⟨hw,hc⟩⟩
  obtain ⟨us,cu⟩ := mem_filter.mp hu
  refine ⟨J,hJ.trans (card_filter_le _ _),read J u,mem_image_of_mem _ us,?_⟩
  unfold mass
  have hu' : u ∈ s.filter (fun e => read J e = read J u) := mem_filter.mpr ⟨us,rfl⟩
  rw [sum_eq_single_of_mem u hu']
  · exact cu
  · intro v hv hne
    obtain ⟨vs,eq⟩ := mem_filter.mp hv
    by_contra cv
    exact hne (uniq v (mem_filter.mpr ⟨vs,cv⟩) fun i hi => congrFun eq ⟨i,hi⟩)

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- This hypothesis is used only for projected words, never for the large
component polynomial. Its proof for graph inputs is on paper. -/
def Tests (s : Finset (I → A)) (f : (J : Finset I) → U → (↥J → A) → K) : Prop :=
  ∀ J : Finset I, 2 ^ J.card ≤ s.card →
    ∀ t : Finset (↥J → A), t.card ≤ s.card →
    (∀ b ∈ t, ∃ w ∈ s, read J w = b) →
    ∀ c : (↥J → A) → K, (∃ b ∈ t, c b ≠ 0) →
    ∃ u, ∑ b ∈ t, c b * f J u b ≠ 0

/-- One nonzero word coefficient after fixing the large matrix suffices. -/
theorem detect_fixed (s : Finset (I → A)) (c : (I → A) → K)
    (nz : ∃ w ∈ s, c w ≠ 0)
    (f : (J : Finset I) → U → (↥J → A) → K) (tests : Tests s f) :
    ∃ J : Finset I, 2 ^ J.card ≤ s.card ∧ ∃ u, ∑ w ∈ s, c w * f J u (read J w) ≠ 0 := by
  classical
  obtain ⟨J,hJ,vis⟩ := visible s c nz
  obtain ⟨u,hu⟩ := tests J hJ _ card_image_le
    (fun _ hb => mem_image.mp hb) _ vis
  rw [regroup] at hu
  exact ⟨J,hJ,u,hu⟩

theorem detect [CharZero K] (s : Finset (I → A)) (S : Set V) (span : Submodule.span K S = ⊤)
    (k : ℕ) (P : (I → A) → V → K)
    (good : ∃ w ∈ s, HomPackets.Low k (P w) ∧ ∃ x, P w x ≠ 0)
    (f : (J : Finset I) → U → (↥J → A) → K) (tests : Tests s f) :
    ∃ l : List V, l.length ≤ k ∧ (∀ a ∈ l, a ∈ S) ∧
    ∃ J : Finset I, 2 ^ J.card ≤ s.card ∧
    ∃ u, ∑ w ∈ s, P w l.sum * f J u (read J w) ≠ 0 := by
  obtain ⟨w,hw,low,nz⟩ := good
  obtain ⟨l,hl,hs,hit⟩ := HomPackets.packets S span low nz
  exact ⟨l,hl,hs,detect_fixed s (fun v => P v l.sum) ⟨w,hw,hit⟩ f tests⟩

/-- A degree ceiling with possibly zero coefficient at the ceiling. -/
def At (p : K[X]) (n : ℕ) (v : K) := p.natDegree ≤ n ∧ p.coeff n = v

theorem At.mul {p q : K[X]} {n m : ℕ} {a b : K}
    (h : At p n a) (g : At q m b) : At (p*q) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 g.1), by
    rw [coeff_mul_add_eq_of_natDegree_le h.1 g.1,h.2,g.2]⟩

theorem At.prod (s : Finset E) (p : E → K[X]) (n : E → ℕ) (v : E → K)
    (h : ∀ e ∈ s, At (p e) (n e) (v e)) :
    At (∏ e ∈ s, p e) (∑ e ∈ s, n e) (∏ e ∈ s, v e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [At]
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem At.sum (s : Finset E) (p : E → K[X]) (n : ℕ) (v : E → K)
    (h : ∀ e ∈ s, At (p e) n (v e)) :
    At (∑ e ∈ s, p e) n (∑ e ∈ s, v e) := by
  classical
  constructor
  · induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [sum_insert hi]
      exact (natDegree_add_le _ _).trans (max_le (h i (mem_insert_self _ _)).1
        (ih fun j hj => h j (mem_insert_of_mem hj)))
  · rw [finsetSum_coeff]
    exact sum_congr rfl fun i hi => (h i hi).2


/-- The contributions at the three possible destinations. -/
noncomputable def ports (w : ℕ) (a b c : K) : K[X] :=
  monomial (2*w) a + monomial w b + C c

theorem background (w : ℕ) (hw : 0 < w) (a b c : K) :
    At (ports w a b c) (2*w) a := by
  have low : w < 2 * w := by omega
  unfold ports
  constructor
  · exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans
        (max_le (natDegree_monomial_le _) ((natDegree_monomial_le _).trans low.le)))
      (by simp))
  · have hl := coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_monomial_le b) low)
    rw [coeff_add,coeff_add,hl]
    simp [coeff_monomial,coeff_C,hw.ne']

theorem large (w : ℕ) (hw : 0 < w) (b c : K) :
    At (ports w 0 b c) w b := by
  simp only [ports, map_zero, zero_add]
  exact ⟨(natDegree_add_le _ _).trans (max_le (natDegree_monomial_le _) (by simp)),
    by simp [coeff_monomial,coeff_C,hw.ne']⟩

theorem small (w : ℕ) (c : K) : At (ports w 0 0 c) 0 c := by
  simp [At,ports]

theorem At.weight {p : K[X]} {n : ℕ} {v : K} (h : At p n v) (c : K) :
    At (C c * p) n (c*v) := by
  have hc : At (C c) 0 c := by simp [At]
  simpa using hc.mul h

/-- For one graph, lower-order destinations may have arbitrary values.
An empty product is allowed in each of the three classes. -/
theorem three (D B J : Finset E) (w : E → ℕ)
    (pos : ∀ i, 0 < w i) (a b c : E → K) (kill : ∀ i ∈ B, a i = 0)
    (both : ∀ i ∈ J, a i = 0 ∧ b i = 0) :
    let p := fun i => ports (w i) (a i) (b i) (c i)
    At ((∏ i ∈ D, p i) * (∏ i ∈ B, p i) * (∏ i ∈ J, p i))
      ((∑ i ∈ D, 2*w i) + ∑ i ∈ B, w i)
      ((∏ i ∈ D, a i) * (∏ i ∈ B, b i) * ∏ i ∈ J, c i) := by
  intro p
  have hd := At.prod D p (fun i => 2*w i) a fun i _ => background _ (pos i) _ _ _
  have hb := At.prod B p w b fun i hi => by
    dsimp [p]
    rw [kill i hi]
    exact large _ (pos i) _ _
  have hj := At.prod J p (fun _ => 0) c fun i hi => by
    dsimp [p]
    rw [(both i hi).1,(both i hi).2]
    exact small _ _
  simpa using (hd.mul hb).mul hj

/-- From a single surviving coefficient to a nonzero polynomial test.
The last hypothesis is the graph-specific ceiling identity, after summing
over all graphs with each fixed small word. -/
theorem bridge [CharZero K] (s : Finset (I → A)) (S : Set V)
    (span : Submodule.span K S = ⊤) (k : ℕ) (P : (I → A) → V → K)
    (good : ∃ w ∈ s, HomPackets.Low k (P w) ∧ ∃ x, P w x ≠ 0)
    (f : (J : Finset I) → U → (↥J → A) → K) (tests : Tests s f)
    (g : List V → Finset I → U → (I → A) → K[X])
    (route : ∀ l : List V, l.length ≤ k → (∀ a ∈ l, a ∈ S) →
      ∀ J : Finset I, 2 ^ J.card ≤ s.card → ∀ u, ∃ n : ℕ, ∃ b : K, b ≠ 0 ∧
        ∀ w ∈ s, At (g l J u w) n (b * (P w l.sum * f J u (read J w)))) :
    ∃ l : List V, l.length ≤ k ∧ (∀ a ∈ l, a ∈ S) ∧
    ∃ J : Finset I, 2 ^ J.card ≤ s.card ∧ ∃ u, ∃ t : K,
      (∑ w ∈ s, g l J u w).eval t ≠ 0 := by
  obtain ⟨l,hl,hs,J,hJ,u,hit⟩ := detect s S span k P good f tests
  obtain ⟨n,b,hb,h⟩ := route l hl hs J hJ u
  have top := (At.sum s _ _ _ h).2
  rw [← Finset.mul_sum] at top
  refine ⟨l,hl,hs,J,hJ,u,?_⟩
  by_contra! zero
  have eq : ∑ w ∈ s, g l J u w = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
    rintro _ ⟨a,rfl⟩
    simp [zero]
  rw [eq,coeff_zero] at top
  exact mul_ne_zero hb hit top.symm

end HomRouting
