module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Sparse coordinate witnesses for clusters of nearly equal rows

The rows, coordinate alphabet and ambient coordinate set are arbitrary.
Removing all disagreements of a close pair merges two projected profiles.
This bounds the size of a minimal witness without a graph algorithm. -/
@[expose] public section
namespace HomCluster
open Finset

variable {I J K : Type*} [DecidableEq K]

def differences (A : I → J → K) (S : Finset J) (i j : I) : Finset J :=
  S.filter fun z => A i z ≠ A j z

def ham (A : I → J → K) (S : Finset J) (i j : I) : ℕ :=
  (differences A S i j).card

variable (A : I → J → K)

theorem ham_mono {S T : Finset J} (st : S ⊆ T) (i j : I) :
    ham A S i j ≤ ham A T i j := by
  apply card_le_card
  intro z hz
  obtain ⟨h,n⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨st h,n⟩

theorem ham_self (S : Finset J) (i : I) : ham A S i i = 0 := by
  simp [ham,differences]

theorem ham_symm (S : Finset J) (i j : I) : ham A S i j = ham A S j i := by
  simp only [ham,differences,ne_comm (a := A j _)]

theorem ham_triangle (S : Finset J) (i j k : I) :
    ham A S i k ≤ ham A S i j + ham A S j k := by
  classical
  apply le_trans _ (card_union_le (differences A S i j) (differences A S j k))
  apply card_le_card
  intro z hz
  obtain ⟨h,n⟩ := mem_filter.mp hz
  by_cases eq : A i z = A j z
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,fun t => n (eq.trans t)⟩))
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,eq⟩))

/-- Every coordinate has a pair witnessing its necessity. Merge such a pair
by deleting all its disagreements. The other row can replace the deleted one
in all remaining witnesses. -/
theorem witness_bound (s : ℕ) (P : Finset I) (S : Finset J)
    (h : ∀ z ∈ S, ∃ i ∈ P, ∃ j ∈ P, A i z ≠ A j z ∧ ham A S i j ≤ s) :
    S.card ≤ (P.card - 1) * s := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨z,hz⟩ := he
    obtain ⟨i,hi,j,hj,ne,small⟩ := h z hz
    have ij : i ≠ j := fun e => ne (by rw [e])
    let R := S \ differences A S i j
    have sub : R ⊆ S := sdiff_subset
    let f : I → I := fun k => if k = i then j else k
    have hf (k) (hk : k ∈ P) : f k ∈ P.erase i := by
      by_cases ki : k = i
      · simp [f,ki,ij.symm,hj]
      · simp [f,ki,hk]
    have fixed (k) (y) (hy : y ∈ R) : A (f k) y = A k y := by
      by_cases ki : k = i
      · have e : A i y = A j y := by
          by_contra n
          exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨sub hy,n⟩)
        simp [f,ki,e]
      · simp [f,ki]
    have hr : ∀ y ∈ R, ∃ u ∈ P.erase i, ∃ v ∈ P.erase i,
        A u y ≠ A v y ∧ ham A R u v ≤ s := by
      intro y hy
      obtain ⟨u,hu,v,hv,n,b⟩ := h y (sub hy)
      refine ⟨f u,hf u hu,f v,hf v hv,?_,le_trans ?_ b⟩
      · simpa only [fixed u y hy,fixed v y hy] using n
      apply card_le_card
      intro w hw
      obtain ⟨hw',diff⟩ := mem_filter.mp hw
      rw [fixed u w hw',fixed v w hw'] at diff
      exact mem_filter.mpr ⟨sub hw',diff⟩
    have ih := witness_bound s (P.erase i) R hr
    have eq : R.card + ham A S i j = S.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have pos := card_pos.mpr (show (P.erase i).Nonempty from ⟨j,mem_erase.mpr ⟨ij.symm,hj⟩⟩)
    have sh : P.card - 1 = ((P.erase i).card - 1) + 1 := by
      rw [card_erase_of_mem hi] at pos ⊢
      omega
    rw [sh,Nat.succ_mul]
    exact eq ▸ Nat.add_le_add ih small
  · simp [not_nonempty_iff_eq_empty.mp he]
termination_by P.card
decreasing_by
  classical
  exact card_lt_card (erase_ssubset hi)

/-- A single set of at most (k-1)s coordinates preserves all distances
truncated at s, for any k representatives. -/
theorem compress (s : ℕ) (P : Finset I) (S : Finset J) :
    ∃ R ⊆ S, R.card ≤ (P.card - 1) * s ∧
      ∀ i ∈ P, ∀ j ∈ P, min s (ham A R i j) = min s (ham A S i j) := by
  classical
  let ok (R : Finset J) := ∀ i ∈ P, ∀ j ∈ P, min s (ham A R i j) = min s (ham A S i j)
  obtain ⟨R,good,small⟩ := exists_min_image (S.powerset.filter ok) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl S),fun _ _ _ _ => rfl⟩⟩
  obtain ⟨sub,eq⟩ := mem_filter.mp good
  have rs := mem_powerset.mp sub
  refine ⟨R,rs,witness_bound A s P R ?_,eq⟩
  intro z hz
  by_contra! bad
  have gone : ok (R.erase z) := by
    intro i hi j hj
    rw [← eq i hi j hj]
    have diff : ham A (R.erase z) i j = ((differences A R i j).erase z).card := by
      simp [ham,differences,filter_erase]
    rw [diff]
    by_cases e : A i z = A j z
    · rw [erase_eq_of_notMem (show z ∉ differences A R i j by simp [differences,e])]
      rfl
    · have b := bad i hi j hj e
      rw [card_erase_of_mem (show z ∈ differences A R i j from mem_filter.mpr ⟨hz,e⟩)]
      unfold ham at b ⊢
      omega
  have contradiction := small _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset z R).trans rs),gone⟩)
  exact (not_lt_of_ge contradiction) (card_lt_card (erase_ssubset hz))

def Packed (S : Finset J) (a : ℕ) (P : Finset I) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, i ≠ j → a < ham A S i j

def score (S : Finset J) (s : ℕ) (P : Finset I) : ℕ :=
  ∑ e ∈ P ×ˢ P, min s (ham A S e.1 e.2)

theorem cover (S : Finset J) (L P : Finset I) (a : ℕ) (sub : P ⊆ L)
    (pk : Packed A S a P)
    (maximal : ∀ Q ⊆ L, Packed A S a Q → Q.card ≤ P.card)
    (v : I) (hv : v ∈ L) : ∃ i ∈ P, ham A S v i ≤ a := by
  classical
  by_contra! far
  have out : v ∉ P := fun h => by simpa [ham_self] using far v h
  have more : Packed A S a (insert v P) := by
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|hxp <;> rcases mem_insert.mp hy with rfl|hyp
    · exact (ne rfl).elim
    · exact far y hyp
    · rw [ham_symm]
      exact far x hxp
    · exact pk x hxp y hyp ne
  have b := maximal _ (insert_subset hv sub) more
  rw [card_insert_of_notMem out] at b
  omega

/-- A visible nearest representative is within three times the true
covering radius. Ties can be broken by any fixed ordering. -/
theorem nearest {R S : Finset J} {P : Finset I} {a : ℕ}
    (sub : R ⊆ S)
    (trunc : ∀ i ∈ P, ∀ j ∈ P, min (2 * a + 1) (ham A R i j) =
      min (2 * a + 1) (ham A S i j))
    {v : I} (cov : ∃ i ∈ P, ham A S v i ≤ a)
    {j : I} (hj : j ∈ P) (best : ∀ i ∈ P, ham A R v j ≤ ham A R v i) :
    ham A S v j ≤ 3 * a := by
  obtain ⟨i,hi,b⟩ := cov
  have hv := (ham_mono A sub v i).trans b
  have hji := (best i hi).trans hv
  have h := ham_triangle A R i v j
  rw [ham_symm A R i v] at h
  have eq := trunc i hi j hj
  have t := ham_triangle A S v i j
  omega

/-- Transfer truncation to competing matrices. The secondary maximization of
the sum rules out hidden disagreements outside the observed coordinates. -/
theorem transfer (B : I → J → K) {R S : Finset J} {P : Finset I} {a : ℕ}
    (sub : R ⊆ S) (pk : Packed A S a P)
    (trunc : ∀ i ∈ P, ∀ j ∈ P, min (2 * a + 1) (ham A R i j) =
      min (2 * a + 1) (ham A S i j))
    (same : ∀ i ∈ P, ∀ z ∈ R, A i z = B i z)
    (maximal : Packed B S a P → score B S (2 * a + 1) P ≤ score A S (2 * a + 1) P) :
    Packed B S a P ∧
      ∀ i ∈ P, ∀ j ∈ P, min (2 * a + 1) (ham B R i j) = min (2 * a + 1) (ham B S i j) := by
  have seen (i) (hi : i ∈ P) (j) (hj : j ∈ P) :
      min (2 * a + 1) (ham B R i j) = min (2 * a + 1) (ham A S i j) := by
    rw [← trunc i hi j hj]
    have eq : differences B R i j = differences A R i j := by
      ext z
      by_cases hz : z ∈ R
      · simp [differences,hz,same i hi z hz,same j hj z hz]
      · simp [differences,hz]
    simp [ham,eq]
  have le (i) (hi : i ∈ P) (j) (hj : j ∈ P) :
      min (2 * a + 1) (ham A S i j) ≤ min (2 * a + 1) (ham B S i j) :=
    (seen i hi j hj).symm.le.trans (min_le_min_left _ (ham_mono B sub i j))
  have kept : Packed B S a P := by
    intro i hi j hj ne
    have := pk i hi j hj ne
    have := le i hi j hj
    omega
  refine ⟨kept,fun i hi j hj => (seen i hi j hj).trans ?_⟩
  have bound (e : I × I) (he : e ∈ P ×ˢ P) :
      min (2 * a + 1) (ham A S e.1 e.2) ≤ min (2 * a + 1) (ham B S e.1 e.2) :=
    le _ (mem_product.mp he).1 _ (mem_product.mp he).2
  exact (sum_eq_sum_iff_of_le bound).mp ((sum_le_sum bound).antisymm (maximal kept))
    (i,j) (mem_product.mpr ⟨hi,hj⟩)

/-- The full one-sided pinning principle for a finite family. Allowing
all relabelings in the family covers competing choices of the pins.
The conclusion is universal over all visible tie-breaking rules. -/
theorem family {E : Type*} (F : E → I → J → K) (T : Finset E) (ht : T.Nonempty)
    (L : Finset I) (S : Finset J) (a : ℕ) :
    ∃ e ∈ T, ∃ P ⊆ L, ∃ R ⊆ S,
      R.card ≤ (P.card - 1) * (2 * a + 1) ∧
      Packed (F e) S a P ∧
      (∀ b ∈ T, ∀ Q ⊆ L, Packed (F b) S a Q → Q.card ≤ P.card) ∧
      ∀ b ∈ T, (∀ i ∈ P, ∀ z ∈ R, F e i z = F b i z) →
        Packed (F b) S a P ∧
        ∀ v ∈ L, (∃ i ∈ P, ham (F b) S v i ≤ a) ∧
          ∀ j ∈ P, (∀ i ∈ P, ham (F b) R v j ≤ ham (F b) R v i) →
            ham (F b) S v j ≤ 3 * a := by
  classical
  let C := (T ×ˢ L.powerset).filter fun p => Packed (F p.1) S a p.2
  have mem (b : E) (Q : Finset I) : (b,Q) ∈ C ↔ b ∈ T ∧ Q ⊆ L ∧ Packed (F b) S a Q := by
    simp only [C,mem_filter,mem_product,mem_powerset,and_assoc]
  have nonempty : C.Nonempty := by
    obtain ⟨t,h⟩ := ht
    exact ⟨(t,∅),(mem t ∅).mpr ⟨h,empty_subset _,by simp [Packed]⟩⟩
  obtain ⟨m,hm,hmax⟩ := exists_max_image C (fun c => c.2.card) nonempty
  let U := C.filter fun c => c.2.card = m.2.card
  obtain ⟨⟨e,P⟩,he,hscore⟩ := exists_max_image U
    (fun c => score (F c.1) S (2 * a + 1) c.2) ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨hc,size⟩ := mem_filter.mp he
  obtain ⟨et,sub,pk⟩ := (mem e P).mp hc
  have maxSize (b) (hb : b ∈ T) (Q) (hq : Q ⊆ L) (p : Packed (F b) S a Q) :
      Q.card ≤ P.card :=
    (hmax (b,Q) ((mem b Q).mpr ⟨hb,hq,p⟩)).trans size.ge
  obtain ⟨R,rs,bound,trunc⟩ := compress (F e) (2 * a + 1) P S
  refine ⟨e,et,P,sub,R,rs,bound,pk,maxSize,?_⟩
  intro b hb same
  have opt (h : Packed (F b) S a P) :
      score (F b) S (2 * a + 1) P ≤ score (F e) S (2 * a + 1) P :=
    hscore (b,P) (mem_filter.mpr ⟨(mem b P).mpr ⟨hb,sub,h⟩,size⟩)
  obtain ⟨kept,eq⟩ := transfer (F e) (F b) rs pk trunc same opt
  refine ⟨kept,?_⟩
  intro v hv
  have cov := cover (F b) S L P a sub kept (maxSize b hb) v hv
  exact ⟨cov,fun _ hj best => nearest (F b) rs eq cov hj best⟩

/-- Any two vertices sharing a visible center have true distance at most
six times the packing threshold. -/
theorem diameter (S : Finset J) (a : ℕ) {v w j : I}
    (hv : ham A S v j ≤ 3 * a) (hw : ham A S w j ≤ 3 * a) :
    ham A S v w ≤ 6 * a := by
  have h := ham_triangle A S v j w
  rw [ham_symm A S j w] at h
  omega

end HomCluster
