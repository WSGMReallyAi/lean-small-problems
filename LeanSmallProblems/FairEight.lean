module

public import LeanSmallProblems.FairShift
public import LeanSmallProblems.FairCover
import Mathlib.Tactic.Linarith

/-! A structural reduction at n+8 goods. The exceptional case is not excluded. -/

@[expose] public section
namespace FairMany
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {Z Y : I → Set G} {j : I}

variable [Finite G]

/-- All the other bundles admit a single deletion, independent of the observer. -/
lemma Growing.SmallOutside.trim (small : SmallOutside u Z Y j)
    (hu : ∀ i, StrictMono (u i)) (hv : ∀ i, u i (Z i) ≤ u i (Y i)) :
    ∀ l, l ≠ j → ∃ D ⊆ Y l, D.ncard ≤ 1 ∧ Safe u Y (Y l \ D) := by
  intro l h
  rcases small l h with e | ⟨e,low⟩
  · refine ⟨_,Subset.rfl,e.le,fun i ↦ ?_⟩
    rw [sdiff_self]
    exact (hu i).monotone (empty_subset _)
  obtain ⟨x,hx⟩ := (ncard_pos (s := Y l) (by toFinite_tac)).mp (by omega)
  refine ⟨Y l \ {x},sdiff_subset,?_,?_⟩
  · rw [ncard_sdiff_singleton_of_mem hx]; omega
  rw [show Y l \ (Y l \ {x}) = {x} by grind]
  exact fun i ↦ (low x hx i).le.trans (hv i)

/-- Even removing an arbitrary item from another bundle suffices.
Every observer strictly prefers her own final bundle to the remainder. -/
lemma Growing.SmallOutside.any_item (small : SmallOutside u Z Y j)
    (hu : ∀ i, StrictMono (u i)) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hz : Good u Z) :
    ∀ l, l ≠ j → ∀ x ∈ Y l, ∀ i, u i (Y l \ {x}) < u i (Y i) := by
  intro l hl x hx i
  have card := ncard_sdiff_singleton_of_mem hx
  rcases small l hl with e|⟨e,low⟩
  · have eq : Y l \ {x} = ∅ := (ncard_eq_zero (by toFinite_tac)).mp (by omega)
    rw [eq]
    exact (hu i (empty_ssubset.mpr (hz.ne i))).trans_le (hv i)
  obtain ⟨y,eq⟩ := ncard_eq_one.mp (show (Y l \ {x}).ncard = 1 by omega)
  have hy : y ∈ Y l := (show y ∈ Y l \ {x} by simp [eq]).1
  rw [eq]
  exact (low y hy i).trans_le (hv i)

omit [Finite G] in
private lemma four_product (a r : ℕ) (room : a + r ≤ 4 + 2) :
    a * r ≤ 4 + r + 2 := by
  have t := Nat.mul_le_mul_right r room
  have sq : 5 * r ≤ r * r + 6 := by
    rcases le_or_gt r 2 with h | h
    · have := Nat.mul_le_mul_right (2-r) (show r ≤ 3 by omega)
      have e : r + (2-r) = 2 := by omega
      nlinarith
    · have := Nat.mul_le_mul_right (r-3) (show 2 ≤ r by omega)
      have e : 3 + (r-3) = r := by omega
      nlinarith
  nlinarith

omit [Finite G] in
lemma Growing.Edge.four (edge : Edge u Z Y 4 4 j) :
    (Y j).ncard = 6 ∨ (Y j).ncard = 7 := by
  obtain ⟨a,r,_,hr,t,e,c,_⟩ := edge
  have le : r ≤ 3 := by
    by_contra! h
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ r by omega)
    nlinarith
  omega

variable [Finite I] [Nonempty I]

omit [Nonempty I] in
/-- Count the pairs when there is a single large recipient. -/
lemma pair_count (part : Partitioned Y) (hj : 2 < (Y j).ncard)
    (others : ∀ l, l ≠ j → (Y l).ncard = 1 ∨ (Y l).ncard = 2) :
    Nat.card G + 1 =
      Nat.card I + {l | (Y l).ncard = 2}.ncard + (Y j).ncard := by
  classical
  let := Fintype.ofFinite I
  let f : (Σ i, ↥(Y i)) → G := fun x ↦ x.2.val
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨i,x⟩ ⟨l,y⟩ (e : x.val = y.val)
      have il : i = l := part.1 x.property (e.symm ▸ y.property)
      subst l
      exact congrArg (Sigma.mk i) (Subtype.ext e)
    intro x
    obtain ⟨i,hi⟩ := part.2 x
    exact ⟨⟨i,⟨x,hi⟩⟩,rfl⟩
  have total := Nat.card_congr (Equiv.ofBijective f bij)
  rw [Nat.card_sigma] at total
  let T := {l | (Y l).ncard = 2}
  have cnt : (Finset.univ.filter (fun i ↦ i ∈ T)).card = T.ncard := by
    rw [ncard_eq_toFinset_card T]
    congr 1
    ext; simp [T]
  have step (i : I) : Nat.card ↥(Y i) = 1 + (if i ∈ T then 1 else 0) +
      (if j = i then (Y j).ncard - 1 else 0) := by
    rw [Nat.card_coe_set_eq]
    by_cases e : i = j
    · subst i
      simp [T,show (Y j).ncard ≠ 2 by omega]; omega
    rcases others i e with h|h <;> simp [T,h,Ne.symm e]
  simp only [step,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,cnt] at total
  rw [← Nat.card_eq_fintype_card] at total
  change Nat.card I + T.ncard + ((Y j).ncard - 1) = Nat.card G at total
  change Nat.card G + 1 = Nat.card I + T.ncard + (Y j).ncard
  omega

/-- Exactly three or two pairs remain, respectively. -/
def EightShape (Y : I → Set G) (j : I) : Prop :=
  ((Y j).ncard = 6 ∧ {l | (Y l).ncard = 2}.ncard = 3) ∨
  ((Y j).ncard = 7 ∧ {l | (Y l).ncard = 2}.ncard = 2)

/-- At the next product bound, any bundle actually needing the extra
deletion determines a factorization of k+2. All other bundles admit
any single deletion. -/
theorem product_reduction {k d : ℕ} (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G = Nat.card I + k + d) (hdk : d ≤ k) (hd : 3 ≤ d)
    (hk : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + r + 2) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF (k+1) u Y ∧
      ∀ j, Fails u Y k (Y j) →
        ∃ b r : ℕ, b < Nat.card I ∧ 2 ≤ r ∧ b + r = d + 1 ∧ b * r = k + 2 ∧
          (Y j).ncard = k + r ∧ {l | (Y l).ncard = 2}.ncard = b ∧
          ∀ l, l ≠ j → ((Y l).ncard = 1 ∨ (Y l).ncard = 2) ∧
            ∀ x ∈ Y l, ∀ i, u i (Y l \ {x}) < u i (Y i) := by
  obtain ⟨Z,Y,hz,hy,full,po,hv,lim⟩ := simultaneous_edges hu (by omega)
  refine ⟨Y,⟨hy,full⟩,po,?_,?_⟩
  · intro j
    change ∃ D ⊆ Y j, D.ncard ≤ k + 1 ∧ Safe u Y (Y j \ D)
    by_contra bad
    obtain ⟨a,r,ha,hr,t,e,_⟩ := lim (k+1) (d-1) (by omega) (by omega) (by omega)
      (fun a r h l w ↦ (hk a r h l (by omega)).trans (by omega)) j bad
    have := hk a r ha hr (by omega)
    omega
  intro j bad
  obtain ⟨a,r,ha,hr,t,e,c,small,_⟩ := lim k d hm hdk (by omega) hk j bad
  obtain _|b := a
  · simp at e
  rw [Nat.succ_mul] at e
  have sizes (l) (hl : l ≠ j) := (small l hl).imp_right And.left
  have := pair_count (j := j) (Y := Y) ⟨hy,full⟩ (by omega) sizes
  exact ⟨b,r,by omega,hr,by omega,by omega,c,by omega,
    fun l hl ↦ ⟨sizes l hl,small.any_item hu hv hz.toGood l hl⟩⟩

/-- An exact frontier restriction for the first open budget.
If four deletions fail, only one bundle can fail and five suffice for it. -/
theorem eight_edge (hu : ∀ i, StrictMono (u i)) (hm : Nat.card G = Nat.card I + 8) :
    ∃ Z Y, Best u Z ∧ Partitioned Y ∧ Efficient u Y ∧
      (∀ i, u i (Z i) ≤ u i (Y i)) ∧ UniformEF 5 u Y ∧
      ∀ j, Fails u Y 4 (Y j) → Edge u Z Y 4 4 j := by
  obtain ⟨Z,Y,hz,hy,full,po,hv,lim⟩ := simultaneous_edges hu (by omega)
  refine ⟨Z,Y,hz,⟨hy,full⟩,po,hv,?_,lim 4 4 (by omega) (by omega) (by omega)
    (fun a r _ _ h ↦ four_product a r h)⟩
  intro j
  change ∃ D ⊆ Y j, D.ncard ≤ 5 ∧ Safe u Y (Y j \ D)
  by_contra bad
  obtain ⟨a,r,_,_,t,e,_⟩ := lim 5 3 (by omega) (by omega) (by omega)
    (fun a r _ _ h ↦ (four_product a r (by omega)).trans (by omega)) j bad
  have := four_product a r (by omega)
  omega

/-- For all m ≤ n+8, either full uniform EF4 holds or the fifth deletion is
needed only on a bundle of size six or seven. In that case all other
bundles have at most two items and remain strictly unenvied after any one deletion. -/
theorem eight_reduction (hu : ∀ i, StrictMono (u i)) (hm : Nat.card G ≤ Nat.card I + 8) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF 5 u Y ∧
      (UniformEF 4 u Y ∨ ∃ j, Fails u Y 4 (Y j) ∧
        EightShape Y j ∧
        ∀ l, l ≠ j → (Y l).ncard ≤ 2 ∧
          (∃ D ⊆ Y l, D.ncard ≤ 1 ∧ Safe u Y (Y l \ D)) ∧
          ∀ x ∈ Y l, ∀ i, u i (Y l \ {x}) < u i (Y i)) := by
  by_cases e : Nat.card G ≤ Nat.card I + 7
  · obtain ⟨Y,hy,full,po,h⟩ :=
      shifted_surplus (d := 3) (k := 4) hu (by omega) (by norm_num) (by omega)
    refine ⟨Y,⟨hy,full⟩,po,fun j ↦ ?_,.inl h⟩
    obtain ⟨D,s,n,v⟩ := h j
    exact ⟨D,s,by omega,v⟩
  obtain ⟨Z,Y,hz,hy,po,hv,h5,edge⟩ := eight_edge hu (by omega)
  refine ⟨Y,hy,po,h5,?_⟩
  by_cases ok : UniformEF 4 u Y
  · exact .inl ok
  obtain ⟨j,bad⟩ := not_forall.mp ok
  have lim := edge j bad
  have size := lim.four
  refine .inr ⟨j,bad,?_,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,small,_⟩ := lim
    have := pair_count (j := j) hy (by omega) (fun l h ↦ (small l h).imp_right And.left)
    unfold EightShape
    omega
  obtain ⟨_,_,_,_,_,_,_,small,_⟩ := lim
  intro l hl
  refine ⟨?_,small.trim hu hv l hl,small.any_item hu hv hz.toGood l hl⟩
  rcases small l hl with h | ⟨h,_⟩ <;> omega

/-- The restriction also holds in the purely set-theoretic cover test.
No utilities occur in this statement. -/
theorem eight_corners (hm : Nat.card G ≤ Nat.card I + 8) :
    Passes (I := I) (G := G) (fun Y C ↦
      Common (fun _ D ↦ D.ncard ≤ 4) Y C ∨
      (Common (fun _ D ↦ D.ncard ≤ 5) Y C ∧
        ∃ j, EightShape Y j ∧
          ∀ l, l ≠ j → (Y l).ncard ≤ 2 ∧ ∀ x ∈ Y l, ∀ i, Y l \ {x} ∈ C i)) := by
  apply cover_iff.mpr
  intro v hv
  obtain ⟨Y,hy,po,five,h⟩ := eight_reduction hv hm
  refine ⟨Y,hy,po,?_⟩
  rcases h with four | ⟨j,_,s,others⟩
  · exact .inl four
  exact .inr ⟨five,j,s,fun l hl ↦ ⟨(others l hl).1,
    fun x hx i ↦ ((others l hl).2.2 x hx i).le⟩⟩

end FairMany
