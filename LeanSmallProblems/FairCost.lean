module

public import LeanSmallProblems.FairMany
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat

/-! Minimum common deletions and disjoint-set bounds for fair allocations. -/

@[expose] public section

namespace FairMany
open Set

variable {I G R : Type*} [LinearOrder R]
  {u : I → Set G → R} {Z Y : I → Set G} {A B : Set G} {b k : ℕ}

/-- All observers weakly prefer their reference bundle to B. -/
def Safe (u : I → Set G → R) (Z : I → Set G) (B : Set G) : Prop :=
  ∀ i, u i B ≤ u i (Z i)

lemma Safe.down (hu : ∀ i, Monotone (u i)) (h : Safe u Z B) (hs : A ⊆ B) :
    Safe u Z A := fun i ↦ (hu i hs).trans (h i)

/-- No additivity is required. -/
def Super (w : Set G → ℕ) : Prop :=
  ∀ A B, Disjoint A B → w A + w B ≤ w (A ∪ B)

/-- Defined for arbitrary valuations. Applications assume monotonicity,
which ensures that deleting the entire bundle is feasible. -/
noncomputable def trimCost (u : I → Set G → R) (Z : I → Set G) (B : Set G) : ℕ :=
  sInf {m | ∃ D ⊆ B, D.ncard = m ∧ Safe u Z (B \ D)}

lemma trimCost_le_iff (hu : ∀ i, Monotone (u i)) :
    trimCost u Z B ≤ k ↔ ∃ D ⊆ B, D.ncard ≤ k ∧ Safe u Z (B \ D) := by
  let F := {m | ∃ D ⊆ B, D.ncard = m ∧ Safe u Z (B \ D)}
  have hn : F.Nonempty := by
    refine ⟨_,B,Subset.rfl,rfl,?_⟩
    rw [sdiff_self]
    exact fun i ↦ hu i (empty_subset _)
  constructor
  · intro h
    obtain ⟨D,hs,he,hD⟩ := Nat.sInf_mem hn
    exact ⟨D,hs,he.le.trans h,hD⟩
  · rintro ⟨D,hs,hc,hD⟩
    exact (Nat.sInf_le (show D.ncard ∈ F from ⟨D,hs,rfl,hD⟩)).trans hc

theorem uniform_iff_trimCost (hu : ∀ i, Monotone (u i)) :
    UniformEF k u Y ↔ ∀ j, trimCost u Y (Y j) ≤ k := by
  simp only [UniformEF,trimCost_le_iff hu,Safe]

private lemma attained (hu : ∀ i, Monotone (u i)) (Z : I → Set G) (B : Set G) :
    ∃ D ⊆ B, D.ncard = trimCost u Z B ∧ Safe u Z (B \ D) := by
  obtain ⟨D,hD,hc,hs⟩ := (trimCost_le_iff (Z := Z) (B := B) hu).mp le_rfl
  exact ⟨D,hD,le_antisymm hc ((trimCost_le_iff hu).mpr ⟨D,hD,le_rfl,hs⟩),hs⟩

variable [Finite G]

theorem trimCost_super (hu : ∀ i, Monotone (u i)) (Z : I → Set G) :
    Super (trimCost u Z) := by
  intro A B hd
  obtain ⟨D,hD,hc,hs⟩ := attained hu Z (A ∪ B)
  have bound (X : Set G) (hx : X ⊆ A ∪ B) : trimCost u Z X ≤ (D ∩ X).ncard :=
    (trimCost_le_iff hu).mpr ⟨_,inter_subset_right,le_rfl,hs.down hu (by grind)⟩
  have he : D ∩ A ∪ D ∩ B = D := by grind
  have dis : Disjoint (D ∩ A) (D ∩ B) := hd.mono inter_subset_right inter_subset_right
  rw [← hc,← he,ncard_union_eq dis]
  exact Nat.add_le_add (bound _ subset_union_left) (bound _ subset_union_right)

/-- Above level b, one good can be removed to strictly reduce w. -/
def Drops (w : Set G → ℕ) (b : ℕ) : Prop :=
  ∀ B, b < w B → ∃ x ∈ B, w (B \ {x}) < w B

theorem trimCost_drops (hu : ∀ i, Monotone (u i)) (Z : I → Set G) :
    Drops (trimCost u Z) 0 := by
  intro B h
  obtain ⟨D,hD,hc,hs⟩ := attained hu Z B
  obtain ⟨x,hx⟩ := (ncard_pos (s := D) (by toFinite_tac)).mp (hc.symm ▸ h)
  refine ⟨x,hD hx,lt_of_le_of_lt ((trimCost_le_iff hu).mpr
    ⟨D \ {x},sdiff_subset_sdiff hD Subset.rfl,le_rfl,hs.down hu (by grind)⟩) ?_⟩
  rw [ncard_sdiff_singleton_of_mem hx,hc]
  omega

private lemma drops_delete {w : Set G → ℕ} (step : Drops w b)
    (h : w B ≤ b + k) : ∃ D ⊆ B, D.ncard ≤ k ∧ w (B \ D) ≤ b := by
  induction k generalizing B with
  | zero => exact ⟨∅,empty_subset _,by simp,by simpa using h⟩
  | succ k ih =>
    by_cases hl : w B ≤ b
    · exact ⟨∅,empty_subset _,by simp,by simpa⟩
    obtain ⟨x,hx,he⟩ := step B (by omega)
    obtain ⟨D,hd,hc,hb⟩ := ih (B := B \ {x}) (by omega)
    refine ⟨insert x D,insert_subset hx (hd.trans sdiff_subset),?_,?_⟩
    · rw [ncard_insert_of_notMem (show x ∉ D from fun e ↦ (hd e).2 rfl)]
      omega
    · rwa [show B \ insert x D = (B \ {x}) \ D by ext; grind]

/-- Exact characterization: every such integer bound dominates the
minimum deletion count after subtracting its safe level. -/
theorem trimCost_le_excess (hu : ∀ i, Monotone (u i)) {w : Set G → ℕ}
    (safe : ∀ T, w T ≤ b → Safe u Z T) (step : Drops w b) (B : Set G) :
    trimCost u Z B ≤ w B - b := by
  obtain ⟨D,hd,hc,he⟩ := drops_delete (B := B) (k := w B - b) step (by omega)
  exact (trimCost_le_iff hu).mpr ⟨D,hd,hc,safe _ he⟩


theorem trimCost_zero_iff (hu : ∀ i, Monotone (u i)) :
    trimCost u Z B = 0 ↔ Safe u Z B := by
  rw [← Nat.le_zero, trimCost_le_iff hu]
  constructor
  · rintro ⟨D,_,hc,h⟩
    have : D = ∅ := (ncard_eq_zero (by toFinite_tac)).mp (by omega)
    simpa [this] using h
  · exact fun h ↦ ⟨∅,empty_subset _,by simp,by simpa⟩

/-- The optimal bound is attained by one and the same function on all bundles. -/
theorem trimCost_iff_certificate (hu : ∀ i, Monotone (u i)) :
    trimCost u Z B ≤ k ↔ ∃ (w : Set G → ℕ) (b : ℕ),
      Super w ∧ Drops w b ∧ (∀ T, w T ≤ b → Safe u Z T) ∧ w B ≤ b + k := by
  constructor
  · intro h
    exact ⟨_,0,trimCost_super hu Z,trimCost_drops hu Z,
      fun _ ht ↦ (trimCost_zero_iff hu).mp (by omega),by simpa⟩
  · rintro ⟨w,b,_,step,safe,h⟩
    exact (trimCost_le_excess hu safe step B).trans (by omega)

omit [Finite G] in
private lemma charge {w : Set G → ℕ} (sup : Super w) (hx : Feasible Y)
    {a : I → ℕ} (cost : ∀ i, a i ≤ w (Y i)) (s : Finset I) (T : Set G)
    (hd : ∀ i ∈ s, Y i ⊆ T) : (∑ i ∈ s, a i) ≤ w T := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs := hd i (by simp)
    have hr := ih (T \ Y i) (by
      intro j hj x h
      exact ⟨hd j (by simp [hj]) h,fun e ↦ hi (hx h e ▸ hj)⟩)
    have h := sup (Y i) (T \ Y i) (by rw [disjoint_left]; grind)
    rw [show Y i ∪ (T \ Y i) = T by grind] at h
    exact (Nat.add_le_add (cost i) hr).trans h


/-- Each target can use a different cost function. The conclusion holds for
every feasible improvement, even if it is only a partial allocation. -/
theorem cost_transfer [Fintype I] (hu : ∀ i, Monotone (u i))
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i)) (j : I)
    {w : Set G → ℕ} (sup : Super w) (step : Drops w b)
    (safe : ∀ T, w T ≤ b → Safe u Z T) (a : I → ℕ)
    (need : ∀ i T, u i (Z i) ≤ u i T → a i ≤ w T) :
    trimCost u Y (Y j) ≤ w univ + a j - (∑ i, a i) - b := by
  classical
  have hc := charge sup hy (fun i ↦ need i _ (hv i)) (Finset.univ.erase j) (Y j)ᶜ
    (fun i hi _ e f ↦ (Finset.mem_erase.mp hi).1 (hy e f))
  have h := sup (Y j) (Y j)ᶜ disjoint_compl_right
  rw [union_compl_self] at h
  have hs := Finset.sum_erase_add _ a (Finset.mem_univ j)
  have safe' : ∀ T, w T ≤ b → Safe u Y T :=
    fun T ht i ↦ (safe T ht i).trans (hv i)
  exact (trimCost_le_excess hu safe' step _).trans (by omega)

/-- Superadditive costs turn agents' utility floors into a deletion budget. -/
theorem cost_bound [Fintype I] [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hz : Feasible Z) {w : Set G → ℕ} (sup : Super w) (step : Drops w b)
    (safe : ∀ T, w T ≤ b → Safe u Z T) (a : I → ℕ)
    (need : ∀ i T, u i (Z i) ≤ u i T → a i ≤ w T)
    (total : ∀ j, w univ + a j ≤ (∑ i, a i) + (b + k)) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  obtain ⟨X,hx,ha,hp,hv⟩ := extend hu hz
  have hm := fun i ↦ (hu i).monotone
  refine ⟨X,hx,ha,hp,(uniform_iff_trimCost hm).mpr fun j ↦ ?_⟩
  have := total j
  exact (cost_transfer hm hx hv j sup step safe a need).trans (by omega)


/-- One high good costs as much as b + 1 ordinary goods. -/
noncomputable def tier (H : Set G) (b : ℕ) (T : Set G) : ℕ :=
  T.ncard + b * (T ∩ H).ncard

lemma tier_super (H : Set G) (b : ℕ) : Super (tier H b) := by
  intro A B hd
  have hi : Disjoint (A ∩ H) (B ∩ H) := hd.mono inter_subset_left inter_subset_left
  unfold tier
  rw [ncard_union_eq hd, union_inter_distrib_right, ncard_union_eq hi, Nat.mul_add]
  omega

lemma tier_drops (H : Set G) (b : ℕ) : Drops (tier H b) b := by
  intro T ht
  obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp (show T ≠ ∅ by
    rintro rfl
    simp [tier] at ht)
  refine ⟨x,hx,?_⟩
  have := Nat.mul_le_mul_left b (ncard_le_ncard
    (show (T \ {x}) ∩ H ⊆ T ∩ H by grind))
  unfold tier
  rw [ncard_sdiff_singleton_of_mem hx]
  have := (ncard_pos (s := T) (by toFinite_tac)).mpr ⟨x,hx⟩
  omega

lemma tier_le_iff {H T : Set G} :
    tier H b T ≤ b ↔ T ⊆ Hᶜ ∧ T.ncard ≤ b := by
  unfold tier
  constructor
  · intro h
    refine ⟨fun x hx e ↦ ?_,by omega⟩
    have hp := (ncard_pos (s := T) (by toFinite_tac)).mpr ⟨x,hx⟩
    have hp' : 1 ≤ (T ∩ H).ncard :=
      (ncard_pos (s := T ∩ H) (by toFinite_tac)).mpr ⟨x,hx,e⟩
    have := Nat.mul_le_mul_left b hp'
    omega
  · rintro ⟨hs,h⟩
    rw [show T ∩ H = ∅ by grind]
    simpa

/-- A high good or at least b + 1 ordinary goods must go to each agent. -/
theorem tier_bound [Finite I] [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hz : Feasible Z) (H : Set G)
    (floor : ∀ i T, T ⊆ Hᶜ → T.ncard ≤ b → u i T < u i (Z i))
    (total : Nat.card G + b * H.ncard + 1 ≤ Nat.card I * (b + 1) + k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  let := Fintype.ofFinite I
  have low (T : Set G) (ht : tier H b T ≤ b) (i : I) : u i T < u i (Z i) :=
    floor i T (tier_le_iff.mp ht).1 (tier_le_iff.mp ht).2
  refine cost_bound hu hz (tier_super H b) (tier_drops H b)
    (fun T ht i ↦ (low T ht i).le) (fun _ ↦ b + 1) ?_ ?_
  · intro i T hi
    exact Nat.lt_of_not_ge fun h ↦ (low T h i).not_ge hi
  · intro j
    simp [tier,ncard_univ]
    rw [Nat.card_eq_fintype_card (α := I)] at total
    omega


/-- At m = n + q, let h agents receive ordinary blocks, and match the rest
to distinguished goods. The admissible interval is b h ≤ q < b h + k. -/
theorem tier_split [Finite I] [Nonempty I] {q : ℕ}
    (hu : ∀ i, StrictMono (u i)) (hm : Nat.card G = Nat.card I + q)
    (S : Set I) (H : Set G) (p : S ≃ H)
    (lower : b * Sᶜ.ncard ≤ q) (upper : q < b * Sᶜ.ncard + k)
    (high : ∀ i : S, ∀ T, T ⊆ Hᶜ → T.ncard ≤ b → u i.val T < u i.val {(p i).val})
    (low : ∀ i ∉ S, ∀ T, T ⊆ Hᶜ → T.ncard ≤ b →
      ∀ L, L ⊆ Hᶜ → L.ncard = b + 1 → u i T < u i L) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  have he : S.ncard = H.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr p
  have hs := ncard_add_ncard_compl S
  have hh := ncard_add_ncard_compl H
  have enough : Nat.card ((↥Sᶜ) × Fin (b + 1)) ≤ Nat.card (↥Hᶜ) := by
    rw [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
      Nat.mul_comm,Nat.add_mul,one_mul]
    omega
  let := Fintype.ofFinite (↥Sᶜ)
  let := Fintype.ofFinite (↥Hᶜ)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Nat.card_eq_fintype_card] using enough :
      Fintype.card ((↥Sᶜ) × Fin (b + 1)) ≤ Fintype.card (↥Hᶜ))
  let g (i : ↥Sᶜ) (t : Fin (b + 1)) := (f (i,t)).val
  have dis (i : ↥Sᶜ) : range (g i) ⊆ Hᶜ := by
    rintro _ ⟨t,rfl⟩
    exact (f (i,t)).property
  let Z (i : I) := if h : i ∈ S then ({(p ⟨i,h⟩).val} : Set G) else range (g ⟨i,h⟩)
  have hz : Feasible Z := by
    intro i j x hi hj
    unfold Z at hi hj
    split at hi <;> split at hj
    · simp only [mem_singleton_iff] at hi hj
      exact congrArg Subtype.val (p.injective (Subtype.ext (hi.symm.trans hj)))
    · obtain rfl := mem_singleton_iff.mp hi
      exact False.elim (dis _ hj (Subtype.property _))
    · obtain rfl := mem_singleton_iff.mp hj
      exact False.elim (dis _ hi (Subtype.property _))
    · obtain ⟨t,rfl⟩ := hi
      obtain ⟨s,e⟩ := hj
      exact congrArg (fun z ↦ z.1.val) (f.injective (Subtype.ext e.symm))
  refine tier_bound (b := b) hu hz H ?_ ?_
  · intro i T ht hc
    unfold Z
    split
    · rename_i hi
      exact high ⟨i,hi⟩ T ht hc
    · rename_i hi
      have hin : Function.Injective (g ⟨i,hi⟩) :=
        fun _ _ e ↦ congrArg Prod.snd (f.injective (Subtype.ext e))
      exact low i hi T ht hc _ (dis _) (by rw [ncard_range_of_injective hin,Nat.card_fin])
  · have hx := congrArg (fun t ↦ b * t) hs
    rw [Nat.mul_add,he] at hx
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (Nat.card I) b]
    omega

end FairMany
