module

public import LeanSmallProblems.FairCost
import Mathlib.Tactic.Linarith
public import LeanSmallProblems.FairTwoExtra

/-! A growing unconditional surplus for common deletions and Pareto optimality. -/

@[expose] public section
namespace FairMany
open Set Function

namespace Growing

variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I]
  {u : I → Set G → R} {X Y Z : I → Set G} {i : I} {x : G} {d k : ℕ}

def Big (Z : I → Set G) := {i | (Z i).ncard ≠ 1}

def Free (Z : I → Set G) := {x | ∀ i, x ∉ Z i}

/-- Multi-item bundles use only goods strictly below every agent's current value. -/
structure Good (u : I → Set G → R) (Z : I → Set G) : Prop where
  alloc : Feasible Z
  ne : ∀ i, (Z i).Nonempty
  proper : ∀ i ∈ Big Z, ∀ A, A ⊂ Z i → Safe u Z A
  low : ∀ i ∈ Big Z, ∀ x ∈ Z i, ∀ j, u j {x} < u j (Z j)

structure Best (u : I → Set G → R) (Z : I → Set G) : Prop extends Good u Z where
  opt : ∀ Y, Good u Y → (∀ i, u i (Z i) ≤ u i (Y i)) →
    (∀ i, u i (Y i) ≤ u i (Z i)) ∧ (Big Y ⊆ Big Z → Big Z ⊆ Big Y)

theorem best_exists (u : I → Set G → R) (hm : Nat.card I ≤ Nat.card G) :
    ∃ Z, Best u Z := by
  classical
  obtain ⟨f,_,hf,_⟩ := pool_exists u hm
  let W := fun Y : I → Set G ↦ fun i ↦ u i (Y i)
  have init : Good u (fun i ↦ {f i}) := by
    refine ⟨?_,by simp,by simp [Big],by simp [Big]⟩
    intro i j x hx hy
    exact hf ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy))
  obtain ⟨A,ha,hm⟩ := Set.Finite.exists_maximalFor W {Y | Good u Y}
    (by toFinite_tac) ⟨_,init⟩
  obtain ⟨Z,⟨hz,he⟩,hl⟩ := Set.Finite.exists_minimalFor Big
    {Y | Good u Y ∧ W A ≤ W Y} (by toFinite_tac) ⟨A,ha,le_rfl⟩
  refine ⟨Z,hz,?_⟩
  intro Y hy hv
  have h : W A ≤ W Y := le_trans he hv
  exact ⟨le_trans (hm (j := Y) hy h) he,fun t ↦ hl (j := Y) ⟨hy,h⟩ t⟩

omit [Finite I] [Finite G] in
lemma replace (hz : Good u Z) (i : I) (B : Set G) (free : B ⊆ Free Z)
    (ne : B.Nonempty) (proper : B.ncard ≠ 1 → ∀ A, A ⊂ B → Safe u Z A) (gain : u i (Z i) ≤ u i B)
    (low : B.ncard ≠ 1 → ∀ x ∈ B, ∀ j, u j {x} < u j (Z j)) :
    ∃ Y, Good u Y ∧ (∀ j, u j (Z j) ≤ u j (Y j)) ∧ Y i = B ∧
      ∀ j, j ≠ i → Y j = Z j := by
  classical
  let Y := update Z i B
  have yi : Y i = B := by simp [Y]
  have yo (j) (hj : j ≠ i) : Y j = Z j := by simp [Y,hj]
  have hv (j) : u j (Z j) ≤ u j (Y j) := by
    by_cases h : j = i
    · subst j; rwa [yi]
    rw [yo j h]
  refine ⟨Y,⟨?_,?_,?_,?_⟩,hv,yi,yo⟩
  · intro j l x hx hy
    by_cases hj : j = i <;> by_cases hl : l = i
    · exact hj.trans hl.symm
    · rw [hj,yi] at hx
      exact False.elim (free hx l (yo l hl ▸ hy))
    · rw [hl,yi] at hy
      exact False.elim (free hy j (yo j hj ▸ hx))
    · exact hz.alloc (yo j hj ▸ hx : x ∈ Z j) (yo l hl ▸ hy : x ∈ Z l)
  · intro j; by_cases h : j = i
    · rwa [h,yi]
    rw [yo j h]; exact hz.ne j
  · intro j hj A ha l
    change (Y j).ncard ≠ 1 at hj
    by_cases h : j = i
    · rw [h,yi] at ha hj
      exact (proper hj A ha l).trans (hv l)
    rw [yo j h] at ha hj
    exact (hz.proper j hj A ha l).trans (hv l)
  · intro j hj x hx l
    change (Y j).ncard ≠ 1 at hj
    by_cases h : j = i
    · rw [h,yi] at hx hj
      exact (low hj x hx l).trans_le (hv l)
    rw [yo j h] at hx hj
    exact (hz.low j hj x hx l).trans_le (hv l)

/-- The agents in T hold singletons that can each be freed separately. -/
def Mobile (u : I → Set G → R) (Z : I → Set G) (T : Set I) : Prop :=
  Disjoint T (Big Z) ∧ ∀ i ∈ T, ∃ Y, Good u Y ∧ Big Y = Big Z ∧
    (∀ j, u j (Y j) = u j (Z j)) ∧ (∀ j ∉ T, Y j = Z j) ∧ Z i ⊆ Free Y

omit [Finite G] in
lemma Best.pool (hz : Best u Z) :
    ∃ T, Disjoint T (Big Z) ∧
      ∀ x, (∀ i, i ∉ Big Z → i ∉ T → x ∉ Z i) →
        (∀ i, u i {x} ≤ u i (Z i)) ∧ (∀ i ∉ T, u i {x} < u i (Z i)) := by
  classical
  obtain ⟨T,ht,hm⟩ := Set.Finite.exists_maximalFor id {T | Mobile u Z T}
    (by toFinite_tac) ⟨∅,by simp [Mobile]⟩
  change Mobile u Z T at ht
  refine ⟨T,ht.1,?_⟩
  intro x hx
  by_cases h : ∃ i ∈ Big Z, x ∈ Z i
  · obtain ⟨i,hi,he⟩ := h
    exact ⟨fun j ↦ (hz.low i hi x he j).le,fun j _ ↦ hz.low i hi x he j⟩
  have move : ∃ Y, Good u Y ∧ Big Y = Big Z ∧ (∀ j, u j (Y j) = u j (Z j)) ∧
      (∀ j ∉ T, Y j = Z j) ∧ x ∈ Free Y := by
    by_cases f : x ∈ Free Z
    · exact ⟨Z,hz.toGood,rfl,fun _ ↦ rfl,fun _ _ ↦ rfl,f⟩
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at f
    obtain ⟨i,hi⟩ := f
    have hit : i ∈ T := by_contradiction fun hn ↦ hx i (fun hb ↦ h ⟨i,hb,hi⟩) hn hi
    obtain ⟨Y,hy,hb,he,ho,hf⟩ := ht.2 i hit
    exact ⟨Y,hy,hb,he,ho,hf hi⟩
  obtain ⟨Y,hy,hb,he,ho,hf⟩ := move
  have swap (i) (hi : u i (Z i) ≤ u i {x}) : u i {x} ≤ u i (Z i) ∧ i ∈ T := by
    obtain ⟨A,ha,hv,ai,ao⟩ := replace hy i {x} (singleton_subset_iff.mpr hf)
      (by simp) (by simp) (by rwa [he]) (by simp)
    have val (j) : u j (Z j) ≤ u j (A j) := by rw [← he j]; exact hv j
    obtain ⟨le,rev⟩ := hz.opt A ha val
    have eq : Big A = Big Z := by
      suffices sub : Big A ⊆ Big Z from Subset.antisymm sub (rev sub)
      intro j hj
      have hn : j ≠ i := by rintro rfl; simp [Big,ai] at hj
      rw [← hb]; change (Y j).ncard ≠ 1; rw [← ao j hn]; exact hj
    have ns : i ∉ Big Z := by rw [← eq]; simp [Big,ai]
    refine ⟨by rw [← ai]; exact le i,?_⟩
    by_contra hn
    have ext : Mobile u Z (insert i T) := by
      refine ⟨disjoint_left.mpr ?_,?_⟩
      · rintro j (rfl | hj) hbig
        · exact ns hbig
        exact disjoint_left.mp ht.1 hj hbig
      rintro j (rfl | hj)
      · refine ⟨A,ha,eq,fun l ↦ le_antisymm (le l) (val l),?_,?_⟩
        · intro l hl
          rw [ao l (fun e ↦ hl (.inl e)),ho l (fun h ↦ hl (.inr h))]
        intro y hy' l hl
        rw [← ho _ hn] at hy'
        by_cases e : l = j
        · rw [e,ai,mem_singleton_iff] at hl
          exact hf j (hl ▸ hy')
        exact e (hy.alloc (ao l e ▸ hl : y ∈ Y l) hy')
      obtain ⟨B,hg,be,bv,bo,bf⟩ := ht.2 j hj
      exact ⟨B,hg,be,bv,fun l hl ↦ bo l (fun h ↦ hl (.inr h)),bf⟩
    exact hn ((show insert i T ⊆ T from hm ext (subset_insert i T)) (mem_insert _ _))
  exact ⟨fun i ↦ le_of_not_gt fun e ↦ e.not_ge (swap i e.le).1,
    fun i hi ↦ lt_of_not_ge fun e ↦ hi (swap i e).2⟩

def Items (Z : I → Set G) (S : Set I) : Set G := {x | ∃ i ∈ S, x ∈ Z i}

omit [Finite G] in
lemma count (Z : I → Set G) (S : Set I) (b : ℕ) (h : ∀ i ∈ S, (Z i).ncard ≤ b) :
    (Items Z S).ncard ≤ S.ncard * b := by
  classical
  induction S, show S.Finite by toFinite_tac using Set.Finite.induction_on with
  | empty => simp [Items]
  | @insert i S hi _ ih =>
    have he : Items Z (insert i S) = Z i ∪ Items Z S := by ext; simp [Items]
    rw [he,ncard_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm (_ * _)]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (h i (mem_insert _ _))
      (ih fun j hj ↦ h j (.inr hj)))

/-- Add one distinct unused good to each member of D. -/
lemma boost (hz : Feasible Z) (hu : ∀ i, StrictMono (u i)) (D : Set I)
    (hd : D.ncard ≤ (Free Z).ncard) :
    ∃ Y, Feasible Y ∧ (∀ i, u i (Z i) ≤ u i (Y i)) ∧
      (∀ i ∈ D, u i (Z i) < u i (Y i)) ∧ (∀ i ∉ D, Y i = Z i) ∧
      ∀ i ∈ D, ∃ x ∈ Free Z, Y i = insert x (Z i) := by
  classical
  let := Fintype.ofFinite (↥D)
  let := Fintype.ofFinite (↥(Free Z))
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le
    (by simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using hd :
      Fintype.card (↥D) ≤ Fintype.card (↥(Free Z)))
  let Y (i : I) := if h : i ∈ D then insert (f ⟨i,h⟩).val (Z i) else Z i
  have gain (i) (hi : i ∈ D) : u i (Z i) < u i (Y i) := by
    simp only [Y,dite_eq_left hi]
    exact hu i (ssubset_insert ((f ⟨i,hi⟩).property i))
  have out (i) (hi : i ∉ D) : Y i = Z i := by simp [Y,hi]
  refine ⟨Y,?_,?_,gain,out,fun i hi ↦ ⟨_,(f ⟨i,hi⟩).property,by simp [Y,hi]⟩⟩
  · have mem (i x) (h : x ∈ Y i) : x ∈ Z i ∨ ∃ hi : i ∈ D, x = (f ⟨i,hi⟩).val := by
      unfold Y at h
      split at h
      · exact (mem_insert_iff.mp h).elim (fun e ↦ .inr ⟨by assumption,e⟩) Or.inl
      exact .inl h
    intro i j x hi hj
    rcases mem i x hi with e | ⟨h,rfl⟩ <;> rcases mem j _ hj with g | ⟨l,he⟩
    · exact hz e g
    · exact False.elim ((f ⟨j,l⟩).property i (he ▸ e))
    · exact False.elim ((f ⟨i,h⟩).property j g)
    · exact congrArg Subtype.val (f.injective (Subtype.ext he))
  · intro i
    by_cases h : i ∈ D
    · exact (gain i h).le
    rw [out i h]

/-- Each agent consumes at least one unit, and agents outside L consume two. -/
lemma weight_bound (hy : Feasible Y) (H : Set G) (L : Set I)
    (hne : ∀ i, (Y i).Nonempty)
    (hs : ∀ i ∉ L, ∀ x ∉ H, Y i ≠ {x}) (j : I) :
    (Y j).ncard + (Y j ∩ H).ncard + Nat.card I + Lᶜ.ncard ≤
      Nat.card G + H.ncard + 2 := by
  classical
  let := Fintype.ofFinite I
  let a (i : I) : ℕ := 1 + if i ∈ Lᶜ then 1 else 0
  have need (i) : a i ≤ tier H 1 (Y i) := by
    have hn := (ncard_pos (s := Y i) (by toFinite_tac)).mpr (hne i)
    by_cases h : i ∈ Lᶜ
    · simp only [a,ite_eq_left h]
      apply Nat.lt_of_not_ge
      intro e
      obtain ⟨sub,hc⟩ := tier_le_iff.mp e
      obtain ⟨x,hx⟩ := ncard_eq_one.mp (show (Y i).ncard = 1 by omega)
      exact hs i h x (sub (by simp [hx])) hx
    · simp only [a,ite_eq_right h,tier]; omega
  have sum : ∑ i, a i = Nat.card I + Lᶜ.ncard := by
    have eq : Finset.univ.filter (fun i ↦ i ∈ Lᶜ) = (show Lᶜ.Finite by toFinite_tac).toFinset :=
      by ext; simp
    simp only [a,Finset.sum_add_distrib,← Finset.sum_filter,eq]
    rw [ncard_eq_toFinset_card Lᶜ]
    simp [Nat.card_eq_fintype_card]
  have hc := charge (tier_super H 1) hy need (Finset.univ.erase j) (Y j)ᶜ
    (fun i hi _ e f ↦ (Finset.mem_erase.mp hi).1 (hy e f))
  have ht := tier_super H 1 (Y j) (Y j)ᶜ disjoint_compl_right
  rw [union_compl_self] at ht
  have h := (Nat.add_le_add_left hc (tier H 1 (Y j))).trans ht
  simp only [tier,univ_inter,ncard_univ,one_mul] at h
  have hj : a j ≤ 2 := by unfold a; split <;> omega
  have es := Finset.sum_erase_add _ a (Finset.mem_univ j)
  omega

omit [Finite I] in
lemma quiet (hz : Best u Z) (hs : ∀ x ∈ Free Z, ∀ i, u i {x} < u i (Z i))
    (hu : ∀ i, StrictMono (u i)) : Safe u Z (Free Z) := by
  by_contra bad
  obtain ⟨A,⟨ha,h⟩,minimal⟩ := Set.Finite.exists_minimalFor id
    {B | B ⊆ Free Z ∧ ¬ Safe u Z B} (by toFinite_tac) ⟨Free Z,Subset.rfl,bad⟩
  have proper (B) (hb : B ⊂ A) : Safe u Z B :=
    by_contradiction fun hn ↦ hb.2 (minimal (j := B) ⟨hb.1.trans ha,hn⟩ hb.1)
  unfold Safe at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have ne : A.Nonempty := Set.ne_empty_iff_nonempty.mp (by
    rintro rfl; exact hi.not_ge ((hu i).monotone (empty_subset _)))
  obtain ⟨Y,hy,hv,he,_⟩ := replace hz.toGood i A ha ne (fun _ ↦ proper) hi.le
    (fun _ x hx ↦ hs x (ha hx))
  exact hi.not_ge (by rw [← he]; exact (hz.opt Y hy hv).1 i)

def Rigid (Z : I → Set G) (T : Set I) := Items Z (T ∪ Big Z)ᶜ

lemma estimate {T D : Set I} (ht : Disjoint T (Big Z)) (hd : D ⊆ T)
    (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (up : ∀ i ∈ D, u i (Z i) < u i (Y i))
    (weak : ∀ x ∉ Rigid Z T, ∀ i, u i {x} ≤ u i (Z i))
    (strict : ∀ x ∉ Rigid Z T, ∀ i ∉ T, u i {x} < u i (Z i))
    (hm : Nat.card G = Nat.card I + k + d) (j : I) :
    (Y j).ncard + (Y j ∩ Rigid Z T).ncard + (Big Z).ncard + D.ncard ≤ k + d + 2 := by
  have ne (i) : (Y i).Nonempty := by
    apply Set.ne_empty_iff_nonempty.mp
    intro e
    exact (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by simpa [e] using hv i)
  have sing (i) (hi : i ∉ T \ D) (x) (hx : x ∉ Rigid Z T) : Y i ≠ {x} := by
    intro e
    by_cases h : i ∈ T
    · exact (up i (by_contradiction fun a ↦ hi ⟨h,a⟩)).not_ge (by rw [e]; exact weak x hx i)
    exact (strict x hx i h).not_ge (by rw [← e]; exact hv i)
  have he := weight_bound hy _ _ ne sing j
  have card : (Rigid Z T).ncard ≤ (T ∪ Big Z)ᶜ.ncard := by
    simpa only [Rigid,Nat.mul_one] using count Z (T ∪ Big Z)ᶜ 1
      (fun i hi ↦ le_of_eq (not_not.mp (show i ∉ Big Z from fun e ↦ hi (.inr e))))
  have ht' := ncard_add_ncard_compl (T ∪ Big Z)
  rw [ncard_union_eq ht] at ht'
  have hl := ncard_add_ncard_compl (T \ D)
  have hc := ncard_inter_add_ncard_sdiff_eq_ncard T D
  rw [inter_eq_self_of_subset_right hd] at hc
  omega

/-- A nonempty set of movable singletons must be large, since otherwise
all of them can be upgraded inside the optimizing class. -/
lemma many {T : Set I} (hz : Best u Z) (hu : ∀ i, StrictMono (u i))
    (ht : Disjoint T (Big Z)) (nt : T.Nonempty)
    (strict : ∀ x ∉ Rigid Z T, ∀ i ∉ T, u i {x} < u i (Z i))
    (weak : ∀ x ∉ Rigid Z T, ∀ i, u i {x} ≤ u i (Z i)) :
    (Free Z).ncard < T.ncard := by
  by_contra! h
  obtain ⟨Y,hy,hv,up,out,ins⟩ := boost hz.alloc hu T h
  have he (i) (hi : i ∈ T) : (Z i).ncard = 1 :=
    not_not.mp (show i ∉ Big Z from disjoint_left.mp ht hi)
  have good : Good u Y := by
    refine ⟨hy,?_,?_,?_⟩
    · intro i; by_cases hi : i ∈ T
      · obtain ⟨x,_,e⟩ := ins i hi
        rw [e]; simp
      rw [out i hi]; exact hz.ne i
    · intro i hb A ha j
      by_cases hi : i ∈ T
      · obtain ⟨x,hx,e⟩ := ins i hi
        have size : (Y i).ncard = 2 := by rw [e,ncard_insert_of_notMem (hx i),he i hi]
        have le := ncard_lt_ncard ha
        by_cases ne : A.Nonempty
        · obtain ⟨y,ey⟩ := ncard_eq_one.mp (le_antisymm (by omega)
            ((ncard_pos (by toFinite_tac)).mpr ne))
          have mem : y ∈ Y i := ha.1 (by simp [ey])
          have ny : y ∉ Rigid Z T := by
            rintro ⟨l,hl,hyl⟩
            rw [e] at mem
            rcases mem with rfl | hm
            · exact hx l hyl
            exact hl (.inl (hz.alloc hm hyl ▸ hi))
          rw [ey]
          exact (weak y ny j).trans (hv j)
        rw [not_nonempty_iff_eq_empty.mp ne]
        exact (hu j).monotone (empty_subset _)
      change (Y i).ncard ≠ 1 at hb
      rw [out i hi] at hb ha
      exact (hz.proper i hb A ha j).trans (hv j)
    · intro i hb x hx j
      by_cases hi : i ∈ T
      · obtain ⟨y,fy,e⟩ := ins i hi
        have nx : x ∉ Rigid Z T := by
          rintro ⟨l,hl,hxl⟩
          rw [e] at hx
          rcases hx with rfl | hm
          · exact fy l hxl
          exact hl (.inl (hz.alloc hm hxl ▸ hi))
        by_cases hj : j ∈ T
        · exact (weak x nx j).trans_lt (up j hj)
        exact (strict x nx j hj).trans_le (hv j)
      change (Y i).ncard ≠ 1 at hb
      rw [out i hi] at hb hx
      exact (hz.low i hb x hx j).trans_le (hv j)
  obtain ⟨i,hi⟩ := nt
  exact (up i hi).not_ge ((hz.opt Y good hv).1 i)

/-- In a failing bundle of size k+r, at most r goods come from any one
initial block. An intersection of size r+1 would leave a safe r-subset. -/
lemma overlap (hz : Good u Z) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    {B : Set G} (bad : ¬ ∃ D ⊆ B, D.ncard ≤ k ∧ Safe u Y (B \ D)) :
    (B ∩ Items Z (Big Z)).ncard ≤ (Big Z).ncard * (B.ncard - k) ∧
    ((B ∩ Items Z (Big Z)).ncard = (Big Z).ncard * (B.ncard - k) →
      Items Z (Big Z) ⊆ B) := by
  let W (i) := B ∩ Z i
  have eq : B ∩ Items Z (Big Z) = Items W (Big Z) := by
    ext; simp only [Items,W,mem_inter_iff,mem_ofPred_eq]; grind
  rw [eq]
  have localBound (i) (hi : i ∈ Big Z) :
      (W i).ncard ≤ B.ncard - k ∧ ((W i).ncard = B.ncard - k → Z i ⊆ B) := by
    suffices aux : ∀ A ⊆ W i, A.ncard = B.ncard - k → Z i ⊆ A by
      constructor
      · by_contra! h
        obtain ⟨A,ha,_,hc⟩ := exists_subset_ncard_eq h.le
        have := ncard_le_ncard (show W i ⊆ A from inter_subset_right.trans (aux _ ha hc))
        omega
      · exact fun e ↦ (aux _ Subset.rfl e).trans inter_subset_left
    intro A ha hc
    by_contra hn
    have sub : A ⊆ B := ha.trans inter_subset_left
    have lt : A ⊂ Z i := ⟨ha.trans inter_subset_right,hn⟩
    apply bad
    refine ⟨B \ A,sdiff_subset,?_,?_⟩
    · have := ncard_inter_add_ncard_sdiff_eq_ncard B A
      rw [inter_eq_self_of_subset_right sub] at this
      omega
    rw [show B \ (B \ A) = A by grind]
    exact fun l ↦ (hz.proper i hi A lt l).trans (hv l)
  refine ⟨count W _ _ (fun i hi ↦ (localBound i hi).1),?_⟩
  rintro h x ⟨i,hi,hx⟩
  apply (localBound i hi).2 _ hx
  have sub : Items W (Big Z) ⊆ W i ∪ Items W (Big Z \ {i}) := by
    rintro y ⟨j,hj,hy⟩
    by_cases e : j = i
    · exact .inl (e ▸ hy)
    exact .inr ⟨j,⟨hj,e⟩,hy⟩
  have c := count W (Big Z \ {i}) (B.ncard - k) (fun j hj ↦ (localBound j hj.1).1)
  have le := (ncard_le_ncard sub).trans (ncard_union_le _ _)
  have e : (Big Z).ncard = (Big Z \ {i}).ncard + 1 := by
    rw [ncard_sdiff_singleton_of_mem hi]
    have := (ncard_pos (s := Big Z) (by toFinite_tac)).mpr ⟨i,hi⟩
    omega
  rw [e,Nat.add_mul,one_mul] at h
  have := (localBound i hi).1
  omega

/-- Bound goods outside all initial blocks even when mobile singletons
can move to initially unused goods. -/
lemma outside (hu : ∀ i, StrictMono (u i)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ i, u i (Z i) ≤ u i (Y i))
    (hm : Nat.card G = Nat.card I + k + d) (j : I) :
    (Y j).ncard + (Y j \ Items Z (Big Z)).ncard + (Big Z).ncard ≤
      k + d + 2 + (Free Z).ncard ∧
    (Y j \ Items Z (Big Z)).ncard + (Big Z).ncard ≤ Nat.card I + (Free Z).ncard := by
  have ne (i) : (Y i).Nonempty := by
    apply Set.ne_empty_iff_nonempty.mp
    intro e
    exact (hu i (empty_ssubset.mpr (hz.ne i))).not_ge (by simpa [e] using hv i)
  let Q := Items Z (Big Z)
  have sing (i) (_ : i ∉ (∅ : Set I)) (x) (hx : x ∉ Qᶜ) : Y i ≠ {x} := by
    obtain ⟨l,hl,hxl⟩ := (show x ∈ Q from not_not.mp hx)
    intro e
    exact (hz.low l hl x hxl i).not_ge (by rw [← e]; exact hv i)
  have he := weight_bound hy _ _ ne sing j
  rw [compl_empty,ncard_univ,← sdiff_eq] at he
  have sub : Qᶜ ⊆ Free Z ∪ Items Z (Big Z)ᶜ := by
    intro x hx
    by_cases h : x ∈ Free Z
    · exact .inl h
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at h
    obtain ⟨i,hi⟩ := h
    exact .inr ⟨i,fun hb ↦ hx ⟨i,hb,hi⟩,hi⟩
  have c := (ncard_le_ncard sub).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add_left (count Z (Big Z)ᶜ 1 (fun i hi ↦ le_of_eq (not_not.mp hi)))
      (Free Z).ncard))
  rw [Nat.mul_one] at c
  have := ncard_add_ncard_compl (Big Z)
  have := ncard_le_ncard (show Y j \ Q ⊆ Qᶜ from fun _ h ↦ h.2)
  unfold Q at *
  constructor <;> omega

omit [Finite G] in
lemma rigid_size (Z : I → Set G) (T : Set I) :
    (Rigid Z T).ncard + (Big Z).ncard ≤ Nat.card I := by
  have c := count Z (T ∪ Big Z)ᶜ 1 (fun i hi ↦ le_of_eq
    (not_not.mp (show i ∉ Big Z from fun e ↦ hi (.inr e))))
  rw [Nat.mul_one] at c
  have := ncard_add_ncard_compl (T ∪ Big Z)
  have := ncard_le_ncard (show Big Z ⊆ T ∪ Big Z from subset_union_right)
  unfold Rigid
  omega

/-- If a target meets the safe unused pool, no other agent can rely
only on the pool. With two or more initial blocks, at least one of
their goods must therefore be allocated outside the target. -/
lemma not_all (hu : ∀ i, StrictMono (u i)) (hy : Feasible Y)
    (value : ∀ i, u i (Z i) ≤ u i (Y i)) (hs : Safe u Z (Free Z))
    (many : 2 ≤ (Big Z).ncard) (j : I) (meet : (Y j ∩ Free Z).Nonempty) :
    ¬ Items Z (Big Z) ⊆ Y j := by
  classical
  intro all
  obtain ⟨x,hx,hf⟩ := meet
  let S := ({j} : Set I)ᶜ
  have pick (l : S) : (Y l.val ∩ Rigid Z ∅).Nonempty := by
    by_contra h
    have sub : Y l.val ⊆ Free Z := by
      intro y hy' i hi
      by_cases hb : i ∈ Big Z
      · exact l.property (hy hy' (all ⟨i,hb,hi⟩))
      exact h ⟨y,hy',i,by simp [hb],hi⟩
    have lt : Y l.val ⊂ Free Z := ⟨sub,fun he ↦ l.property (hy (he hf) hx)⟩
    exact (hu l.val lt).not_ge ((hs l.val).trans (value l.val))
  choose f hf using pick
  have inj : Injective f := fun i l e ↦ Subtype.ext (hy (hf i).1 (e.symm ▸ (hf l).1))
  have c := ncard_le_ncard (show range f ⊆ Rigid Z ∅ from
    range_subset_iff.mpr (fun i ↦ (hf i).2))
  rw [ncard_range_of_injective inj,Nat.card_coe_set_eq] at c
  have h : 1 + S.ncard = Nat.card I := by
    simpa only [ncard_singleton] using ncard_add_ncard_compl ({j} : Set I)
  have := rigid_size Z ∅
  omega

/-- Main counting argument, phrased for any bound on products with fixed sum. -/
theorem exact [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (hm : Nat.card G = Nat.card I + k + d)
    (hdk : d + 1 ≤ k)
    (hk : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + 1) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  obtain ⟨Z,hz⟩ := best_exists u (by omega)
  obtain ⟨T,ht,hp⟩ := hz.pool
  have pool (x) (hx : x ∉ Rigid Z T) := hp x
    (fun i hi h' e ↦ hx ⟨i,by simp [hi,h'],e⟩)
  have weak (x) (hx : x ∉ Rigid Z T) := (pool x hx).1
  have strict (x) (hx : x ∉ Rigid Z T) := (pool x hx).2
  have choose : ∃ D ⊆ T, D.ncard ≤ (Free Z).ncard ∧
      (T = ∅ ∨ D.ncard = (Free Z).ncard) := by
    rcases T.eq_empty_or_nonempty with e | nt
    · exact ⟨∅,empty_subset _,by simp,.inl e⟩
    have lt := many hz hu ht nt strict weak
    obtain ⟨D,hs,_,hc⟩ := exists_subset_ncard_eq lt.le
    exact ⟨D,hs,hc.le,.inr hc⟩
  obtain ⟨D,hd,dc,alt⟩ := choose
  obtain ⟨A,ha,hv,up,_⟩ := boost hz.alloc hu D dc
  obtain ⟨Y,hy,hy',po,vy⟩ := extend hu ha
  have value (i) := (hv i).trans (vy i)
  refine ⟨Y,hy,hy',po,fun j ↦ ?_⟩
  have est := estimate ht hd hu hz.toGood hy value
    (fun i hi ↦ (up i hi).trans_le (vy i)) weak strict hm j
  by_cases small : (Y j).ncard ≤ k
  · refine ⟨_,Subset.rfl,small,fun i ↦ ?_⟩
    rw [sdiff_self]
    exact (hu i).monotone (empty_subset _)
  by_cases mid : (Y j).ncard = k + 1
  · have ex : (Y j \ Rigid Z T).Nonempty := by
      have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Rigid Z T)
      exact (ncard_pos (by toFinite_tac)).mp (by omega)
    obtain ⟨x,hx,hn⟩ := ex
    refine ⟨Y j \ {x},sdiff_subset,?_,fun i ↦ ?_⟩
    · rw [ncard_sdiff_singleton_of_mem hx]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by grind]
    exact (weak x hn i).trans (value i)
  let r := (Y j).ncard - k
  have hr : 2 ≤ r := by unfold r; omega
  have total : (Y j).ncard = k + r := by unfold r; omega
  let t := d + 2 - ((Big Z).ncard + r)
  have slack : (Y j ∩ Rigid Z T).ncard + D.ncard ≤ t := by unfold t; omega
  let s := min t (Nat.card I - (Big Z).ncard)
  have cb := ncard_le_card (Big Z)
  have bound := hk ((Big Z).ncard + s) r (by unfold s; omega) hr (by unfold s t; omega)
  have cR := rigid_size Z T
  have cH := ncard_le_ncard (show Y j ∩ Rigid Z T ⊆ Rigid Z T from inter_subset_right)
  have left : (Y j ∩ Rigid Z T).ncard ≤ s := by unfold s; omega
  rw [Nat.add_mul] at bound
  have two := Nat.mul_le_mul_left s hr
  change ∃ E ⊆ Y j, E.ncard ≤ k ∧ Safe u Y (Y j \ E)
  by_contra bad
  obtain ⟨o,full⟩ := overlap hz.toGood value bad
  change (Y j ∩ Items Z (Big Z)).ncard ≤ (Big Z).ncard * r at o
  rcases alt with e | e
  · have safe := quiet hz (fun x hx i ↦ strict x
      (by rintro ⟨l,_,he⟩; exact hx l he) i (by simp [e])) hu
    have sub : Y j \ Free Z ⊆ (Y j ∩ Rigid Z T) ∪ (Y j ∩ Items Z (Big Z)) := by
      rintro x ⟨hx,hn⟩
      simp only [Free,mem_ofPred_eq,not_forall,not_not] at hn
      obtain ⟨i,hi⟩ := hn
      by_cases hb : i ∈ Big Z
      · exact .inr ⟨hx,i,hb,hi⟩
      exact .inl ⟨hx,i,by simp [e,hb],hi⟩
    have le := (ncard_le_ncard sub).trans (ncard_union_le _ _)
    have req : k < (Y j \ Free Z).ncard := by
      by_contra! w
      exact bad ⟨_,sdiff_subset,w,
        fun i ↦ ((hu i).monotone (show Y j \ (Y j \ Free Z) ⊆ Free Z by grind)).trans
          ((safe i).trans (value i))⟩
    have zero : s = 0 := by omega
    rw [zero,zero_mul] at bound
    have eq : (Y j ∩ Items Z (Big Z)).ncard = (Big Z).ncard * r := by omega
    have many' : 2 ≤ (Big Z).ncard := by
      by_contra! hn
      by_cases z : (Big Z).ncard = 0
      · rw [z,zero_mul] at eq; omega
      have e1 : (Big Z).ncard = 1 := by omega
      rw [e1,one_mul] at eq
      omega
    have meet : (Y j ∩ Free Z).Nonempty := by
      have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Free Z)
      exact (ncard_pos (by toFinite_tac)).mp (by omega)
    exact not_all hu hy value safe many' j meet (full eq)
  obtain ⟨out,out'⟩ := outside hu hz.toGood hy value hm j
  have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z (Big Z))
  have te : t + ((Big Z).ncard + r) = d + 2 := by unfold t; omega
  have cD := ncard_le_card (D ∪ Big Z)
  rw [ncard_union_eq (ht.mono_left hd)] at cD
  have le : (Y j \ Items Z (Big Z)).ncard ≤ s * 2 := by unfold s; omega
  omega

end Growing

variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I] [Nonempty I]
  {u : I → Set G → R} {d k : ℕ}

/-- A sufficient condition involving all three parameters. -/
theorem product_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hd : ∀ a r : ℕ, a ≤ Nat.card I → 2 ≤ r → a + r ≤ d + 2 → a * r ≤ k + 1)
    (hm : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  by_cases h : Nat.card G ≤ Nat.card I + k + 1
  · exact extra_goods hk h hu
  by_cases hn : 2 ≤ Nat.card I
  · let e := Nat.card G - (Nat.card I + k)
    have le : e ≤ d := by unfold e; omega
    have hd' := hd 2 e hn (by unfold e; omega) (by omega)
    refine Growing.exact (d := e) hu (by unfold e; omega) (by omega) ?_
    exact fun a r ha hr hc ↦ hd a r ha hr (by omega)
  have one : Nat.card I = 1 := by have := Nat.card_pos (α := I); omega
  have : Subsingleton I := (Nat.card_eq_one_iff_unique.mp one).1
  obtain ⟨X,hx,ha,hp,_⟩ := extend hu (Z := fun _ ↦ ∅) (by simp [Feasible])
  refine ⟨X,hx,ha,hp,fun j ↦ ⟨∅,empty_subset _,by simp,fun l ↦ ?_⟩⟩
  rw [sdiff_empty,Subsingleton.elim j l]

/-- The unconditional surplus over n+k grows on the order of √k. -/
theorem growing_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hd : (d + 2) ^ 2 / 4 ≤ k + 1) (hm : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  refine product_surplus hu hk ?_ hm
  intro a r _ _ le
  have hs := Nat.pow_le_pow_left le 2
  have sq : 4 * (a * r) ≤ (a + r) ^ 2 := by
    rcases le_total a r with h' | h'
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h'
      nlinarith
    · obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h'
      nlinarith
  omega

/-- For fixed small n, a linear gain over n+k. -/
theorem fixed_agents_surplus (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hn : 2 * Nat.card I ≤ d + 2)
    (hd : Nat.card I * (d + 2 - Nat.card I) ≤ k + 1)
    (hm : Nat.card G ≤ Nat.card I + k + d) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  refine product_surplus hu hk ?_ hm
  intro a r ha _ le
  let b := d + 2 - Nat.card I
  have eb : Nat.card I + b = d + 2 := by unfold b; omega
  have extra := Nat.mul_le_mul_left a (show a + r ≤ Nat.card I + b by omega)
  have diff := Nat.mul_le_mul_right (Nat.card I - a) (show a ≤ b by omega)
  change Nat.card I * b ≤ k + 1 at hd
  have eq : a + (Nat.card I - a) = Nat.card I := by omega
  nlinarith

/-- Closed form of the guarantee, not an assertion of sharpness. -/
def guaranteedGoods (n k : ℕ) : ℕ :=
  n + k + ((if n * n ≤ k + 1 then n + (k + 1) / n else Nat.sqrt (4 * k + 7)) - 2)

theorem guaranteed_goods (hu : ∀ i, StrictMono (u i)) (hk : 0 < k)
    (hm : Nat.card G ≤ guaranteedGoods (Nat.card I) k) :
    ∃ X, Feasible X ∧ (∀ x, ∃ i, x ∈ X i) ∧ Efficient u X ∧ UniformEF k u X := by
  unfold guaranteedGoods at hm
  split at hm
  · rename_i hn
    have p := Nat.card_pos (α := I)
    have ge := (Nat.le_div_iff_mul_le p).mpr hn
    refine fixed_agents_surplus hu hk (by omega) ?_ hm
    rw [show Nat.card I + (k + 1) / Nat.card I - 2 + 2 - Nat.card I =
      (k + 1) / Nat.card I by omega]
    exact Nat.mul_div_le _ _
  · refine growing_surplus hu hk ?_ hm
    have hs : 2 ≤ Nat.sqrt (4 * k + 7) := Nat.le_sqrt.mpr (by omega)
    rw [Nat.sub_add_cancel hs]
    have := Nat.sqrt_le' (4 * k + 7)
    omega

end FairMany
