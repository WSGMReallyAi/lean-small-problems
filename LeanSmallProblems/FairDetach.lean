module

public import LeanSmallProblems.FairCap

/-! Leave a slot open in the capped problem and lift through a matching
of distinguished goods. The final Pareto improvement may break the matching. -/

@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {B : Set G} {j : I} {s k r : ℕ}

omit [Finite I] [Finite G] in
lemma Capped.vacant (hz : Capped u Z r) (hy : Feasible Y)
    (hv : ∀ i, i ≠ j → u i (Z i) ≤ u i (Y i))
    (small : ∀ i, i ≠ j → (Y i).ncard ≤ r)
    (avoid : ∀ i, i ≠ j → Disjoint B (Y i)) (b : B.ncard ≤ r) :
    u j B ≤ u j (Z j) := by
  classical
  by_contra! h
  let X := update Y j B
  have rest (l : I) (e : l ≠ j) : X l = Y l := by simp [X,e]
  have xj : X j = B := by simp [X]
  have feas : Feasible X := by
    intro a l x ha hl
    by_cases e : a = j <;> by_cases f : l = j
    · exact e.trans f.symm
    · rw [e,xj] at ha; rw [rest l f] at hl
      exact False.elim (disjoint_left.mp (avoid l f) ha hl)
    · rw [f,xj] at hl; rw [rest a e] at ha
      exact False.elim (disjoint_left.mp (avoid a e) hl ha)
    · rw [rest a e] at ha; rw [rest l f] at hl; exact hy ha hl
  have ok (l) : (X l).ncard ≤ r ∧ u l (Z l) ≤ u l (X l) := by
    by_cases e : l = j
    · rw [e,xj]; exact ⟨b,h.le⟩
    rw [rest l e]; exact ⟨small l e,hv l e⟩
  exact h.not_ge (by rw [← xj]; exact hz.opt X feas (fun i ↦ (ok i).1) (fun i ↦ (ok i).2) j)

/-- Only the other agents must meet the reference utilities. An arbitrary
disjoint stock of k+s goods has a safe s-subset, even for the missing agent. -/
theorem Capped.gap_safe (hu : ∀ i, StrictMono (u i)) (hz : Capped u Z r)
    (n : 3 ≤ Nat.card I) (rk : r ≤ k) (budget : (Nat.card I - 1) * r ≤ k + 2)
    (hy : Feasible Y) (hv : ∀ i, i ≠ j → u i (Z i) ≤ u i (Y i))
    (sink : ∀ i, i ≠ j → u i (Y i) ≤ u i (Z i) → ∀ l, u i (Z l) ≤ u i (Z i))
    (size : (Y j).ncard = k + s) (sr : s ≤ r)
    (small : ∀ i, i ≠ j → (Y i).ncard ≤ r) :
    ∃ A ⊆ Y j, A.ncard = s ∧ Safe u Z A := by
  by_contra! bad
  refine hz.gap_barrier hu n rk budget hy hv sink ?_ size sr small
  intro A sub c
  have h := bad A sub c
  unfold Safe at h
  push Not at h
  obtain ⟨i,g⟩ := h
  refine ⟨i,?_,g⟩
  rintro rfl
  exact g.not_ge (hz.vacant hy hv small
    (fun l e ↦ (feas_apart hy e.symm).mono_left sub) (c.le.trans sr))

end FairMany.Growing

namespace FairMany
open Set Function Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R}
  {S : Set I} {P B : Set G} {Y : I → Set G} {k r s : ℕ} {j : I}

/-- S is the group initially matched to the goods outside P. -/
def coreValue (u : I → Set G → R) (S : Set I) (P : Set G) (i : ↥Sᶜ) (A : Set P) :=
  u i.val (Subtype.val '' A)

lemma core_strict (hu : ∀ i, StrictMono (u i)) (i : ↥Sᶜ) :
    StrictMono (coreValue u S P i) := by
  intro A B h
  apply hu i
  exact ⟨image_mono h.1,fun e ↦ h.2 ((image_subset_image_iff Subtype.val_injective).mp e)⟩

variable [Finite I] [Finite G]

omit [Finite I] [Finite G] in
lemma restrict_eq (sub : B ⊆ P) :
    (Subtype.val '' ((Subtype.val : ↥P → G) ⁻¹' B)) = B := by
  ext x
  exact ⟨by rintro ⟨a,h,rfl⟩; exact h,fun h ↦ ⟨⟨x,sub h⟩,h,rfl⟩⟩

omit [Finite I] [Finite G] in
lemma restrict_count (sub : B ⊆ P) :
    ((Subtype.val : ↥P → G) ⁻¹' B).ncard = B.ncard := by
  rw [← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ P))),restrict_eq sub]

/-- A bundle costs one per ordinary good and two per distinguished good. -/
private noncomputable def weight (P : Set G) (B : Set G) :=
  B.ncard + (B ∩ Pᶜ).ncard

omit [Finite I] in
private lemma weight_super (P : Set G) : Super (weight P) := by
  intro A B h
  unfold weight
  rw [union_inter_distrib_right,ncard_union_eq h,
    ncard_union_eq (h.mono inter_subset_left inter_subset_left)]
  omega

omit [Finite I] in
/-- At most |Pᶜ| recipients can be using distinguished goods. -/
private lemma users (hy : Feasible Y) (P : Set G) :
    {i | ¬ Y i ⊆ P}.ncard ≤ Pᶜ.ncard := by
  let T := {i | ¬ Y i ⊆ P}
  have pick (i : T) : ∃ x ∈ Y i.val, x ∈ Pᶜ := not_subset.mp i.property
  choose f hf he using pick
  have inj : Injective f := fun a b h ↦ Subtype.ext (hy (hf a) (h.symm ▸ hf b))
  have c := ncard_le_ncard (range_subset_iff.mpr he)
  rwa [ncard_range_of_injective inj,Nat.card_coe_set_eq] at c

private lemma outside (hy : Feasible Y) (matchCount : S.ncard = Pᶜ.ncard)
    (others : ∀ i ∈ S, i ≠ j → ¬ Y i ⊆ P) (core : Sᶜ.Nonempty) :
    (¬ Y j ⊆ P → j ∈ S ∧ ∀ i : ↥Sᶜ, Y i.val ⊆ P) ∧
    ∃ q : ↥Sᶜ, ∀ i : ↥Sᶜ, i ≠ q → i.val ≠ j ∧ Y i.val ⊆ P := by
  let T := {i | ¬ Y i ⊆ P}
  have bound : T.ncard ≤ S.ncard := (users hy P).trans_eq matchCount.symm
  have same (h : j ∉ S ∨ ¬ Y j ⊆ P) : S = T := by
    refine eq_of_subset_of_ncard_le (fun i hi ↦ ?_) bound
    by_cases e : i = j
    · subst i; exact h.resolve_left (not_not.mpr hi)
    exact others i hi e
  have ordinary (h : S = T) (i : ↥Sᶜ) : Y i.val ⊆ P :=
    by_contradiction fun e ↦ i.property (h.symm ▸ (show i.val ∈ T from e))
  refine ⟨fun h ↦ ⟨(same (.inr h)).symm ▸ (show j ∈ T from h),ordinary (same (.inr h))⟩,?_⟩
  by_cases e : j ∈ S
  · by_cases miss : ∃ q : ↥Sᶜ, ¬ Y q.val ⊆ P
    · obtain ⟨q,hq⟩ := miss
      have eq : insert q.val (S \ {j}) = T := by
        refine eq_of_subset_of_ncard_le (insert_subset hq (fun i h ↦ others i h.1 h.2)) ?_
        rw [ncard_insert_of_notMem (fun (a : q.val ∈ S \ {j}) ↦ q.property a.1),
          ncard_sdiff_singleton_of_mem e]
        have := (ncard_pos (by toFinite_tac)).mpr (show S.Nonempty from ⟨j,e⟩)
        omega
      refine ⟨q,fun i hi ↦ ⟨fun t ↦ i.property (t.symm ▸ e),?_⟩⟩
      by_contra no
      have h : i.val ∈ T := no
      rw [← eq] at h
      exact h.elim (fun t ↦ hi (Subtype.ext t)) (fun t ↦ i.property t.1)
    push Not at miss
    exact ⟨⟨core.choose,core.choose_spec⟩,fun i _ ↦ ⟨fun t ↦ i.property (t.symm ▸ e),miss i⟩⟩
  exact ⟨⟨j,e⟩,fun i hi ↦ ⟨fun t ↦ hi (Subtype.ext t),ordinary (same (.inl e)) i⟩⟩

lemma one_special (hy : Feasible Y) (matchCount : S.ncard = Pᶜ.ncard)
    (others : ∀ i ∈ S, i ≠ j → ¬ Y i ⊆ P) :
    (Y j ∩ Pᶜ).ncard ≤ 1 := by
  have sub : S \ {j} ⊆ {i | ¬ Y i ⊆ P ∪ Y j} := by
    intro i h a
    exact others i h.1 h.2 (fun x b ↦ (a b).resolve_right fun c ↦ h.2 (hy b c))
  have lt := (ncard_le_ncard sub).trans (users hy _)
  rw [show (P ∪ Y j)ᶜ = Pᶜ \ Y j by ext; simp] at lt
  have count := ncard_inter_add_ncard_sdiff_eq_ncard Pᶜ (Y j)
  rw [inter_comm] at count
  have t := ncard_inter_add_ncard_sdiff_eq_ncard S {j}
  have a := ncard_le_ncard (show S ∩ {j} ⊆ {j} from inter_subset_right)
  rw [ncard_singleton] at a
  omega

variable {Z : ↥Sᶜ → Set P}

/-- On the ordinary goods, an observer outside the cap can only be a
single missing slot. If the tested bundle uses a distinguished good,
all core agents are present and the ordinary part is free stock. -/
private lemma stock_safe (hu : ∀ i, StrictMono (u i))
    (hz : Capped (coreValue u S P) Z r)
    (n : 3 ≤ Nat.card ↥Sᶜ) (rk : r ≤ k) (budget : (Nat.card ↥Sᶜ - 1) * r ≤ k + 2)
    (hy : Feasible Y) (matchCount : S.ncard = Pᶜ.ncard)
    (others : ∀ i ∈ S, i ≠ j → ¬ Y i ⊆ P)
    (hv : ∀ i : ↥Sᶜ, coreValue u S P i (Z i) ≤ u i.val (Y i.val))
    (sink : ∀ i : ↥Sᶜ, u i.val (Y i.val) ≤ coreValue u S P i (Z i) →
      ∀ l, coreValue u S P i (Z l) ≤ coreValue u S P i (Z i))
    (size : (Y j).ncard = k + s) (sr : s ≤ r) (hk : 0 < k)
    (small : ∀ i, i ≠ j → (Y i).ncard ≤ r) :
    ∃ A : Set P, Subtype.val '' A ⊆ Y j ∧ A.ncard = s ∧ Safe (coreValue u S P) Z A := by
  classical
  let X (i : ↥Sᶜ) := (Subtype.val : ↥P → G) ⁻¹' Y i.val
  have hx : Feasible X := fun _ _ _ h g ↦ Subtype.ext (hy h g)
  have value (i : ↥Sᶜ) (sub : Y i.val ⊆ P) :
      coreValue u S P i (X i) = u i.val (Y i.val) := by
    simp only [X,coreValue,restrict_eq sub]
  have core : Sᶜ.Nonempty := (ncard_pos (by toFinite_tac)).mp (by
    rw [Nat.card_coe_set_eq] at n; omega)
  obtain ⟨all, q,rest⟩ := outside hy matchCount others core
  by_cases ordinary : Y j ⊆ P
  · let W := (Subtype.val : ↥P → G) ⁻¹' Y j
    let T := update X q W
    have tq : T q = W := by simp [T]
    have ti (i) (e : i ≠ q) : T i = X i := by simp [T,e]
    have avoid (i) (e : i ≠ q) : Disjoint (T q) (T i) := by
      rw [tq,ti i e]
      exact disjoint_left.mpr fun _ a b ↦ (rest i e).1 (hy b a)
    have ht : Feasible T := by
      intro i l x a b
      by_cases e : i = q <;> by_cases f : l = q
      · exact e.trans f.symm
      · subst i; exact False.elim (disjoint_left.mp (avoid l f) a b)
      · subst l; exact False.elim (disjoint_left.mp (avoid i e) b a)
      rw [ti i e] at a; rw [ti l f] at b; exact hx a b
    have eq (i) (e : i ≠ q) : coreValue u S P i (T i) = u i.val (Y i.val) := by
      rw [ti i e,value i (rest i e).2]
    obtain ⟨A,a,c,g⟩ := hz.gap_safe (j := q) (s := s) (core_strict hu) n rk budget ht
      (fun i e ↦ by rw [eq i e]; exact hv i)
      (fun i e ↦ by rw [eq i e]; exact sink i)
      (by rw [tq]; exact (restrict_count ordinary).trans size) sr
      (fun i e ↦ by
        rw [ti i e]
        exact (restrict_count (rest i e).2).le.trans (small _ (rest i e).1))
    rw [tq] at a
    exact ⟨A,image_subset_iff.mpr a,c,g⟩
  obtain ⟨sj,sub⟩ := all ordinary
  have many : s ≤ (Y j ∩ P).ncard := by
    have := one_special hy matchCount others
    have h := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) Pᶜ
    rw [Set.sdiff_compl] at h
    omega
  obtain ⟨B,b,_,c⟩ := exists_subset_ncard_eq many
  have p := b.trans (inter_subset_right (s := Y j))
  let A := (Subtype.val : ↥P → G) ⁻¹' B
  have ca : A.ncard = s := (restrict_count p).trans c
  refine ⟨A,by rw [show Subtype.val '' A = B from restrict_eq p]; exact b.trans inter_subset_left,
    ca,fun l ↦ hz.vacant hx ?_ ?_ ?_ (ca.le.trans sr)⟩
  · intro i _; rw [value i (sub i)]; exact hv i
  · intro i _
    exact (restrict_count (sub i)).le.trans (small _ (fun e ↦ i.property (e.symm ▸ sj)))
  · intro i _
    exact disjoint_left.mpr fun _ a h ↦ i.property ((hy h (b a).1).symm ▸ sj)


/-- Robust lifting. No optimality or coverage hypothesis on the final Y
is needed, and no restriction is imposed on its distinguished goods. -/
theorem detach_safe (hu : ∀ i, StrictMono (u i))
    (hz : Capped (coreValue u S P) Z r)
    (n : 3 ≤ Nat.card ↥Sᶜ) (hr : 2 ≤ r) (rk : r ≤ k)
    (budget : (Nat.card ↥Sᶜ - 1) * r ≤ k + 2)
    (m : P.ncard + 2 ≤ k + r + 2 * Nat.card ↥Sᶜ)
    (non : P.Nonempty) (matchCount : S.ncard = Pᶜ.ncard) (hy : Feasible Y)
    (high : ∀ i ∈ S, ∀ A ⊆ P, A.ncard ≤ r → u i A < u i (Y i))
    (hv : ∀ i : ↥Sᶜ, coreValue u S P i (Z i) ≤ u i.val (Y i.val))
    (sink : ∀ i : ↥Sᶜ, u i.val (Y i.val) ≤ coreValue u S P i (Z i) →
      ∀ l, coreValue u S P i (Z l) ≤ coreValue u S P i (Z i)) :
    UniformEF k u Y := by
  have low (x : G) (p : x ∈ P) (i : I) : u i {x} < u i (Y i) := by
    by_cases h : i ∈ S
    · exact high i h _ (singleton_subset_iff.mpr p) (by rw [ncard_singleton]; omega)
    simpa [coreValue] using (hz.low ⟨i,h⟩ ⟨x,p⟩).trans_le (hv ⟨i,h⟩)
  have ni := ncard_add_ncard_compl S
  have ng := ncard_add_ncard_compl P
  rw [Nat.card_coe_set_eq] at n m
  have two (i : I) : 2 ≤ weight P (Y i) := by
    unfold weight
    by_cases h : Y i ⊆ P
    · have ne : (Y i).Nonempty := by
        obtain ⟨x,hx⟩ := non
        exact ne_empty_iff_nonempty.mp fun e ↦ (low x hx i).not_ge ((hu i).monotone (by simp [e]))
      have := (ncard_pos (by toFinite_tac)).mpr ne
      by_contra! t
      obtain ⟨x,e⟩ := ncard_eq_one.mp (show (Y i).ncard = 1 by omega)
      exact (low x (h (by simp [e])) i).not_ge (by rw [e])
    obtain ⟨x,t,g⟩ := not_subset.mp h
    exact Nat.add_le_add ((ncard_pos (s := Y i) (by toFinite_tac)).mpr ⟨x,t⟩)
      ((ncard_pos (s := Y i ∩ Pᶜ) (by toFinite_tac)).mpr ⟨x,t,g⟩)
  intro j
  by_contra bad
  have large : k < (Y j).ncard := by
    by_contra! t
    exact bad ⟨_,Subset.rfl,t,fun i ↦ (hu i).monotone (by simp)⟩
  have count (i : I) (e : i ≠ j) :
      weight P (Y i) + weight P (Y j) ≤ k + r + 2 := by
    have c := pair_charge (weight_super P) hy (fun l _ ↦ two l) e
    rw [show weight P univ = Nat.card G + Pᶜ.ncard by simp [weight]] at c
    omega
  obtain ⟨i,hi⟩ := (ncard_pos (s := ({j} : Set I)ᶜ) (by toFinite_tac)).mp
    (by rw [ncard_compl,ncard_singleton]; omega)
  have bound : (Y j).ncard + (Y j ∩ Pᶜ).ncard ≤ k + r := by
    have := count i hi
    have := two i
    unfold weight at *
    omega
  have more : k + 2 ≤ (Y j).ncard := by
    by_contra! t
    have ne : (Y j ∩ P).Nonempty := by
      have c := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) Pᶜ
      rw [Set.sdiff_compl] at c
      exact (ncard_pos (by toFinite_tac)).mp (by omega)
    obtain ⟨x,a,b⟩ := ne
    apply bad
    refine ⟨Y j \ {x},sdiff_subset,?_,?_⟩
    · rw [ncard_sdiff_singleton_of_mem a]; omega
    rw [show Y j \ (Y j \ {x}) = {x} by grind]
    exact fun l ↦ (low x b l).le
  have small (l : I) (e : l ≠ j) : (Y l).ncard ≤ r := by
    have c := count l e
    unfold weight at c
    omega
  have others (l : I) (h : l ∈ S) (e : l ≠ j) : ¬ Y l ⊆ P :=
    fun a ↦ (high l h _ a (small l e)).false
  let s := (Y j).ncard - k
  have sr : s ≤ r := by unfold s; omega
  obtain ⟨A,a,c,g⟩ := stock_safe hu hz (by rwa [Nat.card_coe_set_eq]) rk budget hy
    matchCount others hv sink (s := s) (by unfold s; omega) sr (by omega) small
  let B := Subtype.val '' A
  have size : B.ncard = s := (ncard_image_of_injective _ Subtype.val_injective).trans c
  apply bad
  refine ⟨Y j \ B,sdiff_subset,?_,?_⟩
  · rw [ncard_sdiff a,size]; unfold s; omega
  rw [show Y j \ (Y j \ B) = B by exact sdiff_sdiff_cancel_left a]
  intro l
  by_cases h : l ∈ S
  · exact (high l h B (by rintro _ ⟨x,_,rfl⟩; exact x.property) (size.le.trans sr)).le
  exact (g ⟨l,h⟩).trans (hv ⟨l,h⟩)


/-- Detach any number of matched agents. Their comparisons involve only
ordinary sets up to the cap, irrespective of the final allocation. -/
theorem detach (hu : ∀ i, StrictMono (u i)) (f : ↥S ≃ ↥Pᶜ)
    (high : ∀ i : S, ∀ A ⊆ P, A.ncard ≤ r → u i.val A < u i.val {(f i).val})
    (seed : Seed (coreValue u S P) r)
    (n : 3 ≤ Sᶜ.ncard) (hr : 2 ≤ r) (rk : r ≤ k)
    (budget : (Sᶜ.ncard - 1) * r ≤ k + 2)
    (room : Sᶜ.ncard * r + Sᶜ.ncard ≤ P.ncard + 1)
    (m : P.ncard + 2 ≤ k + r + 2 * Sᶜ.ncard) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  classical
  have hn : 3 ≤ Nat.card ↥Sᶜ := by rwa [Nat.card_coe_set_eq]
  let : Nonempty ↥Sᶜ := (Nat.card_pos_iff.mp (by omega)).1
  let : Nonempty I := ⟨(Classical.arbitrary ↥Sᶜ).val⟩
  obtain ⟨Z,hz⟩ := seed.maximal
  obtain ⟨X,part,_,v,sink⟩ := hz.raise (core_strict hu) (by
    rwa [Nat.card_coe_set_eq,Nat.card_coe_set_eq])
  let T (i : I) := if h : i ∈ S then ({(f ⟨i,h⟩).val} : Set G)
    else Subtype.val '' X ⟨i,h⟩
  have ts (i : S) : T i.val = {(f i).val} := by simp [T,i.property]
  have tc (i : ↥Sᶜ) : T i.val = Subtype.val '' X i := by
    simp [T,show i.val ∉ S from i.property]
  have feas : Feasible T := by
    intro i l x a b
    by_cases e : i ∈ S <;> by_cases g : l ∈ S
    · rw [ts ⟨i,e⟩,mem_singleton_iff] at a
      rw [ts ⟨l,g⟩,mem_singleton_iff] at b
      exact congrArg Subtype.val (f.injective (Subtype.ext (a.symm.trans b)))
    · rw [ts ⟨i,e⟩,mem_singleton_iff] at a
      rw [tc ⟨l,g⟩] at b
      obtain ⟨y,_,rfl⟩ := b
      exact False.elim ((f ⟨i,e⟩).property (a ▸ y.property))
    · rw [ts ⟨l,g⟩,mem_singleton_iff] at b
      rw [tc ⟨i,e⟩] at a
      obtain ⟨y,_,rfl⟩ := a
      exact False.elim ((f ⟨l,g⟩).property (b ▸ y.property))
    rw [tc ⟨i,e⟩] at a
    rw [tc ⟨l,g⟩] at b
    obtain ⟨y,h,rfl⟩ := a
    obtain ⟨z,t,eq⟩ := b
    exact congrArg Subtype.val (part.1 h ((Subtype.ext eq : z = y) ▸ t))
  obtain ⟨Y,hy,full,po,g⟩ := extend hu feas
  have gain (i : ↥Sᶜ) : coreValue u S P i (X i) ≤ u i.val (Y i.val) := by
    simpa only [tc i,coreValue] using g i.val
  refine ⟨Y,⟨hy,full⟩,po,detach_safe hu hz hn hr rk (by rwa [Nat.card_coe_set_eq])
    (by rwa [Nat.card_coe_set_eq]) ((ncard_pos (by toFinite_tac)).mp (by omega))
    (by simpa only [Nat.card_coe_set_eq] using Nat.card_congr f) hy ?_
    (fun i ↦ (v i).trans (gain i)) (fun i h ↦ sink i ((gain i).trans h))⟩
  intro i hi A a c
  exact (high ⟨i,hi⟩ A a c).trans_le (by rw [← ts ⟨i,hi⟩]; exact g _)

end FairMany
