module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Push

@[expose] public section

open Set
/-! Two agents with independent families of permitted deletions.
A deletion acts on the other bundle by set difference. -/

namespace FairDivision
variable {G : Type*} {A B : Set G → Prop} {S T X Y : Set G}

/-- A proper extension or a bundle containing a permitted remainder. -/
def High (A : Set G → Prop) (S X : Set G) : Prop :=
  S ⊂ X ∨ ∃ D, A D ∧ Sᶜ \ D ⊆ X

def Compatible (A B : Set G → Prop) : Prop :=
  ∀ S T, ∃ X, High A S X ∧ High B T Xᶜ

def Fair {R : Type*} [LE R] (A : Set G → Prop) (u : Set G → R) (X : Set G) : Prop :=
  ∃ D, A D ∧ u (Xᶜ \ D) ≤ u X

def PO {R : Type*} [LE R] (u v : Set G → R) (X : Set G) : Prop :=
  ∀ Y, u X ≤ u Y → v Xᶜ ≤ v Yᶜ → u Y ≤ u X ∧ v Yᶜ ≤ v Xᶜ

lemma High.mono (h : High A S X) (hxy : X ⊆ Y) : High A S Y := by
  rcases h with h | ⟨D, hd, hs⟩
  · exact Or.inl (ssubset_of_ssubset_of_subset h hxy)
  · exact Or.inr ⟨D, hd, hs.trans hxy⟩

variable [Finite G]

private lemma maximize {R : Type*} [LinearOrder R] (P : Set G → Prop) (f : Set G → R)
    (h : ∃ X, P X) : ∃ X, P X ∧ ∀ Y, P Y → f Y ≤ f X := by
  classical
  let := Fintype.ofFinite G
  simpa using Finset.exists_max_image (Finset.univ.filter P) f (by simpa [Finset.Nonempty] using h)

variable {R : Type*} [LinearOrder R] {u v : Set G → R}

private lemma cutoff (hu : StrictMono u) (A : Set G → Prop) :
    ∃ S, ∀ X, High A S X → ∀ Y, u X ≤ u Y → Fair A u Y := by
  by_cases h : ∃ S, ¬ Fair A u S
  · obtain ⟨S, hs, hm⟩ := maximize _ u h
    refine ⟨S, fun X hx Y hy ↦ ?_⟩
    by_contra hn
    have hle := hy.trans (hm Y hn)
    rcases hx with hx | ⟨D, hd, hx⟩
    · exact (hu hx).not_ge hle
    · exact hs ⟨D, hd, (hu.monotone hx).trans hle⟩
  · exact ⟨∅, fun _ _ Y _ ↦ Classical.byContradiction fun hn ↦ h ⟨Y, hn⟩⟩

/-- Lexicographic maximization above both cutoffs yields global Pareto optimality. -/
theorem Compatible.exists_fair_po (hc : Compatible A B)
    (hu : StrictMono u) (hv : StrictMono v) :
    ∃ X, Fair A u X ∧ Fair B v Xᶜ ∧ PO u v X := by
  obtain ⟨S, hs⟩ := cutoff hu A
  obtain ⟨T, ht⟩ := cutoff hv B
  obtain ⟨Z, hz, hw⟩ := hc S T
  let P := fun X : Set G ↦ u Z ≤ u X ∧ v Zᶜ ≤ v Xᶜ
  obtain ⟨W, hp, hm⟩ := maximize P u ⟨Z, le_rfl, le_rfl⟩
  obtain ⟨X, ⟨hx, he⟩, hn⟩ := maximize (fun Y ↦ P Y ∧ u W ≤ u Y)
    (fun Y ↦ v Yᶜ) ⟨W, hp, le_rfl⟩
  refine ⟨X, hs Z hz X hx.1, ht _ hw _ hx.2, fun Y hy hy' ↦ ?_⟩
  have py : P Y := ⟨hx.1.trans hy, hx.2.trans hy'⟩
  exact ⟨(hm Y py).trans he, hn Y ⟨py, he.trans hy⟩⟩

def Blocked (A B : Set G → Prop) (S T : Set G) : Prop :=
  ∀ X, High A S X → ¬ High B T Xᶜ

omit [Finite G] in
lemma Blocked.flip (h : Blocked A B S T) : Blocked B A T S := by
  intro X hx hy
  exact h _ hy (by simpa)

open scoped Classical in
noncomputable def tier (A : Set G → Prop) (S T X : Set G) : ℕ :=
  if Tᶜ ⊆ X then 3 else if High A S X then 2 else if S ⊆ X then 1 else 0

noncomputable def score (A : Set G → Prop) (S T X : Set G) : ℕ :=
  (Nat.card G + 1) * tier A S T X + X.ncard

lemma score_strict (A : Set G → Prop) (S T : Set G) : StrictMono (score A S T) := by
  intro X Y h
  have ht : tier A S T X ≤ tier A S T Y := by
    have h₁ : Tᶜ ⊆ X → Tᶜ ⊆ Y := fun e ↦ e.trans h.le
    have h₂ : High A S X → High A S Y := fun e ↦ e.mono h.le
    have h₃ : S ⊆ X → S ⊆ Y := fun e ↦ e.trans h.le
    unfold tier
    split_ifs <;> first | omega | grind
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ ht) (ncard_lt_ncard h)

private lemma score_lt (h : tier A S T X < tier A S T Y) :
    score A S T X < score A S T Y := by
  have hl := Nat.mul_le_mul_left (Nat.card G + 1) h
  rw [Nat.mul_succ] at hl
  have := ncard_add_ncard_compl X
  unfold score
  omega

omit [Finite G] in
private lemma Blocked.low (h : Blocked A B S T) (ha : A ∅) (hb : B ∅) : tier A S T S = 1 := by
  have ht : ¬ Tᶜ ⊆ S := by
    intro e
    exact h Sᶜ (Or.inr ⟨∅, ha, by simp⟩) (Or.inr ⟨∅, hb, by simpa⟩)
  have hn : ¬ High A S S := by
    rintro (hs | ⟨D, hd, hs⟩)
    · exact hs.2 Subset.rfl
    · exact h ∅ (Or.inr ⟨D, hd, by grind⟩) (Or.inr ⟨∅, hb, by simp⟩)
  simp [tier, ht, hn]

private lemma Blocked.outside (h : Blocked A B S T) (ha : A ∅) (hb : B ∅)
    (hf : Fair A (score A S T) X) : ¬ X ⊆ S := by
  intro hx
  obtain ⟨D, hd, he⟩ := hf
  have hh : High A S (Xᶜ \ D) := Or.inr ⟨D, hd, by grind⟩
  have hl : score A S T S < score A S T (Xᶜ \ D) := by
    apply score_lt
    rw [h.low ha hb]
    simp [tier, hh]
    split <;> omega
  exact hl.not_ge (he.trans ((score_strict A S T).monotone hx))


private lemma improve (hx : ¬ X ⊆ S) (hy : ¬ Xᶜ ⊆ T) (hn : ¬ High A S X) :
    score A S T X < score A S T S := by
  have ht : ¬ Tᶜ ⊆ X := by grind
  have hs : ¬ S ⊆ X := fun e ↦ hn (Or.inl ⟨e, hx⟩)
  apply score_lt
  simp [tier, ht, hs, hn]
  split_ifs <;> omega

private lemma bonus (hx : ¬ X ⊆ S) : score B T S Xᶜ < score B T S Sᶜ := by
  have ht : ¬ Sᶜ ⊆ Xᶜ := by simpa using hx
  apply score_lt
  simp [tier, ht]
  split_ifs <;> omega

theorem Blocked.dominates (h : Blocked A B S T) (ha : A ∅) (hb : B ∅)
    (hf : Fair A (score A S T) X) (hg : Fair B (score B T S) Xᶜ) :
    ∃ Y, score A S T X < score A S T Y ∧ score B T S Xᶜ < score B T S Yᶜ := by
  have hx := h.outside ha hb hf
  have hy := h.flip.outside hb ha hg
  by_cases hn : High A S X
  · refine ⟨Tᶜ, ?_, ?_⟩
    · simpa using bonus (B := A) (T := S) hy
    · rw [compl_compl]
      exact improve hy (by simpa) (h X hn)
  · exact ⟨S, improve hx hy hn, bonus hx⟩

/-- Universal compatibility is already characterized by testing natural utilities. -/
theorem compatible_iff (ha : A ∅) (hb : B ∅) :
    Compatible A B ↔ ∀ u v : Set G → ℕ, StrictMono u → StrictMono v →
      ∃ X, Fair A u X ∧ Fair B v Xᶜ ∧ PO u v X := by
  refine ⟨fun h _ _ ↦ h.exists_fair_po, fun h S T ↦ ?_⟩
  by_contra hn
  have bl : Blocked A B S T := fun X hx hy ↦ hn ⟨X, hx, hy⟩
  obtain ⟨X, hf, hg, hp⟩ := h _ _ (score_strict A S T) (score_strict B T S)
  obtain ⟨Y, hy, hz⟩ := bl.dominates ha hb hf hg
  exact hy.not_ge (hp Y hy.le hz.le).1


def budget (a : ℕ) (D : Set G) : Prop := D.ncard ≤ a

variable {a b : ℕ}

private lemma common (h : Blocked (budget a) (budget b) S T) :
    a + b < (Sᶜ ∩ Tᶜ).ncard := by
  let U := Sᶜ ∩ Tᶜ
  by_contra! hn
  obtain ⟨D, hd, he⟩ := Set.exists_subset_card_eq (s := U) (min_le_right a U.ncard)
  have hc := ncard_sdiff_add_ncard_of_subset hd
  change U.ncard ≤ _ at hn
  have hf : budget b (U \ D) := by unfold budget; omega
  apply h (Sᶜ \ D) (Or.inr ⟨D, he.le.trans (min_le_left _ _), Subset.rfl⟩)
  exact Or.inr ⟨_, hf, by unfold U; grind⟩

private lemma diff_nonempty (h : Blocked (budget a) (budget b) S T) (hb : 0 < b) :
    (S \ T).Nonempty := by
  obtain ⟨x, hx, _⟩ := (ncard_pos (by toFinite_tac)).mp (lt_of_le_of_lt (Nat.zero_le _) (common h))
  by_contra hn
  have e : S ⊆ T := fun y hy ↦ Classical.byContradiction fun ht ↦ hn ⟨y, hy, ht⟩
  apply h (insert x S) (Or.inl (ssubset_insert hx))
  exact Or.inr ⟨{x}, by simpa [budget], by grind⟩

private lemma mixed (h : Blocked (budget a) (budget b) S T) (hab : 0 < a + b) :
    b < (S \ T).ncard := by
  have hn : (T \ S).Nonempty := by
    by_cases ha : 0 < a
    · exact diff_nonempty h.flip ha
    obtain ⟨x, hx, hy⟩ := diff_nonempty h (by omega)
    by_contra he
    have e : T ⊆ S := fun y ht ↦ Classical.byContradiction fun hs ↦ he ⟨y, ht, hs⟩
    apply h Sᶜ (Or.inr ⟨∅, by simp [budget], by simp⟩)
    rw [compl_compl]
    exact Or.inl ⟨e, fun f ↦ hy (f hx)⟩
  obtain ⟨x, hx, hy⟩ := hn
  by_contra! hn
  apply h (insert x S) (Or.inl (ssubset_insert hy))
  exact Or.inr ⟨S \ T, hn, by grind⟩

theorem four_cells (hab : 0 < a + b) :
    Blocked (budget a) (budget b) S T ↔
    0 < (S ∩ T).ncard ∧ b < (S \ T).ncard ∧ a < (T \ S).ncard ∧
      a + b < (Sᶜ ∩ Tᶜ).ncard := by
  constructor
  · intro h
    refine ⟨?_, mixed h hab, mixed h.flip (by omega), common h⟩
    obtain ⟨x, y, ⟨hx, _⟩, ⟨_, hy⟩, hne⟩ :=
      (one_lt_ncard_iff (s := Sᶜ ∩ Tᶜ) (by toFinite_tac)).mp
        (lt_of_le_of_lt (by omega : 1 ≤ a + b) (common h))
    apply (ncard_pos (by toFinite_tac)).mpr
    by_contra hn
    have hd : ∀ z ∈ S, z ∉ T := fun z hz ht ↦ hn ⟨z, hz, ht⟩
    apply h (insert x S) (Or.inl (ssubset_insert hx))
    exact Or.inl ⟨by grind, fun he ↦ hy (he (by grind))⟩
  · rintro ⟨hp, hq, hr, hs⟩ X (h | ⟨D, hd, h⟩) (g | ⟨E, he, g⟩)
    · obtain ⟨x, hx, hy⟩ := (ncard_pos (by toFinite_tac)).mp hp
      exact g.1 hy (h.1 hx)
    · have sub : S \ T ⊆ E := by
        intro x hx
        by_contra hn
        exact g ⟨hx.2, hn⟩ (h.1 hx.1)
      exact hq.not_ge ((ncard_le_ncard sub).trans he)
    · exact hr.not_ge ((ncard_le_ncard (show T \ S ⊆ D by have := g.1; grind)).trans hd)
    · have sub : Sᶜ ∩ Tᶜ ⊆ D ∪ E := by
        intro x hx
        by_contra hn
        exact g ⟨hx.2, fun e ↦ hn (.inr e)⟩ (h ⟨hx.1, fun e ↦ hn (.inl e)⟩)
      exact hs.not_ge ((ncard_le_ncard sub).trans
        ((ncard_union_le D E).trans (Nat.add_le_add hd he)))


theorem threshold (hab : 0 < a + b) :
    Compatible (budget (G := G) a) (budget b) ↔ Nat.card G ≤ 2 * a + 2 * b + 3 := by
  constructor
  · intro hc
    by_contra! hn
    obtain ⟨S, _, hs⟩ := Set.exists_subset_card_eq (s := (univ : Set G))
      (show b + 2 ≤ _ by rw [ncard_univ]; omega)
    obtain ⟨P, hp, hp'⟩ := Set.exists_subset_card_eq (s := S) (show 1 ≤ _ by omega)
    have hc' := ncard_add_ncard_compl S
    obtain ⟨U, hu, hu'⟩ := Set.exists_subset_card_eq (s := Sᶜ) (show a + 1 ≤ _ by omega)
    obtain ⟨X, hx, hy⟩ := hc S (P ∪ U)
    refine (four_cells hab).mpr ?_ X hx hy
    rw [show S ∩ (P ∪ U) = P by ext; grind,
        show S \ (P ∪ U) = S \ P by ext; grind,
        show (P ∪ U) \ S = U by ext; grind,
        show Sᶜ ∩ (P ∪ U)ᶜ = Sᶜ \ U by ext; grind]
    have := ncard_sdiff_add_ncard_of_subset hp
    have := ncard_sdiff_add_ncard_of_subset hu
    omega
  · intro hn S T
    by_contra h
    have bl : Blocked (budget a) (budget b) S T := fun X hx hy ↦ h ⟨X, hx, hy⟩
    obtain ⟨hp,hq,hr,hs⟩ := (four_cells hab).mp bl
    have h₁ := ncard_inter_add_ncard_sdiff_eq_ncard S T
    have h₂ := ncard_inter_add_ncard_sdiff_eq_ncard Sᶜ T
    rw [show Sᶜ ∩ T = T \ S by ext; grind, show Sᶜ \ T = Sᶜ ∩ Tᶜ by rfl] at h₂
    have := ncard_add_ncard_compl S
    omega

theorem sharp_efk (hab : 0 < a + b) :
    (∀ u v : Set G → ℕ, StrictMono u → StrictMono v →
      ∃ X, Fair (budget a) u X ∧ Fair (budget b) v Xᶜ ∧ PO u v X) ↔
      Nat.card G ≤ 2 * a + 2 * b + 3 := by
  rw [← compatible_iff (by simp [budget]) (by simp [budget]), threshold hab]

theorem teh_seven (hm : Nat.card G ≤ 7) (hu : StrictMono u) (hv : StrictMono v) :
    ∃ X, Fair (budget 1) u X ∧ Fair (budget 1) v Xᶜ ∧ PO u v X :=
  ((threshold (G := G) (a := 1) (b := 1) (by omega)).mpr hm).exists_fair_po hu hv



/-- Diminishing marginal returns for a single added good. -/
def DR (f : Set G → ℕ) : Prop :=
  ∀ X Y : Set G, X ⊆ Y → ∀ g ∉ Y, f (insert g Y) - f Y ≤ f (insert g X) - f X

private lemma double_le {i j : ℕ} (h : i < j) :
    2^i + 2^i ≤ (2:ℕ)^j := by
  rw [← Nat.mul_two, ← pow_succ]
  exact Nat.pow_le_pow_right (by omega) h

omit [Finite G] in
/-- An ordinal representation with diminishing returns. -/
theorem represent {f : Set G → ℕ} (hf : StrictMono f) :
    ∃ g : Set G → ℕ, StrictMono g ∧ g ∅ = 0 ∧ DR g ∧
      ∀ X Y, g X ≤ g Y ↔ f X ≤ f Y := by
  let p := fun X ↦ (2:ℕ)^(f univ - f X)
  have bound (X : Set G) := hf.monotone (subset_univ X)
  have half (X Y : Set G) (h : f X < f Y) : p Y + p Y ≤ p X := by
    have := bound Y
    apply double_le
    omega
  have pos (X : Set G) : 0 < p X := Nat.pow_pos (by omega)
  have top (X : Set G) : p X ≤ p ∅ := by
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_left (hf.monotone (empty_subset X)) _)
  let g := fun X ↦ p ∅ - p X
  have strict (X Y : Set G) (h : f X < f Y) : g X < g Y := by
    have := half X Y h
    have := pos Y
    have := top X
    unfold g
    omega
  refine ⟨g, fun X Y h ↦ strict X Y (hf h), Nat.sub_self _, ?_, ?_⟩
  · intro X Y h g' hg
    rcases h.eq_or_ssubset with rfl | hxy
    · exact le_rfl
    have := half X Y (hf hxy)
    have := half X (insert g' X) (hf (ssubset_insert (fun e ↦ hg (h e))))
    have := top X
    unfold g
    omega
  · intro X Y
    rcases lt_trichotomy (f X) (f Y) with h | h | h
    · exact iff_of_true (strict X Y h).le h.le
    · simp [g, p, h]
    · exact iff_of_false (strict Y X h).not_ge h.not_ge

theorem compatible_dr (ha : A ∅) (hb : B ∅) :
    Compatible A B ↔ ∀ u v : Set G → ℕ, StrictMono u → StrictMono v →
      u ∅ = 0 → v ∅ = 0 → DR u → DR v →
      ∃ X, Fair A u X ∧ Fair B v Xᶜ ∧ PO u v X := by
  refine ⟨fun h _ _ hu hv _ _ _ _ ↦ h.exists_fair_po hu hv, fun h ↦ ?_⟩
  apply (compatible_iff ha hb).mpr
  intro f g hf hg
  obtain ⟨u, hu, eu, du, ku⟩ := represent hf
  obtain ⟨v, hv, ev, dv, kv⟩ := represent hg
  simpa only [Fair, PO, ku, kv] using h u v hu hv eu ev du dv



theorem zero_budget :
    Compatible (budget (G := G) 0) (budget 0) ↔ Nat.card G = 0 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, _⟩ := (ncard_pos (s := (univ : Set G)) (by toFinite_tac)).mp
      (by rw [ncard_univ]; omega)
    have claim (X : Set G) (hx : High (budget 0) {x}ᶜ X) : x ∈ X := by
      rcases hx with hx | ⟨D, hd, he⟩
      · obtain ⟨y, hy, hn⟩ := exists_of_ssubset hx
        have hxy : y = x := by simpa using hn
        exact hxy ▸ hy
      · have hD : D = ∅ := (ncard_eq_zero (by toFinite_tac)).mp (Nat.eq_zero_of_le_zero hd)
        simpa [hD] using he
    obtain ⟨X, hx, hy⟩ := h {x}ᶜ {x}ᶜ
    exact claim _ hy (claim _ hx)
  · intro hn S T
    have he : (univ : Set G) = ∅ := by
      apply (Set.ncard_eq_zero (by toFinite_tac)).mp
      rwa [ncard_univ]
    exact ⟨∅, Or.inr ⟨∅, by simp [budget], (subset_univ _).trans he.le⟩,
      Or.inr ⟨∅, by simp [budget], by simp⟩⟩

theorem sharp_dr :
    (∀ u v : Set G → ℕ, StrictMono u → StrictMono v →
      u ∅ = 0 → v ∅ = 0 → DR u → DR v →
      ∃ X, Fair (budget a) u X ∧ Fair (budget b) v Xᶜ ∧ PO u v X) ↔
      Nat.card G ≤ (if a + b = 0 then 0 else 2 * a + 2 * b + 3) := by
  rw [← compatible_dr (by simp [budget]) (by simp [budget])]
  split
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simpa using (zero_budget (G := G))
  · exact threshold (by omega)

end FairDivision
