module

public import LeanSmallProblems.FairLift
public import LeanSmallProblems.FairDivision

/-! Extending a fair two-agent allocation when additional agents have
bundles that they must retain in every weak Pareto improvement. -/

@[expose] public section

namespace FairMany
open Set FairDivision

variable {G I R : Type*} [Finite G] [LinearOrder R]
  {P A B : Set G} {k : ℕ} {u : I → Set G → R} {i j : I}

private def Accept (k : ℕ) (v : Set G → R) (A B : Set G) : Prop :=
  ∃ D ⊆ B, D.ncard ≤ k ∧ v (B \ D) ≤ v A

private lemma accept_ne {v : Set G → R} (hv : StrictMono v)
    (h : Accept k v A B) (hs : A ∪ B = P) (hn : k < P.ncard) : A.Nonempty := by
  by_contra he
  have ha := not_nonempty_iff_eq_empty.mp he
  obtain ⟨D,_,hd,hle⟩ := h
  rw [ha] at hle hs
  rw [empty_union] at hs
  have hb : B ⊆ D := by
    intro x hx
    by_contra h'
    have hs : ∅ ⊂ B \ D := ⟨empty_subset _,fun he ↦ he (show x ∈ B \ D from ⟨hx,h'⟩)⟩
    exact (hv hs).not_ge hle
  exact hn.not_ge (hs ▸ (ncard_le_ncard hb).trans hd)

private lemma pair_on (hk : 0 < k) (hn : k < P.ncard) (hm : P.ncard ≤ 4 * k + 3)
    {v w : Set G → R} (hv : StrictMono v) (hw : StrictMono w) :
    ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = P ∧
      Accept k v A B ∧ Accept k w B A ∧
      ∀ C, C ⊆ P → v A ≤ v C → w B ≤ w (P \ C) →
        v C ≤ v A ∧ w (P \ C) ≤ w B := by
  let E := fun X : Set P ↦ Subtype.val '' X
  have inj : Function.Injective (@Subtype.val G (· ∈ P)) := Subtype.val_injective
  have mono : StrictMono E := fun _ _ h ↦
    ⟨image_mono h.1,fun e ↦ h.2 ((image_subset_image_iff inj).mp e)⟩
  have hc := (threshold (G := P) (a := k) (b := k) (by omega)).mpr
    (by rw [Nat.card_coe_set_eq]; omega)
  obtain ⟨X,h₁,h₂,hpo⟩ := hc.exists_fair_po (hv.comp mono) (hw.comp mono)
  have union (T : Set P) : E T ∪ E Tᶜ = P := by
    unfold E
    rw [← image_union,union_compl_self,image_univ]
    exact Subtype.range_val
  have dis (T : Set P) : Disjoint (E T) (E Tᶜ) :=
    disjoint_left.mpr fun _ hx hy ↦ image_compl_subset inj hy hx
  have accept (f : Set G → R) (T : Set P) (h : Fair (budget k) (f ∘ E) T) :
      Accept k f (E T) (E Tᶜ) := by
    obtain ⟨D,hd,he⟩ := h
    refine ⟨E Tᶜ ∩ E D,inter_subset_left,?_,?_⟩
    · exact (ncard_le_ncard inter_subset_right).trans
        ((ncard_image_le (s := D) (f := Subtype.val) (by toFinite_tac)).trans hd)
    · rw [show E Tᶜ \ (E Tᶜ ∩ E D) = E (Tᶜ \ D) by
        unfold E; rw [image_sdiff inj]; grind]
      exact he
  have av := accept v X h₁
  have aw := accept w Xᶜ h₂
  rw [compl_compl] at aw
  refine ⟨_,_,accept_ne hv av (union X) hn,accept_ne hw aw
    (by rw [union_comm]; exact union X) hn,dis X,union X,av,aw,?_⟩
  intro C hC hle hle'
  let T : Set P := Subtype.val ⁻¹' C
  have ht : E T = C := by
    unfold E T
    rw [image_preimage_eq_inter_range,Subtype.range_val,inter_eq_self_of_subset_left hC]
  have ht' : E Tᶜ = P \ C := by
    have := union T
    have hd := disjoint_left.mp (dis T)
    grind
  simp only [PO,Function.comp_apply] at hpo
  simpa only [ht,ht'] using hpo T (by rwa [ht]) (by rwa [ht'])


/-- Keep the designated bundles of all agents except i,j and divide P
between the two remaining agents. A common deletion from each designated
bundle must make it worth at most any residual singleton to both i and j. -/
theorem retained_bundles (hij : i ≠ j) (hk : 0 < k)
    (hn : k < P.ncard) (hm : P.ncard ≤ 4 * k + 3) (hu : ∀ l, StrictMono (u l))
    {Z : I → Set G} (hz : Feasible Z)
    (part : ∀ x, x ∈ P ↔ ∀ l, l ≠ i → l ≠ j → x ∉ Z l)
    (nonempty : ∀ l, l ≠ i → l ≠ j → (Z l).Nonempty)
    (keep : ∀ l, l ≠ i → l ≠ j → ∀ T, u l (Z l) ≤ u l T → Z l ⊆ T)
    (trim : ∀ l, l ≠ i → l ≠ j → ∃ D ⊆ Z l, D.ncard ≤ k ∧
      ∀ x ∈ P, u i (Z l \ D) ≤ u i {x} ∧ u j (Z l \ D) ≤ u j {x}) :
    ∃ X, Feasible X ∧ (∀ x, ∃ l, x ∈ X l) ∧ Efficient u X ∧ UniformEF k u X := by
  classical
  obtain ⟨A,B,ha,hb,hd,hp,h₁,h₂,hopt⟩ := pair_on hk hn hm (hu i) (hu j)
  let X := fun l ↦ if l = i then A else if l = j then B else Z l
  have xi : X i = A := by simp [X]
  have xj : X j = B := by simp [X,hij.symm]
  have xo (l) (hi : l ≠ i) (hj : l ≠ j) : X l = Z l := by simp [X,hi,hj]
  have hx : Feasible X := by
    intro l m x hl hm'
    have hdis := disjoint_left.mp hd
    have hh := (part x).mp
    unfold X at hl hm'
    split_ifs at hl hm' <;> grind [Feasible]
  have full (x) : ∃ l, x ∈ X l := by
    by_cases h : x ∈ P
    · rw [← hp] at h
      exact h.elim (fun h₀ ↦ ⟨i,xi.symm ▸ h₀⟩) (fun h₀ ↦ ⟨j,xj.symm ▸ h₀⟩)
    rw [part] at h
    push Not at h
    obtain ⟨l,hi,hj,he⟩ := h
    exact ⟨l,by rwa [xo l hi hj]⟩
  have po : Efficient u X := by
    intro Y hy hle
    have locked (l) (hi : l ≠ i) (hj : l ≠ j) : Z l ⊆ Y l :=
      keep l hi hj _ (by simpa [xo l hi hj] using hle l)
    have sub : Y i ⊆ P := fun x h ↦ (part x).mpr fun l hi hj h' ↦
      hi (hy (locked l hi hj h') h)
    have sub' : Y j ⊆ P \ Y i := fun x h ↦
      ⟨(part x).mpr fun l hi hj h' ↦ hj (hy (locked l hi hj h') h), fun e ↦ hij (hy e h)⟩
    obtain ⟨h₃,h₄⟩ := hopt _ sub (by simpa [xi] using hle i)
      (le_trans (by simpa [xj] using hle j : u j B ≤ u j (Y j)) ((hu j).monotone sub'))
    have eq : Y j = P \ Y i := by
      apply Subset.antisymm sub'
      by_contra h
      exact (hu j (show Y j ⊂ P \ Y i from ⟨sub',h⟩)).not_ge
        (h₄.trans (by simpa [xj] using hle j))
    intro l
    by_cases hi : l = i
    · subst l; rwa [xi]
    by_cases hj : l = j
    · subst l; rwa [xj,eq]
    rw [xo l hi hj]
    apply (hu l).monotone
    intro x h
    by_cases h' : x ∈ P
    · have hni : x ∉ Y i := fun e ↦ hi (hy h e)
      exact False.elim (hj (hy h (by rw [eq]; exact ⟨h',hni⟩ : x ∈ Y j)))
    rw [part] at h'
    push Not at h'
    obtain ⟨m,mi,mj,hx'⟩ := h'
    exact (hy (locked m mi mj hx') h) ▸ hx'
  have other (l) (hi : l ≠ i) (hj : l ≠ j) (m) {T} (ht : T ⊆ X m) :
      u l T ≤ u l (X l) := by
    by_cases e : m = l
    · subst m; exact (hu l).monotone ht
    apply le_of_not_gt
    intro h
    have sub : X l ⊆ T := by
      rw [xo l hi hj] at h ⊢
      exact keep l hi hj T h.le
    have ne : (X l).Nonempty := by rw [xo l hi hj]; exact nonempty l hi hj
    obtain ⟨x,hx'⟩ := ne
    exact e (hx (ht (sub hx')) hx')
  refine ⟨X,hx,full,po,fun m ↦ ?_⟩
  suffices ∃ D ⊆ X m, D.ncard ≤ k ∧ u i (X m \ D) ≤ u i (X i) ∧
      u j (X m \ D) ≤ u j (X j) by
    obtain ⟨D,hD,hk',hi,hj⟩ := this
    refine ⟨D,hD,hk',fun l ↦ ?_⟩
    by_cases h : l = i
    · subst l; exact hi
    by_cases h' : l = j
    · subst l; exact hj
    exact other l h h' m sdiff_subset
  rw [xi,xj]
  by_cases hi : m = i
  · obtain ⟨D,hd',hc,he⟩ := h₂
    rw [hi,xi]
    exact ⟨D,hd',hc,(hu i).monotone sdiff_subset,he⟩
  by_cases hj : m = j
  · obtain ⟨D,hd',hc,he⟩ := h₁
    rw [hj,xj]
    exact ⟨D,hd',hc,he,(hu j).monotone sdiff_subset⟩
  obtain ⟨D,hd',hc,he⟩ := trim m hi hj
  obtain ⟨x,hx'⟩ := ha
  obtain ⟨y,hy'⟩ := hb
  rw [xo m hi hj]
  exact ⟨D,hd',hc,(he x (hp ▸ Or.inl hx')).1.trans
    ((hu i).monotone (singleton_subset_iff.mpr hx')),
    (he y (hp ▸ Or.inr hy')).2.trans ((hu j).monotone (singleton_subset_iff.mpr hy'))⟩


open scoped Classical in
/-- The new good and agent are both named none. The old agents give the
new good a unit bonus. The newcomer prizes the new good first and x second. -/
noncomputable def padded (v : Bool → Set G → ℕ) (x : G) :
    Option Bool → Set (Option G) → ℕ
  | some b, T => 2 * v b (some ⁻¹' T) + if none ∈ T then 1 else 0
  | none, T =>
    let w := Nat.card (Option G) + 1
    T.ncard + (if none ∈ T then 2 * w else 0) + (if some x ∈ T then w else 0)

omit [Finite G] in
theorem padded_old (v : Bool → Set G → ℕ) (x : G) (b : Bool) (T : Set G) :
    padded v x (some b) (some '' T) = 2 * v b T := by
  have h : Function.Injective (some : G → Option G) := fun _ _ e ↦ Option.some.inj e
  simp [padded,preimage_image_eq _ h]

theorem padded_strict {v : Bool → Set G → ℕ} (hv : ∀ b, StrictMono (v b)) (x : G)
    (l : Option Bool) : StrictMono (padded v x l) := by
  classical
  intro S T h
  have hn : none ∈ S → none ∈ T := fun e ↦ h.1 e
  cases l with
  | none =>
    have hx : some x ∈ S → some x ∈ T := fun e ↦ h.1 e
    have := ncard_lt_ncard h
    simp only [padded]
    split_ifs <;> first | omega | grind
  | some b =>
    have sub : some ⁻¹' S ⊆ some ⁻¹' T := preimage_mono h.1
    simp only [padded]
    by_cases he : some ⁻¹' T ⊆ some ⁻¹' S
    · have hne : none ∉ S ∧ none ∈ T := by
        obtain ⟨y,hy,hy'⟩ := exists_of_ssubset h
        cases y with
        | none => exact ⟨hy',hy⟩
        | some t => exact False.elim (hy' (he (show t ∈ some ⁻¹' T from hy)))
      rw [Subset.antisymm sub he]
      simp [hne]
    · have := hv b (show some ⁻¹' S ⊂ some ⁻¹' T from ⟨sub,he⟩)
      split_ifs <;> omega

/-- Every strictly increasing natural-valued two-agent instance on 4k+4
goods admits this three-agent extension with a fair Pareto optimum. -/
theorem padding_escape {v : Bool → Set G → ℕ} (hv : ∀ b, StrictMono (v b)) (x : G)
    (hk : 0 < k) (hm : Nat.card G = 4 * k + 4) :
    ∃ X, Feasible X ∧ (∀ y, ∃ l, y ∈ X l) ∧ Efficient (padded v x) X ∧
      UniformEF k (padded v x) X := by
  classical
  let B : Set (Option G) := {none,some x}
  let Z := fun l : Option Bool ↦ if l = none then B else ∅
  have only (l : Option Bool) (hi : l ≠ some true) (hj : l ≠ some false) : l = none := by
    cases l with
    | none => rfl
    | some b => cases b <;> contradiction
  have hb : B.ncard = 2 := ncard_pair (by simp)
  have hc : Nat.card (Option G) = Nat.card G + 1 := by
    let := Fintype.ofFinite G
    simp only [Nat.card_eq_fintype_card,Fintype.card_option]
  have hs : Bᶜ.ncard = 4 * k + 3 := by rw [ncard_compl,hb,hc]; omega
  have low (b : Bool) (y : Option G) (hy : y ∈ Bᶜ) :
      padded v x (some b) (B \ {some x}) ≤ padded v x (some b) {y} := by
    have eq : B \ {some x} = {none} := by ext; simp [B]
    rw [eq]
    cases y with
    | none => exact le_rfl
    | some t =>
      have ht := hv b (show (∅ : Set G) ⊂ {t} from empty_ssubset_singleton)
      have e₁ : some ⁻¹' ({none} : Set (Option G)) = (∅ : Set G) := by ext; simp
      have e₂ : some ⁻¹' ({some t} : Set (Option G)) = ({t} : Set G) := by ext; simp
      simp [padded,e₁,e₂]; omega
  refine retained_bundles (i := some true) (j := some false) (Z := Z)
    (by simp) hk (by omega : k < Bᶜ.ncard) hs.le (padded_strict hv x) ?_ ?_ ?_ ?_ ?_
  · intro l m y hl hm'
    unfold Z at hl hm'
    split_ifs at hl hm' <;> grind
  · intro y
    constructor
    · intro hy l hi hj
      rw [only l hi hj]; simpa [Z] using hy
    · intro h
      simpa [Z] using h none (by simp) (by simp)
  · intro l hi hj
    rw [only l hi hj]
    exact ⟨none,by simp [Z,B]⟩
  · intro l hi hj T h
    rw [only l hi hj] at h ⊢
    have hT := ncard_le_card T
    simp only [Z, ite_true, padded,hb, show none ∈ B by simp [B],
      show some x ∈ B by simp [B]] at h
    have hn : none ∈ T := by split_ifs at h <;> first | assumption | omega
    have hx : some x ∈ T := by split_ifs at h <;> first | assumption | omega
    simpa [Z,B] using (insert_subset hn (singleton_subset_iff.mpr hx))
  · intro l hi hj
    rw [only l hi hj]
    refine ⟨{some x}, by simp [Z,B], by simpa, ?_⟩
    intro y hy
    simpa [Z] using And.intro (low true y hy) (low false y hy)

/-- Keep a two-agent core and match the other agents to distinguished goods.
Only comparisons with *residual* bundles of at most q+1 goods are required. -/
theorem two_core [Finite I] {q : ℕ} (hij : i ≠ j)
    (hm : Nat.card G = Nat.card I + q) (hk : 0 < k)
    (lo : k < q + 2) (hi : q ≤ 4 * k + 1) (hu : ∀ l, StrictMono (u l))
    (f : (↥({i,j} : Set I)ᶜ) ≃ (↥Pᶜ))
    (high : ∀ l : ↥({i,j} : Set I)ᶜ, ∀ T, T ⊆ P → T.ncard ≤ q + 1 →
      u l.val T < u l.val {(f l).val}) :
    ∃ X, Feasible X ∧ (∀ x, ∃ l, x ∈ X l) ∧ Efficient u X ∧
      (∀ l, (X l).Nonempty) ∧ UniformEF k u X := by
  classical
  let S := ({i,j} : Set I)ᶜ
  have si : i ∉ S := by simp [S]
  have sj : j ∉ S := by simp [S]
  have cases (l) : l ∉ S → l = i ∨ l = j := by simp [S]; tauto
  have hc : S.ncard = Pᶜ.ncard := by
    simpa only [Nat.card_coe_set_eq] using Nat.card_congr f
  have size : P.ncard = q + 2 := by
    have hs : 2 + S.ncard = Nat.card I := by
      simpa only [ncard_pair hij] using ncard_add_ncard_compl ({i,j} : Set I)
    have := ncard_add_ncard_compl P
    omega
  obtain ⟨A,B,ha,hb,hd,hp,h₁,h₂,hopt⟩ :=
    pair_on (P := P) hk (by omega) (by omega) (hu i) (hu j)
  let Z (l : I) := if h : l ∈ S then ({(f ⟨l,h⟩).val} : Set G)
    else if l = i then A else B
  have zi : Z i = A := by simp [Z,si]
  have zj : Z j = B := by simp [Z,sj,hij.symm]
  have zs (l) (hl : l ∈ S) : Z l = {(f ⟨l,hl⟩).val} := by simp [Z,hl]
  have sub (l) (hl : l ∉ S) : Z l ⊆ P := by
    rw [← hp]
    rcases cases l hl with rfl | rfl
    · rw [zi]; exact subset_union_left
    · rw [zj]; exact subset_union_right
  have hz : Feasible Z := by
    intro l r x hl hr
    by_cases h : l ∈ S
    · rw [zs _ h,mem_singleton_iff] at hl
      subst x
      by_cases g : r ∈ S
      · rw [zs _ g,mem_singleton_iff] at hr
        exact congrArg Subtype.val (f.injective (Subtype.ext hr))
      exact False.elim ((f ⟨l,h⟩).property (sub r g hr))
    by_cases g : r ∈ S
    · rw [zs _ g,mem_singleton_iff] at hr
      subst x
      exact False.elim ((f ⟨r,g⟩).property (sub l h hl))
    rcases cases l h with rfl | rfl <;> rcases cases r g with rfl | rfl
    · rfl
    · exact False.elim (disjoint_left.mp hd (zi ▸ hl) (zj ▸ hr))
    · exact False.elim (disjoint_left.mp hd (zi ▸ hr) (zj ▸ hl))
    · rfl
  refine lift_group hu hk hm.le ⟨i,si⟩ hc hz ?_ ?_ sub ?_ ?_
  · intro l
    by_cases h : l ∈ S
    · rw [zs l h]; simp
    rcases cases l h with rfl | rfl
    · rwa [zi]
    · rwa [zj]
  · intro l hl T ht hn
    rw [zs l hl]
    exact high ⟨l,hl⟩ T ht hn
  · intro Y hy hsub hv l hl
    have hB : Y j ⊆ P \ Y i := fun _ he ↦
      ⟨hsub j sj he,fun h ↦ hij (hy h he)⟩
    have val := (hu j).monotone hB
    obtain ⟨ea,eb⟩ := hopt (Y i) (hsub i si) (by rw [← zi]; exact hv i si)
      (by rw [← zj]; exact (hv j sj).trans val)
    rcases cases l hl with rfl | rfl
    · rwa [zi]
    · rw [zj]; exact val.trans eb
  · intro l hl
    rcases cases l hl with rfl | rfl
    · obtain ⟨D,hd,hk',he⟩ := h₂
      rw [zi]
      refine ⟨D,hd,hk',fun r hr ↦ ?_⟩
      rcases cases r hr with rfl | rfl
      · rw [zi]; exact (hu _).monotone sdiff_subset
      · rwa [zj]
    · obtain ⟨D,hd,hk',he⟩ := h₁
      rw [zj]
      refine ⟨D,hd,hk',fun r hr ↦ ?_⟩
      rcases cases r hr with rfl | rfl
      · rwa [zi]
      · rw [zj]; exact (hu _).monotone sdiff_subset

end FairMany
