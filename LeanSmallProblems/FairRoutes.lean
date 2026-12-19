module

public import LeanSmallProblems.FairSingle

/-! Transport through arbitrarily many singletons, preserving all other pairs. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j i q b : I} {r k : ℕ}

noncomputable def singles (Y : I → Set G) (S : Set I) (i : I) : Set G := by
  classical
  exact if i ∈ S ∧ i ∉ Big Y then Y i else ∅

omit [Finite G] [Finite I] in
lemma singles_big (Y : I → Set G) : Big (singles Y univ) = Big Y := by
  classical
  ext i
  by_cases h : i ∈ Big Y
  · change (singles Y univ i).ncard ≠ 1 ↔ _
    simp [singles,h]
  have a : (Y i).ncard = 1 := not_not.mp h
  change (singles Y univ i).ncard ≠ 1 ↔ _
  simp [singles,h,a]

omit [Finite I] [Finite G] in
lemma singles_sat (sat : Saturated Z Y) : Saturated Z (singles Y univ) := by
  intro l h
  obtain ⟨t,a⟩ := sat l h
  have g : t ∉ Big Y := by simpa [Big,a] using h
  exact ⟨t,by simp [singles,g,a]⟩

omit [Finite I] [Finite G] in
/-- Edges into masked slots are impossible. -/
lemma edge_single {S : Set I} (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (v : u i (Z i) ≤ u i (singles Y S q)) :
    q ∈ S ∧ q ∉ Big Y ∧ u i (Z i) ≤ u i (Y q) := by
  unfold singles at v
  split at v
  · rename_i a; exact ⟨a.1,a.2,v⟩
  exact False.elim ((hu i (empty_ssubset.mpr (hz.ne i))).not_ge v)

omit [Finite I] [Finite G] in
lemma return_to (p : i ∈ Reach u Z (singles Y univ) j)
    {S : Set I} (cl : ClosedFor u Z (singles Y univ) S) (ji : j ∈ S)
    : i ∈ Reach u Z (singles Y S) j := by
  intro T t g
  apply And.left (b := i ∈ S)
  apply p (T ∩ S) _ ⟨g,ji⟩
  intro a m l v
  have sl := cl a m.2 l v
  refine ⟨t a m.1 l ?_,sl⟩
  unfold singles at *
  split at v <;> split <;> first | exact v | grind

omit [Finite G] in
lemma single_move {S : Set I} (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (p : q ∈ Reach u Z (singles Y S) j) (a : j ∈ S) :
    ∃ f : I → I, Injective f ∧ f q = j ∧
      (∀ l, l ≠ q → f l = l ∨ (f l ∉ Big Y ∧ u l (Z l) ≤ u l (Y (f l)))) ∧
      ∀ l ∉ S, f l = l := by
  obtain ⟨f,h,e,g⟩ := move p
  have alt (l) (ne : l ≠ q) : f l = l ∨
      (f l ∈ S ∧ f l ∉ Big Y ∧ u l (Z l) ≤ u l (Y (f l))) :=
    (g l ne).imp Eq.symm (edge_single hu hz)
  refine ⟨f,h,e,fun l t ↦ (alt l t).imp_right And.right,?_⟩
  intro l nl
  obtain ⟨d,ed⟩ := Finite.surjective_of_injective h l
  have dq : d ≠ q := by rintro rfl; exact nl (ed ▸ e.symm ▸ a)
  have dl := (alt d dq).resolve_right (fun t ↦ nl (ed ▸ t.1))
  exact (congrArg f (dl.symm.trans ed).symm).trans ed


omit [Finite G] [Finite I] in
lemma skip_first {P : Set I} (cl : ClosedFor u Z (singles Y univ) P)
    (hu : ∀ l, StrictMono (u l)) (hz : Good u Z) (p : b ∈ Reach u Z (singles Y univ) i)
    (n : b ∉ P) : b ∈ Reach u Z (singles Y Pᶜ) i := by
  intro T t a
  refine Or.resolve_left (p (P ∪ T) ?_ (.inr a)) n
  rintro g (v|v) l e
  · exact .inl (cl g v l e)
  by_cases h : l ∈ P
  · exact .inl h
  obtain ⟨_,m,y⟩ := edge_single hu hz e
  exact .inr (t _ v l (by simpa [singles,m,h] using y))

omit [Finite G] in
/-- Two paths can be chosen disjoint when the second endpoint is
outside the entire first reachable set. -/
theorem two_paths (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (pj : q ∈ Reach u Z (singles Y univ) j)
    (pi : b ∈ Reach u Z (singles Y univ) i)
    (out : b ∉ Reach u Z (singles Y univ) j) :
    ∃ f : I → I, Injective f ∧ f q = j ∧ f b = i ∧
      ∀ l, l ≠ q → l ≠ b → f l = l ∨ (f l ∉ Big Y ∧ u l (Z l) ≤ u l (Y (f l))) := by
  classical
  let P := Reach u Z (singles Y univ) j
  have cl := closed_reach u Z (singles Y univ) j
  have root : j ∈ P := root_mem _ _ _ _
  have no : i ∉ P := fun a ↦ out (nested a pi)
  obtain ⟨f,hf,eq,vf,off⟩ := single_move hu hz (return_to pj cl root) root
  obtain ⟨g,hg,eb,vg,onP⟩ := single_move hu hz (skip_first cl hu hz pi out) no
  have fixg (a) (e : a ∈ P) : g a = a := onP a (fun v ↦ v e)
  refine ⟨f ∘ g,hf.comp hg,by rw [comp_apply,fixg q pj,eq],
    by rw [comp_apply,eb,off _ no],?_⟩
  intro l a c
  rw [comp_apply]
  by_cases h : l ∈ P
  · rw [fixg _ h]; exact vf _ a
  have gn : g l ∉ P := fun v ↦ h (hg (fixg _ v).symm ▸ v)
  rw [off _ gn]; exact vg _ c

/-- Roots that may be omitted while still reaching everybody outside P. -/
def Covers (u : I → Set G → R) (Z : I → Set G) (D P : Set I) : Prop :=
  ∀ U, Big Z \ D ⊆ U → SinglesClosed u Z U → ∀ i ∉ P, i ∈ U

omit [Finite G] in
lemma expand_roots {P D P₀ : Set I} (c : Covers u Z D P₀) (inc : P₀ ⊆ P)
    (sub : D ⊆ P ∩ Big Z) (hz : Good u Z) (acc : Accessible u Z)
    (sat : Saturated Z Y) (hj : j ∈ Big Y)
    (cl : ClosedFor u Z (singles Y univ) P) (a : j ∈ P) :
    ∃ E, D ⊆ E ∧ E ⊆ P ∩ Big Z ∧ (P ∩ Big Y).ncard ≤ E.ncard ∧ Covers u Z E P := by
  classical
  obtain ⟨lim,_,_⟩ := omit_roots hz acc (singles_sat sat)
    (by rwa [singles_big] : j ∈ Big (singles Y univ)) cl a
  rw [singles_big] at lim
  let L := Exits u Z P
  have rooted (l : L) :
      ∃ b ∈ Big Z \ D, ∀ V, b ∈ V → SinglesClosed u Z V → l.val ∈ V := by
    let U := {t | ∃ b ∈ Big Z \ D, ∀ V, b ∈ V → SinglesClosed u Z V → t ∈ V}
    apply c U _ _ l.val (fun g ↦ l.property.2.1 (inc g))
    · exact fun b hb ↦ ⟨b,hb,fun _ h _ ↦ h⟩
    rintro i ⟨b,hb,he⟩ t ht v
    exact ⟨b,hb,fun V h e ↦ e i (he V h e) t ht v⟩
  choose f hf path using rooted
  let E := (P ∩ Big Z) \ range f
  have cnt := ncard_inter_add_ncard_sdiff_eq_ncard (P ∩ Big Z) (range f)
  have bound := (ncard_le_ncard (show (P ∩ Big Z) ∩ range f ⊆ range f from
    inter_subset_right)).trans (show (range f).ncard ≤ Nat.card L by
      rw [← image_univ]; apply le_trans ncard_image_le; rw [ncard_univ])
  rw [Nat.card_coe_set_eq] at bound
  refine ⟨E,fun i h ↦ ⟨sub h,?_⟩,sdiff_subset,by unfold E; unfold L at bound; omega,?_⟩
  · rintro ⟨l,rfl⟩; exact (hf l).2 h
  intro U all cl' i hi
  have big : Big Z ⊆ P ∪ U := by
    intro l hl
    by_cases e : l ∈ P
    · exact .inl e
    exact .inr (all ⟨hl,fun h ↦ e h.1.1⟩)
  have closed : SinglesClosed u Z (P ∪ U) := by
    rintro t (h|h) l hl v
    · by_cases e : l ∈ P
      · exact .inl e
      let y : L := ⟨l,hl,e,t,h,v⟩
      exact .inr (path y U (all ⟨(hf y).1,fun g ↦ g.2 ⟨y,rfl⟩⟩) cl')
    exact .inr (cl' t h l hl v)
  exact (acc _ big closed i).resolve_left hi


/-- Each omitted original block costs at least one unit of slack,
unless the whole block returns or a strict improvement is possible. -/
lemma lost_units {P D : Set I} (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (opt : LocalBest u Z r) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (low : ∀ x ∈ Y j, ∀ i, u i {x} < u i (Z i)) (hr : 2 ≤ r)
    (cov : Covers u Z D P) (sub : D ⊆ Big Z)
    (avoid : ∀ A ⊆ Y j \ Items Z D, Piece u Z A → A.ncard ≤ r →
      ∀ i ∈ P, u i A ≤ u i (Z i))
    (cost : ∀ i ∈ D, (Y j ∩ Z i).ncard < r)
    (ne : (Big Z \ D).Nonempty) :
    (Y j).ncard + D.ncard < (Big Z).ncard * r := by
  let V := Y j \ Items Z D
  have inc : V ⊆ Items Z (Big Z \ D) ∪ Free Z := by
    rintro x ⟨hx,hn⟩
    by_cases e : x ∈ Free Z
    · exact .inr e
    simp only [Free,mem_ofPred_eq,not_forall,not_not] at e
    obtain ⟨i,hi⟩ := e
    refine .inl ⟨i,⟨?_,fun a ↦ hn ⟨i,a,hi⟩⟩,hi⟩
    intro h
    have eq := eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hi)
      (by rw [ncard_singleton,show (Z i).ncard = 1 from h])
    exact (low x hx i).ne (congrArg (u i) eq)
  have lim := parts_local hu hz opt hv bad size cov ne sdiff_subset sdiff_subset inc
    (fun x hx ↦ low x hx.1) avoid
  have bound : (Y j ∩ Items Z D).ncard ≤ D.ncard * (r - 1) := by
    have h : Y j ∩ Items Z D ⊆ Items (fun i ↦ Y j ∩ Z i) D := by
      rintro x ⟨hx,i,hi,e⟩; exact ⟨i,hi,hx,e⟩
    exact (ncard_le_ncard h).trans (count _ _ _ (fun i hi ↦ Nat.le_sub_one_of_lt (cost i hi)))
  have eq : D.ncard * (r - 1) + D.ncard = D.ncard * r := by
    rw [← Nat.mul_succ,show (r - 1).succ = r by omega]
  have := ncard_inter_add_ncard_sdiff_eq_ncard (Y j) (Items Z D)
  rw [← ncard_sdiff_add_ncard_of_subset sub,Nat.add_mul]
  omega

end FairMany.Growing
