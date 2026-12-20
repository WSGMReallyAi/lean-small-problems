module

public import LeanSmallProblems.CHSH.SharedNoise
public import Mathlib.Analysis.InnerProductSpace.Convex

/-! # Independently variable visibilities in parity laws

A local mask is the product of one sign per receiver and setting.
It can be multiplied into any branch without changing its owner.
On the saturated face, a row that cannot be isolated by such a mask
is rigid, even under mixtures of different owners.
-/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.Freedom
open Parity

variable {J Y E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Row (J Y : Type*) := J → Y

def mask (d : J → Y → Bool) (s : Row J Y) := chi (fun j => d j (s j))
def toggle (d e : J → Y → Bool) := fun j y => d j y ^^ e j y
omit [DecidableEq J] in
lemma mask_toggle (d e : J → Y → Bool) (s : Row J Y) :
    mask (toggle d e) s = mask d s * mask e s := chi_add _ _

omit [DecidableEq J] in
lemma mask_cases (d : J → Y → Bool) (s : Row J Y) :
    mask d s = 1 ∨ mask d s = -1 :=
  eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [sq, mask, chi_mul, one_pow])

def Isolate (S : Set (Row J Y)) (r : Row J Y) : Prop :=
  ∃ d, mask d r = -1 ∧ ∀ s ∈ S, mask d s = 1

def At (D : Set J) (W : Table J Y E) : Prop :=
  ∃ k ∈ D, ∃ d u, (∀ y, ‖u y‖ ≤ 1) ∧ W = atom k d u

variable {D : Set J} {S : Set (Row J Y)} {r : Row J Y} {T W U : Table J Y E}

lemma split_mask (k : J) (d : J → Y → Bool) (s : Row J Y) :
    mask d s = chi (base k d s) * sign (d k (s k)) := by
  rw [← chi_kick k, ← chi_add]
  unfold mask
  congr 1
  funext j
  by_cases h : j = k
  · subst j; simp [add, base, kick]
  · simp [add, base, kick, h]

lemma change_mask (k : J) (d e : J → Y → Bool) (u : Y → E) :
    (fun s => mask e s • atom k d u s) =
      atom k (toggle e d) (fun y => sign (e k y) • u y) := by
  funext s
  have eq : base k (toggle e d) s = add (base k e s) (base k d s) := by
    funext j
    by_cases h : j = k <;> simp [add, base, toggle, h]
  rw [atom, atom, split_mask k e, eq, chi_add, smul_smul, smul_smul]
  ring_nf

theorem twist (h : W ∈ K D) (e : J → Y → Bool) :
    (fun s => mask e s • W s) ∈ K D := by
  apply convexHull_min (t := {Z : Table J Y E | (fun s => mask e s • Z s) ∈ K D}) _ _ h
  · rintro _ ⟨k,hk,d,u,hu,rfl⟩
    change (fun s => mask e s • atom k d u s) ∈ K D
    rw [change_mask]
    exact subset_convexHull ℝ _ ⟨k,hk,_,_,fun y => by
      simpa [norm_smul, Real.norm_eq_abs] using hu y,rfl⟩
  · intro X hx Y' hy a b ha hb he
    have eq : (fun s => mask e s • (a • X + b • Y') s) =
        a • (fun s => mask e s • X s) + b • (fun s => mask e s • Y' s) := by
      funext s
      simp only [Pi.add_apply, Pi.smul_apply, smul_add]
      rw [smul_comm (mask e s) a, smul_comm (mask e s) b]
    change (fun s => mask e s • (a • X + b • Y') s) ∈ K D
    rw [eq]
    exact convex_convexHull ℝ _ hx hy ha hb he

def Agrees (S : Set (Row J Y)) (T W : Table J Y E) := ∀ s ∈ S, W s = T s

/-- Pass convex conclusions from saturated atoms to the saturated face. -/
theorem on_face (ht : ∀ s ∈ S, ‖T s‖ = 1) {P : Table J Y E → Prop}
    (cp : Convex ℝ {Z | P Z}) (h : ∀ Z, At D Z → Agrees S T Z → P Z)
    (hw : W ∈ K D) (he : Agrees S T W) : P W := by
  let B := {Z : Table J Y E | (∀ s, ‖Z s‖ ≤ 1) ∧ (Agrees S T Z → P Z)}
  suffices hf : K D ⊆ B from (hf hw).2 he
  apply convexHull_min
  · intro Z hz
    refine ⟨?_, h Z hz⟩
    obtain ⟨k,_,d,u,hu,rfl⟩ := hz
    exact fun s => by simpa [atom,norm_smul,Real.norm_eq_abs] using hu (s k)
  · rw [convex_iff_forall_pos]
    rintro X ⟨hx,px⟩ Z ⟨hz,pz⟩ a b ha hb hab
    constructor
    · intro s
      simp only [Pi.add_apply, Pi.smul_apply]
      apply (norm_add_le _ _).trans
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
      nlinarith [hx s,hz s]
    · intro hmix
      have eq (s) (hs : s ∈ S) : X s = T s ∧ Z s = T s := by
        have e : a • X s + b • Z s = T s := hmix s hs
        have ex : X s = Z s := by
          by_contra ne
          have hlt := norm_combo_lt_of_ne (hx s) (hz s) ne ha hb hab
          rw [e, ht s hs] at hlt
          exact lt_irrefl _ hlt
        rw [ex, ← add_smul, hab, one_smul] at e
        exact ⟨ex.trans e,e⟩
      exact cp (px (fun s hs => (eq s hs).1)) (pz (fun s hs => (eq s hs).2)) ha.le hb.le hab

theorem face_atom (ht : ∀ s ∈ S, ‖T s‖ = 1) (hw : W ∈ K D) (he : Agrees S T W) :
    ∃ X, At D X ∧ Agrees S T X :=
  on_face (P := fun _ => ∃ X, At D X ∧ Agrees S T X) ht
    (fun _ hx _ _ _ _ _ _ _ => hx) (fun X hX e => ⟨X,hX,e⟩) hw he

omit [Fintype J] [DecidableEq J] in
lemma colour_sep {x y : E} (_hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ∃ c : E → Bool, (∀ z, ‖z‖ = 1 → sign (c (-z)) = -sign (c z)) ∧
      sign (c x) = 1 ∧ sign (c y) = -1 := by
  classical
  let _ : LinearOrder E := linearOrderOfSTO (@WellOrderingRel E)
  let c := fun z : E => if z = x ∨ z = -y then false else
    if -z = x ∨ -z = -y then true else decide (z < -z)
  have ne (z : E) (hz : ‖z‖ = 1) : z ≠ -z := by
    intro h
    have ha : (2:ℝ) • z = 0 := by rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
    have := congrArg norm ha
    norm_num [norm_smul,hz] at this
  refine ⟨c,?_,by simp [c,sign],by simp [c,sign,Ne.symm hne,ne y hy]⟩
  intro z hz
  have hd : ¬ ((z = x ∨ z = -y) ∧ (-z = x ∨ -z = -y)) := by
    rintro ⟨h1|h1,h2|h2⟩
    · exact ne z hz (h1.trans h2.symm)
    · exact hne (h1.symm.trans (neg_injective h2))
    · exact hne (h2.symm.trans (by rw [h1,neg_neg]))
    · exact ne z hz (h1.trans h2.symm)
  by_cases h : z = x ∨ z = -y
  · have hh := fun hn => hd ⟨h,hn⟩
    simp only [c,neg_neg,ite_eq_right hh,ite_eq_left h]; rfl
  by_cases g : -z = x ∨ -z = -y
  · simp only [c,ite_eq_right h,ite_eq_left g]; norm_num [sign]
  simp only [c,neg_neg,ite_eq_right h,ite_eq_right g]
  rcases lt_or_gt_of_ne (ne z hz) with l|l <;>
    simp [sign,l,not_lt.mpr l.le]

lemma encode (ha : At D W) (c : E → Bool)
    (hc : ∀ z, ‖z‖ = 1 → sign (c (-z)) = -sign (c z)) :
    ∃ d, ∀ s, ‖W s‖ = 1 → mask d s = sign (c (W s)) := by
  obtain ⟨k,_,e,u,_,rfl⟩ := ha
  let d := fun (j : J) y => if j = k then c (u y) else e j y
  refine ⟨d,fun s hs => ?_⟩
  have eq : base k d s = base k e s := by
    funext j
    by_cases h : j = k <;> simp [base,d,h]
  rw [split_mask k d,eq, show d k (s k) = c (u (s k)) by simp [d],atom]
  have hu : ‖u (s k)‖ = 1 := by simpa [atom,norm_smul,Real.norm_eq_abs] using hs
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (chi_abs (base k e s)) with h|h
  · simp [h]
  · simp [h,hc _ hu]

omit [DecidableEq J] in
lemma covered (hn : ¬Isolate S r) (k : J) : ∃ s ∈ S, s k = r k := by
  classical
  by_contra! hh
  let d := fun (j : J) (y : Y) => if j = k ∧ y = r k then true else false
  have eq (s : Row J Y) : mask d s = sign (decide (s k = r k)) := by
    rw [← chi_kick k, mask]
    congr 1
    funext j
    by_cases h : j = k <;> simp [kick,d,h]
  apply hn
  refine ⟨d,by simp [eq,sign],fun s hs => ?_⟩
  simp [eq,hh s hs,sign]

lemma forced_norm (ht : ∀ s ∈ S, ‖T s‖ = 1) (hn : ¬Isolate S r)
    (ha : At D W) (he : Agrees S T W) : ‖W r‖ = 1 := by
  obtain ⟨k,_,d,u,_,rfl⟩ := ha
  obtain ⟨s,hs,eq⟩ := covered hn k
  have h : ‖atom k d u s‖ = 1 := (congrArg norm (he s hs)).trans (ht s hs)
  simpa [atom,norm_smul,Real.norm_eq_abs,eq] using h

theorem forced (ht : ∀ s ∈ S, ‖T s‖ = 1) (hn : ¬Isolate S r)
    (ha : At D U) (hu : Agrees S T U) (hw : W ∈ K D) (he : Agrees S T W) :
    W r = U r := by
  refine on_face (P := fun V => V r = U r) ht ?_ ?_ hw he
  · intro X hx Y' hy a b _ _ hab
    change X r = U r at hx
    change Y' r = U r at hy
    change a • X r + b • Y' r = U r
    rw [hx,hy, ← add_smul,hab,one_smul]
  · intro V hv e
    by_contra h
    have hx := forced_norm ht hn hv e
    have hy := forced_norm ht hn ha hu
    obtain ⟨c,hc,cp,cm⟩ := colour_sep hx hy h
    obtain ⟨d,hd⟩ := encode hv c hc
    obtain ⟨f,hf⟩ := encode ha c hc
    apply hn
    refine ⟨toggle d f,by rw [mask_toggle,hd r hx,hf r hy,cp,cm,one_mul],?_⟩
    intro s hs
    rw [mask_toggle,hd s (by rw [e s hs,ht s hs]), hf s (by rw [hu s hs,ht s hs]),
      e s hs,hu s hs,sign_mul]

open scoped RealInnerProductSpace
variable [Nonempty Y] [FiniteDimensional ℝ E]

def Partial (D : Set J) (S : Set (Row J Y)) (T : Table J Y E) :=
  ∃ P ∈ Physical D, ∀ s ∈ S, ∀ x, ‖x‖ = 1 → P s x = target T s x

theorem partial_iff :
    Partial D S T ↔ ∃ W ∈ K D, Agrees S T W := by
  constructor
  · rintro ⟨P,hp,h⟩
    rw [physical_eq] at hp
    obtain ⟨W,hw,e⟩ := Parity.extract hp
    refine ⟨W,hw,fun s hs => ?_⟩
    by_contra ne
    have hn : 0 < ‖W s - T s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    let x := ‖W s - T s‖⁻¹ • (W s - T s)
    have hx : ‖x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
    have eq := e s x
    rw [h s hs x hx,target_moment] at eq
    have hz : ⟪x,W s - T s⟫ = 0 := by rw [inner_sub_right,eq,sub_self]
    have hv : ⟪x,W s - T s⟫ = ‖W s - T s‖ := by
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp
    exact hn.ne (hz.symm.trans hv)
  · rintro ⟨W,hw,e⟩
    refine ⟨target W,physical_exact_iff.mpr hw,fun s hs x _ => ?_⟩
    funext a b
    simp only [target,e s hs]

/-- Remove the r-th coordinate from the constraints kept fixed. -/
def Separate (S : Set (Row J Y)) (r : Row J Y) := Isolate (S \ {r}) r

omit [Nonempty Y] [FiniteDimensional ℝ E] in
lemma adjust (hw : W ∈ K D) (h : Separate S r) {t : ℝ} (ht : |t| ≤ 1) :
    ∃ V ∈ K D, V r = t • W r ∧ Agrees (S \ {r}) W V := by
  obtain ⟨e,he,hg⟩ := h
  let a := (1+t)/2
  let b := (1-t)/2
  have ha : 0 ≤ a := by unfold a; linarith [(abs_le.mp ht).1]
  have hb : 0 ≤ b := by unfold b; linarith [(abs_le.mp ht).2]
  have heq : a+b=1 := by unfold a b; ring
  refine ⟨_,convex_convexHull ℝ _ hw (twist hw e) ha hb heq,?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,he,smul_smul, ← add_smul]
    rw [show a + b * -1 = t by unfold a b; ring]
  · intro s hs
    simp only [Pi.add_apply,Pi.smul_apply,hg s hs,one_smul, ← add_smul,heq]

omit [Nonempty Y] [FiniteDimensional ℝ E] in
theorem simultaneous (hw : W ∈ K D) (F : Set (Row J Y)) (hf : F.Finite)
    (hi : ∀ r ∈ F, Separate S r) (a : Row J Y → ℝ) (ha : ∀ r ∈ F, |a r| ≤ 1)
    (hsub : F ⊆ S) :
    ∃ V ∈ K D, (∀ s ∈ F, V s = a s • W s) ∧ Agrees (S \ F) W V := by
  classical
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨W,hw,by simp,fun _ _ => rfl⟩
  | @insert i F hn _ ih =>
    have ins : F ⊆ insert i F := Set.subset_insert i F
    obtain ⟨U,hu,e,g⟩ := ih (fun r hr => hi r (ins hr))
      (fun r hr => ha r (ins hr)) (ins.trans hsub)
    have h : i ∈ insert i F := Set.mem_insert i _
    obtain ⟨V,hv,m,p⟩ := adjust hu (hi i h) (ha i h)
    refine ⟨V,hv,?_,?_⟩
    · intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl|hs
      · rw [m,g _ ⟨hsub h,hn⟩]
      · exact (p s ⟨hsub (ins hs),fun h' => hn ((Set.mem_singleton_iff.mp h') ▸ hs)⟩).trans (e s hs)
    · rintro s ⟨hs,hn'⟩
      simp only [Set.mem_insert_iff, not_or] at hn'
      exact (p _ ⟨hs,hn'.1⟩).trans (g _ ⟨hs,hn'.2⟩)

omit [Nonempty Y] [FiniteDimensional ℝ E] in
theorem erase_rows (hw : W ∈ K D) (Z : Set (Row J Y)) (hz : Z.Finite)
    (hi : ∀ r ∈ Z, Isolate S r) :
    ∃ V ∈ K D, Agrees S W V ∧ ∀ s ∈ Z, V s = 0 := by
  classical
  induction Z, hz using Set.Finite.induction_on with
  | empty => exact ⟨W,hw,fun _ _ => rfl,by simp⟩
  | @insert i Z _ _ ih =>
    obtain ⟨U,hu,e,p⟩ := ih (fun r hr => hi r (Set.mem_insert_of_mem i hr))
    obtain ⟨d,hd,hg⟩ := hi i (Set.mem_insert i _)
    refine ⟨_,convex_convexHull ℝ _ hu (twist hu d) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num),?_,?_⟩
    · intro s hs
      simp only [Pi.add_apply, Pi.smul_apply,hg s hs,one_smul, ← add_smul]
      rw [show (1:ℝ)/2 + 1/2 = 1 by norm_num, one_smul,e s hs]
    · intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl|hs
      · simp [hd]
      · simp [p _ hs]

open scoped Classical in
def dial (T : Table J Y E) (F Z : Set (Row J Y)) (a : Row J Y → ℝ) : Table J Y E :=
  fun s => if s ∈ Z then 0 else if s ∈ F then a s • T s else T s

/-- S contains both the adjustable rows F and the fixed unit rows.
Z is prescribed zero. All other rows can be completed freely. -/
def Box (D : Set J) (T : Table J Y E) (S F Z : Set (Row J Y)) (lo : Row J Y → ℝ) :=
  ∀ a : Row J Y → ℝ, (∀ s ∈ F, lo s ≤ a s ∧ a s ≤ 1) →
    Partial D (S ∪ Z) (dial T F Z a)

/-- For each adjustable coordinate, one strictly smaller value suffices.
All interval choices use the same list D. -/
theorem box_iff {F Z : Set (Row J Y)} (hF : F.Finite) (hZ : Z.Finite)
    (hsub : F ⊆ S) (hd : Disjoint S Z) (ht : ∀ s ∈ S, ‖T s‖ = 1)
    (lo : Row J Y → ℝ) (hl : ∀ r ∈ F, -1 ≤ lo r ∧ lo r < 1) :
    Box D T S F Z lo ↔
      (∃ U, At D U ∧ Agrees S T U) ∧
      (∀ r ∈ F, Separate S r) ∧ (∀ r ∈ Z, Isolate S r) := by
  classical
  have hz (s) (hs : s ∈ S) : s ∉ Z := Set.disjoint_left.mp hd hs
  constructor
  · intro h
    obtain ⟨W,hw,e⟩ := partial_iff.mp (h (fun _ => 1) (fun s hs => ⟨(hl s hs).2.le, le_rfl⟩))
    have eg : Agrees S T W := by
      intro s hs
      rw [e s (.inl hs)]
      simp [dial,hz s hs]
    obtain ⟨U,hu,g⟩ := face_atom ht hw eg
    refine ⟨⟨U,hu,g⟩,?_,?_⟩
    · intro r hr
      by_contra hn
      let a := fun s => if s = r then lo r else 1
      have hval : ∀ s ∈ F, lo s ≤ a s ∧ a s ≤ 1 := by
        intro s hs
        by_cases hh : s = r
        · subst s; simp [a,(hl r hr).2.le]
        · simp [a,hh,(hl s hs).2.le]
      obtain ⟨V,hv,p⟩ := partial_iff.mp (h a hval)
      have ep : Agrees (S \ {r}) T V := by
        rintro s ⟨hs,hne⟩
        rw [p _ (.inl hs)]
        simp [dial,hz s hs,a,show s ≠ r from hne]
      have er := forced (S := S \ {r}) (T := T) (fun s hs => ht s hs.1) hn hu
        (fun s hs => g s hs.1) hv ep
      rw [p r (.inl (hsub hr)),g r (hsub hr)] at er
      have eq : lo r • T r = T r := by simpa [dial,hz r (hsub hr),hr,a] using er
      have nz : T r ≠ 0 := norm_ne_zero_iff.mp (by rw [ht r (hsub hr)]; norm_num)
      exact (hl r hr).2.ne (smul_left_injective ℝ nz (eq.trans (one_smul ℝ _).symm))
    · intro r hr
      by_contra hn
      have eq := forced ht hn hu g hw eg
      have ne := forced_norm ht hn hu g
      rw [← eq,e r (.inr hr)] at ne
      simp [dial,hr] at ne
  · rintro ⟨⟨U,hu,g⟩,hf,hi⟩ a ha
    have he : ∀ s ∈ F, |a s| ≤ 1 :=
      fun s hs => abs_le.mpr ⟨(hl s hs).1.trans (ha s hs).1,(ha s hs).2⟩
    have hu' : U ∈ K D := subset_convexHull ℝ _ hu
    obtain ⟨V,hv,v,w⟩ := simultaneous hu' F hF hf a he hsub
    obtain ⟨X,hx,p,q⟩ := erase_rows hv Z hZ hi
    apply partial_iff.mpr
    refine ⟨X,hx,fun s hs => ?_⟩
    rcases hs with hs|hs
    · rw [p s hs]
      by_cases h : s ∈ F
      · simp [dial,hz s hs,h,v s h,g s hs]
      · simp [dial,hz s hs,h,w s ⟨hs,h⟩,g s hs]
    · simp [q s hs,dial,hs]

end CHSH.Quantum.Shared.Freedom
