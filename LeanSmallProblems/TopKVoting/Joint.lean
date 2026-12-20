module

public import LeanSmallProblems.TopKVoting.Cut
public import Mathlib.Analysis.LocallyConvex.Separation

/-! # Joint restrictions on biased radii with a fixed winner

The same convex set of linear majorants works for all subsets of names,
all boxes and all zero sets. Auxiliary signed radii are clipped before
they are used in the distortion problem.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Joint
open Paper Biased TwoOmissions Cycles

variable {k n : ℕ} [NeZero n] {σ : Profile k n} {w c : Fin n} {L : ℝ}
  {x y p lo hi : Fin n → ℝ} {U : Finset (Fin n)}

def margin (σ : Profile k n) (L : ℝ) (w : Fin n) (x : Fin n → ℝ) :=
  share σ (fun i => suffix (σ.report i) x w - L * inversion (σ.report i) x)

lemma test (hl : 0 ≤ L) (hx : ∀ a, 0 ≤ x a) :
    value σ x w ≤ ENNReal.ofReal (1 + 2 * L) ↔ margin σ L w x ≤ 0 := by
  have hd (i) : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  have hs (i) : 0 ≤ suffix (σ.report i) x w := le_inf' _ _ fun a _ => hx a
  rw [value, ratio_le (sum_nonneg fun i _ => add_nonneg (hd i)
    (mul_nonneg (by norm_num) (hs i))) (sum_nonneg fun i _ => hd i)
    (by linarith : 1 ≤ 1 + 2 * L), sum_add_distrib, ← mul_sum, margin, share,
    div_le_iff₀ (by positivity), zero_mul, sum_sub_distrib, ← mul_sum]
  constructor <;> intro h <;> linarith

lemma ceiling (hl : 0 ≤ L) : margin σ L w x ≤ x w := by
  unfold margin
  refine le_trans ?_ (avg_const (σ := σ) (x w)).le
  exact mono _ fun i => (sub_le_self _ (mul_nonneg hl (le_max_left _ _))).trans
    (suffix_le (Or.inl rfl))

lemma combine (hl : 0 ≤ L) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * margin σ L w x + b * margin σ L w y ≤ margin σ L w (a • x + b • y) := by
  classical
  rw [margin,margin,← avg_mul,← avg_mul,← avg_add]
  apply mono
  intro i
  let r := σ.report i
  have h₁ : a * suffix r x w + b * suffix r y w ≤ suffix r (a • x + b • y) w := by
    apply le_inf'
    intro j hj
    exact add_le_add (mul_le_mul_of_nonneg_left (suffix_le (mem_filter.mp hj).2) ha)
      (mul_le_mul_of_nonneg_left (suffix_le (mem_filter.mp hj).2) hb)
  have hn : 0 ≤ a * inversion r x + b * inversion r y :=
    add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))
  have h₂ : inversion r (a • x + b • y) ≤ a * inversion r x + b * inversion r y := by
    apply max_le hn
    apply sup'_le
    rintro ⟨u,v⟩ _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split
    next h =>
      linarith only [mul_le_mul_of_nonneg_left (inversion_ge (x := x) h) ha,
        mul_le_mul_of_nonneg_left (inversion_ge (x := y) h) hb]
    next => exact hn
  dsimp [r] at h₁ h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hl]

lemma scale (hl : 0 ≤ L) {a : ℝ} (ha : 0 ≤ a) :
    a * margin σ L w x ≤ margin σ L w (a • x) := by
  simpa using combine (σ := σ) (w := w) (x := x) (y := x) hl ha (le_refl (0 : ℝ))

lemma shift (hl : 0 ≤ L) (a : ℝ) :
    margin σ L w x + a ≤ margin σ L w (x + a • 1) := by
  classical
  unfold margin
  refine le_trans (add_le_add le_rfl (avg_const (σ := σ) a).ge) ?_
  rw [← avg_add]
  apply mono
  intro i
  let r := σ.report i
  have h₁ : suffix r x w + a ≤ suffix r (x + a • 1) w := by
    apply le_inf'
    intro j hj
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact add_le_add (suffix_le (mem_filter.mp hj).2) le_rfl
  have h₂ : inversion r (x + a • 1) ≤ inversion r x := by
    apply max_le (le_max_left _ _)
    apply sup'_le
    rintro ⟨u,v⟩ _
    simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,add_sub_add_right_eq_sub]
    split
    next h => exact inversion_ge h
    next => exact le_max_left _ _
  dsimp [r] at h₁ h₂
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ hl]

lemma one_margin (hl : 0 ≤ L) : margin σ L w 1 = 1 := by
  have h : 0 ≤ margin σ L w 0 := by simpa using scale (σ := σ) (w := w) (x := 0) hl (le_refl 0)
  have h' := shift (σ := σ) (w := w) (x := 0) hl 1
  simp only [one_smul,zero_add] at h'
  exact le_antisymm (ceiling hl) (by linarith)

lemma continuous_margin : Continuous (margin σ L w) := by
  unfold margin share
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  apply Continuous.sub
  · unfold suffix
    apply Continuous.finset_inf'_apply
    exact fun j _ => continuous_apply j
  · apply continuous_const.mul
    unfold inversion
    apply continuous_const.max
    apply Continuous.finset_sup'_apply
    rintro ⟨u,v⟩ _
    by_cases h : Above (σ.report i) u v
    · simp only [ite_eq_left h]
      exact (continuous_apply u).sub (continuous_apply v)
    · simp only [ite_eq_right h]
      exact continuous_const

/-- A single set of signed coefficient vectors, independent of the constraints. -/
def Price (σ : Profile k n) (L : ℝ) (w : Fin n) (p : Fin n → ℝ) :=
  ∑ i, p i = 1 ∧ ∀ x, margin σ L w x ≤ ∑ i, p i * x i

omit [NeZero n] in
lemma linear_eval (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    ∑ i, f (Pi.single i 1) * x i = f x := by
  conv_rhs => rw [← univ_sum_single x, map_sum]
  apply sum_congr rfl
  intro i _
  have es : Pi.single i (x i) = x i • (Pi.single i 1 : Fin n → ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [es,map_smul,smul_eq_mul,mul_comm]

/-- Separation with one side open. Including zero in K fixes the sign.
Translation along the constant vector fixes the normalization. -/
theorem certificate (hl : 0 ≤ L) {K : Set (Fin n → ℝ)} (hc : Convex ℝ K) (hz : 0 ∈ K) :
    (∀ x ∈ K, margin σ L w x ≤ 0) ↔
    ∃ p, Price σ L w p ∧ ∀ x ∈ K, ∑ i, p i * x i ≤ 0 := by
  refine ⟨fun h => ?_,fun ⟨p,hp,he⟩ x hx => (hp.2 x).trans (he x hx)⟩
  let A := {x | 0 < margin σ L w x}
  have ha : Convex ℝ A := by
    intro x hx y hy a b h₁ h₂ hab
    change 0 < margin σ L w x at hx
    change 0 < margin σ L w y at hy
    apply lt_of_lt_of_le _ (combine hl h₁ h₂)
    rcases h₁.eq_or_lt with e|e
    · subst a
      simpa [show b = 1 by linarith] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos e hx) (mul_nonneg h₂ hy.le)
  have ho : IsOpen A := isOpen_lt continuous_const continuous_margin
  have hd : Disjoint A K := Set.disjoint_left.mpr fun x hx hy => (h x hy).not_gt hx
  obtain ⟨f,u,hu,hk⟩ := geometric_hahn_banach_open ha ho hc hd
  have h0 := hk _ hz
  rw [map_zero] at h0
  have h1 : f 1 < 0 :=
    (hu 1 (by change 0 < margin σ L w 1; rw [one_margin hl]; norm_num)).trans_le h0
  have h' : 0 ≤ u := by
    by_contra! hn
    have hm := hu ((u / f 1) • 1) (lt_of_lt_of_le
      (mul_pos (div_pos_of_neg_of_neg hn h1) (by rw [one_margin hl]; norm_num))
      (scale hl (div_pos_of_neg_of_neg hn h1).le))
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h1.ne] at hm
    exact lt_irrefl _ hm
  let p := fun i : Fin n => f (Pi.single i 1) / f 1
  have he (x : Fin n → ℝ) : ∑ i, p i * x i = f x / f 1 := by
    change _ = f.toLinearMap x / f 1
    rw [← linear_eval f.toLinearMap x,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    change f (Pi.single i 1) / f 1 * x i = f (Pi.single i 1) * x i / f 1
    ring
  refine ⟨p,⟨?_,?_⟩,?_⟩
  · simpa [div_self h1.ne] using he 1
  · intro x
    rw [he]
    by_contra! hb
    have hm := hu (x + (-(f x / f 1)) • 1)
      (lt_of_lt_of_le (by linarith : 0 < margin σ L w x + -(f x / f 1)) (shift hl _))
    rw [map_add,map_smul,smul_eq_mul,neg_mul,div_mul_cancel₀ _ h1.ne,add_neg_cancel] at hm
    exact h0.not_gt hm
  · intro x hx
    rw [he]
    exact div_nonpos_of_nonneg_of_nonpos (h'.trans (hk x hx)) h1.le

/-- Raising negative coordinates to zero only improves the margin. -/
lemma clip (hl : 0 ≤ L) : margin σ L w x ≤ margin σ L w (fun i => max 0 (x i)) := by
  classical
  apply mono
  intro i
  apply sub_le_sub
  · apply le_inf'
    intro j hj
    exact (suffix_le (mem_filter.mp hj).2).trans (le_max_right _ _)
  apply mul_le_mul_of_nonneg_left _ hl
  have hn : 0 ≤ inversion (σ.report i) x := le_max_left _ _
  apply max_le hn
  apply sup'_le
  rintro ⟨u,v⟩ _
  split
  next h =>
    apply sub_le_iff_le_add.mpr
    exact max_le (add_nonneg hn (le_max_left _ _))
      ((sub_le_iff_le_add.mp (inversion_ge h)).trans (by gcongr; exact le_max_right _ _))
  next => exact hn

def Box (U : Finset (Fin n)) (lo hi x : Fin n → ℝ) :=
  ∀ i ∈ U, lo i ≤ x i ∧ x i ≤ hi i

def Supported (U : Finset (Fin n)) (p : Fin n → ℝ) := ∀ i ∉ U, p i = 0

omit [NeZero n] in
lemma supported_sum (hp : Supported U p) (x : Fin n → ℝ) :
    ∑ i, p i * x i = ∑ i ∈ U, p i * x i := by
  symm
  exact sum_subset (subset_univ _) (fun i _ hi => by rw [hp i hi,zero_mul])

omit [NeZero n] in
lemma vanish (h : ∀ x : Fin n → ℝ, (∀ i ∈ U, x i = 0) → ∑ i, p i * x i ≤ 0) :
    Supported U p := by
  intro j hj
  have he := h (Pi.single j (p j)) (by
    intro i hi
    exact Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
  simp [Pi.single_apply] at he
  nlinarith

/-- The scale-zero slice lets us eliminate every unrestricted coordinate. -/
theorem box_safe (hl : 0 ≤ L) (hw : w ∈ U)
    (hn : ∀ i ∈ U, 0 ≤ lo i) (hb : ∀ i ∈ U, lo i ≤ hi i) :
    (∀ x, (∀ i, 0 ≤ x i) → Box U lo hi x → value σ x w ≤ ENNReal.ofReal (1 + 2 * L)) ↔
    ∃ p, Price σ L w p ∧ Supported U p ∧
      ∑ i ∈ U, max (p i * lo i) (p i * hi i) ≤ 0 := by
  let K : Set (Fin n → ℝ) := {x | ∃ s : ℝ, 0 ≤ s ∧
    ∀ i ∈ U, s * lo i ≤ x i ∧ x i ≤ s * hi i}
  have hc : Convex ℝ K := by
    rintro x ⟨s,hs,hx⟩ y ⟨t,ht,hy⟩ a b ha hb _
    refine ⟨a*s+b*t,by positivity,fun i hi' => ?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_left (hx i hi').1 ha)
        (mul_le_mul_of_nonneg_left (hy i hi').1 hb),
      add_le_add (mul_le_mul_of_nonneg_left (hx i hi').2 ha)
        (mul_le_mul_of_nonneg_left (hy i hi').2 hb)⟩
  have hz : 0 ∈ K := ⟨0,le_rfl,by simp⟩
  constructor
  · intro h
    have hh : ∀ x ∈ K, margin σ L w x ≤ 0 := by
      rintro x ⟨s,hs,hx⟩
      rcases hs.eq_or_lt with e|e
      · subst s
        exact (ceiling hl).trans (by simpa using (hx w hw).2)
      let y : Fin n → ℝ := s⁻¹ • x
      have hy : Box U lo hi (fun i => max 0 (y i)) := by
        intro i hi'
        have h₁ : lo i ≤ y i := by
          change lo i ≤ s⁻¹ * x i
          rw [le_inv_mul_iff₀ e]; exact (hx i hi').1
        have h₂ : y i ≤ hi i := by
          change s⁻¹ * x i ≤ hi i
          rw [inv_mul_le_iff₀ e]
          exact (hx i hi').2
        dsimp only
        rw [max_eq_right ((hn i hi').trans h₁)]
        exact ⟨h₁,h₂⟩
      have he := (test hl (fun i => le_max_left 0 (y i))).mp (h _ (fun i => le_max_left _ _) hy)
      exact nonpos_of_mul_nonpos_right
        ((scale hl (inv_pos.mpr e).le).trans ((clip hl).trans he)) (inv_pos.mpr e)
    obtain ⟨p,hp,hp'⟩ := (certificate hl hc hz).mp hh
    have hs : Supported U p := vanish fun x hx => hp' x ⟨0,le_rfl,by intro i hi; simp [hx i hi]⟩
    let z := fun i => if p i * lo i ≤ p i * hi i then hi i else lo i
    have he : z ∈ K := by
      refine ⟨1,zero_le_one,fun i h' => ?_⟩
      simp only [one_mul,z]
      split <;> simp [hb i h']
    refine ⟨p,hp,hs,le_trans (le_of_eq ?_) (hp' z he)⟩
    rw [supported_sum hs]
    apply sum_congr rfl
    intro i _
    unfold z
    split
    next he => exact max_eq_right he
    next he => exact max_eq_left (le_of_not_ge he)
  · rintro ⟨p,hp,hs,he⟩ x hx hx'
    apply (test hl hx).mpr
    refine (hp.2 x).trans ?_
    rw [supported_sum hs]
    apply le_trans _ he
    apply sum_le_sum
    intro i hi'
    rcases le_total 0 (p i) with h|h
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_left (hx' i hi').2 h)
    exact le_max_of_le_left (mul_le_mul_of_nonpos_left (hx' i hi').1 h)

/-- Fixing the radii in U leaves one strict linear test per supported price.
The remaining radii can depend on the prescribed tuple b. -/
theorem projection (hl : 0 ≤ L) (hw : w ∈ U) {b : Fin n → ℝ} (hn : ∀ i ∈ U, 0 ≤ b i) :
    (∃ x, (∀ i, 0 ≤ x i) ∧ (∀ i ∈ U, x i = b i) ∧
      ENNReal.ofReal (1 + 2 * L) < value σ x w) ↔
    ∀ p, Price σ L w p → Supported U p → 0 < ∑ i ∈ U, p i * b i := by
  have hh := not_congr (box_safe (σ := σ) hl hw hn (hi := b) (fun _ _ => le_rfl))
  simp only [Box,le_antisymm_iff.symm,max_self] at hh
  push Not at hh
  simpa only [eq_comm] using hh

/-- Every joint prescription in the box admits a violation. Compare box_safe:
here we minimize each linear form, and the quantifier over prices is universal. -/
theorem box_all (hl : 0 ≤ L) (hw : w ∈ U)
    (hn : ∀ i ∈ U, 0 ≤ lo i) (hb : ∀ i ∈ U, lo i ≤ hi i) :
    (∀ b, Box U lo hi b → ∃ x, (∀ i, 0 ≤ x i) ∧ (∀ i ∈ U, x i = b i) ∧
      ENNReal.ofReal (1 + 2 * L) < value σ x w) ↔
    ∀ p, Price σ L w p → Supported U p →
      0 < ∑ i ∈ U, min (p i * lo i) (p i * hi i) := by
  constructor
  · intro h p hp hs
    let b := fun i => if p i * lo i ≤ p i * hi i then lo i else hi i
    have he : Box U lo hi b := by
      intro i hi'
      unfold b
      split <;> simp [hb i hi']
    have hf := (projection hl hw (fun i hi' => (hn i hi').trans (he i hi').1)).mp (h b he) p hp hs
    refine hf.trans_le (le_of_eq ?_)
    apply sum_congr rfl
    intro i _
    unfold b
    split
    next h' => exact (min_eq_left h').symm
    next h' => exact (min_eq_right (le_of_not_ge h')).symm
  · intro h b h'
    apply (projection hl hw (fun i hi' => (hn i hi').trans (h' i hi').1)).mpr
    intro p hp hs
    apply (h p hp hs).trans_le
    apply sum_le_sum
    intro i hi'
    rcases le_total 0 (p i) with h|h
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (h' i hi').1 h)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_left (h' i hi').2 h)

/-- A suffix choice and an ordered comparison (equality means no charge). -/
def Move (r : Fin k ↪ Fin n) (w : Fin n) :=
  {t : Fin n × Fin n × Fin n // (w = t.1 ∨ Above r w t.1) ∧
    (t.2.1 = t.2.2 ∨ Above r t.2.1 t.2.2)}

instance {r : Fin k ↪ Fin n} : Finite (Move r w) := by unfold Move; infer_instance

def form (σ : Profile k n) (L : ℝ) (w : Fin n) (m : ∀ i, Move (σ.report i) w) :
    (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := share σ (fun i => x (m i).val.1 - L * (x (m i).val.2.1 - x (m i).val.2.2))
  map_add' x y := by
    rw [← avg_add]
    congr 1
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' a x := by
    simp only [RingHom.id_apply,smul_eq_mul,← avg_mul]
    congr 1
    ext i
    simp only [Pi.smul_apply,smul_eq_mul]
    ring

def row (σ : Profile k n) (L : ℝ) (w : Fin n) (m : ∀ i, Move (σ.report i) w) :=
  fun a => form σ L w m (Pi.single a 1)

lemma row_price (hl : 0 ≤ L) (m : ∀ i, Move (σ.report i) w) :
    Price σ L w (row σ L w m) := by
  have he := linear_eval (form σ L w m) 1
  refine ⟨?_,?_⟩
  · simp only [Pi.one_apply,mul_one] at he
    refine he.trans ?_
    simp [form,avg_const]
  · intro x
    unfold row
    rw [linear_eval]
    apply mono
    intro i
    apply sub_le_sub (suffix_le (m i).property.1)
    apply mul_le_mul_of_nonneg_left _ hl
    rcases (m i).property.2 with h|h
    · rw [h,sub_self]; exact le_max_left _ _
    · exact inversion_ge h

lemma active (x : Fin n → ℝ) :
    ∃ m, margin σ L w x = ∑ i, row σ L w m i * x i := by
  classical
  have local' (r : Fin k ↪ Fin n) : ∃ t : Move r w,
      suffix r x w = x t.val.1 ∧ inversion r x = x t.val.2.1 - x t.val.2.2 := by
    obtain ⟨a,ha,he⟩ := exists_mem_eq_inf' (s := univ.filter fun a => w = a ∨ Above r w a)
      ⟨w,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩ x
    by_cases h : inversion r x ≤ 0
    · refine ⟨⟨(a,w,w),(mem_filter.mp ha).2,Or.inl rfl⟩,he,?_⟩
      exact (le_antisymm h (le_max_left _ _)).trans (sub_self _).symm
    obtain ⟨⟨u,v⟩,_,hh⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
      (fun p : Fin n × Fin n => if Above r p.1 p.2 then x p.1 - x p.2 else 0)
    unfold inversion at h
    rw [hh] at h
    simp only [max_le_iff,le_refl,true_and,not_le] at h
    split at h
    next hv =>
      refine ⟨⟨(a,u,v),(mem_filter.mp ha).2,Or.inr hv⟩,he,?_⟩
      unfold inversion
      rw [hh,ite_eq_left hv,max_eq_right h.le]
    next => exact (lt_irrefl _ h).elim
  choose m hm using fun i => local' (σ.report i)
  refine ⟨m,?_⟩
  unfold row
  rw [linear_eval]
  change share σ _ = share σ _
  congr 1
  ext i
  rw [(hm i).1,(hm i).2]

/-- The apparently infinite majorant test is exactly a finite convex hull. -/
theorem price_hull (hl : 0 ≤ L) :
    Price σ L w p ↔ p ∈ convexHull ℝ (Set.range (row σ L w)) := by
  constructor
  · intro hp
    by_contra h
    obtain ⟨f,u,hu,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
      ((Set.finite_range (row σ L w)).isClosed_convexHull ℝ) h
    let x := fun i => f (Pi.single i 1)
    obtain ⟨m,hm⟩ := active (σ := σ) (w := w) (L := L) x
    have he (q : Fin n → ℝ) : ∑ i, q i * x i = f q := by
      simp_rw [mul_comm (q _)]; exact linear_eval f.toLinearMap q
    have hh := hp.2 x
    rw [hm,he,he] at hh
    exact (hf _ (subset_convexHull ℝ _ (Set.mem_range_self m))).not_ge (hh.trans hu.le)
  · intro hp
    have hc : Convex ℝ {q | Price σ L w q} := by
      rintro q ⟨hq,hq'⟩ r ⟨hr,hr'⟩ a b ha hb hab
      constructor
      · simp [sum_add_distrib,← mul_sum,hq,hr,hab]
      · intro x
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
          sum_add_distrib,← mul_sum]
        exact le_trans (by rw [← add_mul,hab,one_mul])
          (add_le_add (mul_le_mul_of_nonneg_left (hq' x) ha)
            (mul_le_mul_of_nonneg_left (hr' x) hb))
    exact convexHull_min (by rintro _ ⟨m,rfl⟩; exact row_price hl m) hc hp

/-- Common zeros have a different dual from a disjunction of zeros. -/
theorem common_zero (hl : 0 ≤ L) :
    (∀ x, (∀ i, 0 ≤ x i) → (∀ i ∈ U, x i = 0) →
      value σ x w ≤ ENNReal.ofReal (1 + 2 * L)) ↔
    ∃ p, Price σ L w p ∧ Supported U p ∧ ∀ i, 0 ≤ p i := by
  constructor
  · intro h
    let K := {x : Fin n → ℝ | ∀ i ∈ U, x i ≤ 0}
    have hc : Convex ℝ K := by
      intro x hx y hy a b ha hb _ i hi
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i hi))
        (mul_nonpos_of_nonneg_of_nonpos hb (hy i hi))
    have hh : ∀ x ∈ K, margin σ L w x ≤ 0 := by
      intro x hx
      have he := h (fun i => max 0 (x i)) (fun _ => le_max_left _ _)
        (fun i hi => max_eq_left (hx i hi))
      exact (clip hl).trans ((test hl (fun i => le_max_left _ _)).mp he)
    obtain ⟨p,hp,he⟩ := (certificate hl hc (fun _ _ => le_rfl)).mp hh
    refine ⟨p,hp,vanish (fun x hx => he x (fun i hi => (hx i hi).le)),fun i => ?_⟩
    have hn := he (Pi.single i (-1)) (by
      intro j _
      simp only [Pi.single_apply]
      split <;> norm_num)
    simpa [Pi.single_apply] using hn
  · rintro ⟨p,hp,hs,_⟩ x hx hz
    apply (test hl hx).mpr
    refine (hp.2 x).trans ?_
    rw [supported_sum hs]
    exact le_of_eq (sum_eq_zero fun i hi => by rw [hz i hi,mul_zero])

theorem core (hl : 0 ≤ L) :
    (∀ x, (∀ i, 0 ≤ x i) → x c = 0 →
      value σ x w ≤ ENNReal.ofReal (1 + 2 * L)) ↔
    Price σ L w (Pi.single c 1) := by
  constructor
  · intro h
    obtain ⟨p,hp,hs,_⟩ := (common_zero (σ := σ) (w := w) (U := {c}) hl).mp
      (fun x hx hz => h x hx (hz c (mem_singleton_self _)))
    have h₁ := supported_sum hs 1
    simp only [Pi.one_apply,mul_one,sum_singleton,hp.1] at h₁
    have he : p = Pi.single c 1 := by
      ext i
      by_cases hi : i = c
      · subst i; simp [h₁]
      simp [hi,hs i (by simpa using hi)]
    rwa [← he]
  · intro hp x hx hz
    apply (test hl hx).mpr
    simpa [Pi.single_apply,hz] using hp.2 x

theorem edge (hl : 0 ≤ L) (hh : High σ L w) :
    Edge σ L w c ↔ Pi.single c 1 ∉ convexHull ℝ (Set.range (row σ L w)) := by
  rw [← price_hull hl,← core hl,Edge,and_iff_right hh]
  push Not
  rfl

end TopKVoting.Joint
