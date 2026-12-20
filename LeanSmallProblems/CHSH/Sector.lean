module

public import LeanSmallProblems.CHSH.Plane
public import LeanSmallProblems.CHSH.Qubit

/-!
# Gluing arbitrary families of correlations in a closed quadrant
We keep the signs of the targets. Directions in a common right angle
are written in an adapted basis, with independently oriented axes.
-/

@[expose] public section
noncomputable section
open Set
namespace CHSH.Quantum.Plane

structure Ray where
  z : ℝ
  x : ℝ
  unit : z ^ 2 + x ^ 2 = 1

def Ray.Pos (n : Ray) : Prop := 0 ≤ n.z ∧ 0 ≤ n.x
def proj (n : Ray) (u v : ℝ) := n.z * u + n.x * v
def det (n : Ray) (u v : ℝ) := n.x * u - n.z * v
def Disk (u v : ℝ) := 0 ≤ u ∧ 0 ≤ v ∧ u ^ 2 + v ^ 2 ≤ 1
def Strip (n : Ray) (t u v : ℝ) := t ^ 2 + det n u v ^ 2 ≤ 1
def Pass (n : Ray) (t u v : ℝ) := t ^ 2 ≤ proj n u v ^ 2

lemma split (n : Ray) (u v : ℝ) :
    proj n u v ^ 2 + det n u v ^ 2 = u ^ 2 + v ^ 2 := by
  unfold proj det
  linear_combination (u ^ 2 + v ^ 2) * n.unit

variable {n m : Ray} {u v t s a b c : ℝ}

lemma Pass.strip (h : Pass n t u v) (d : Disk u v) : Strip n t u v := by
  unfold Pass at h
  unfold Strip
  linarith [split n u v, d.2.2]

lemma Strip.pass (h : Strip n t u v) (d : u ^ 2 + v ^ 2 = 1) : Pass n t u v := by
  unfold Strip at h
  unfold Pass
  linarith [split n u v]

lemma Pass.mono (h : Pass n t u v) (p : n.Pos) (d : Disk u v)
    {r w : ℝ} (hu : u ≤ r) (hv : v ≤ w) : Pass n t r w := by
  apply le_trans h
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg p.1 d.1) (mul_nonneg p.2 d.2.1))
    (add_le_add (mul_le_mul_of_nonneg_left hu p.1) (mul_le_mul_of_nonneg_left hv p.2)) _

lemma Effect.diag (h : Effect a b c) : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 := by
  have l := h 1 0
  have r := h 0 1
  norm_num [quad] at l r
  exact ⟨l.1, l.2, r⟩

lemma Effect.flip (h : Effect a b c) : Effect (1 - c) b (1 - a) := by
  intro z x
  have e := h x (-z)
  unfold quad at *
  constructor <;> linarith [e.1, e.2]

lemma Effect.off (h : Effect a b c) : b ≤ √a * √c := by
  obtain ⟨ha, ha', hc, hc'⟩ := h.diag
  have aux := (h (√c) (-√a)).1
  unfold quad at aux
  rw [neg_sq, Real.sq_sqrt hc, Real.sq_sqrt ha] at aux
  rcases ha.eq_or_lt with e | e
  · have k := (h 1 (-b)).1
    unfold quad at k
    rw [← e, Real.sqrt_zero, zero_mul]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg b)]
  rcases hc.eq_or_lt with f | f
  · have k := (h (-b) 1).1
    unfold quad at k
    rw [← f, Real.sqrt_zero, mul_zero]
    nlinarith [mul_le_mul_of_nonneg_right ha' (sq_nonneg b)]
  apply le_of_mul_le_mul_left _ (mul_pos (Real.sqrt_pos.mpr e) (Real.sqrt_pos.mpr f))
  rw [← sq, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hc]
  linarith

lemma Effect.pass (h : Effect a b c) (p : n.Pos) (l : t ^ 2 ≤ quad a b c n.z n.x) :
    Pass n t (√a) (√c) := by
  refine l.trans ?_
  unfold proj quad
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt h.diag.1, Real.sq_sqrt h.diag.2.2.1]
  linarith only [mul_le_mul_of_nonneg_right h.off (mul_nonneg p.1 p.2)]

lemma Effect.strip (h : Effect a b c) (p : n.Pos)
    (l : t ^ 2 + quad a b c n.x (-n.z) ≤ 1) : Strip n t (√a) (√c) := by
  refine le_trans (add_le_add le_rfl ?_) l
  unfold det quad
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt h.diag.1, Real.sq_sqrt h.diag.2.2.1]
  linarith only [mul_le_mul_of_nonneg_right h.off (mul_nonneg p.1 p.2)]

lemma Effect.disk (h : Effect a b c) (hs : a + c ≤ 1) : Disk (√a) (√c) := by
  refine ⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, ?_⟩
  rwa [Real.sq_sqrt h.diag.1, Real.sq_sqrt h.diag.2.2.1]

lemma extend (d : Disk u v) (p : n.Pos) (h : Strip n t u v) :
    ∃ r w : ℝ, Disk r w ∧ r ^ 2 + w ^ 2 = 1 ∧ u ≤ r ∧ v ≤ w ∧ Pass n t r w := by
  let y := √(1 - det n u v ^ 2)
  have he : y ^ 2 = 1 - det n u v ^ 2 := by
    apply Real.sq_sqrt
    linarith [split n u v, sq_nonneg (proj n u v), d.2.2]
  let k := y - proj n u v
  have hk : 0 ≤ k := sub_nonneg.mpr (le_of_sq_le_sq (by linarith [split n u v, d.2.2])
    (Real.sqrt_nonneg _))
  let r := u + k * n.z
  let w := v + k * n.x
  have e : proj n r w = y := by
    unfold r w proj
    have hk' : k + (n.z * u + n.x * v) = y := by unfold k proj; ring
    linear_combination k * n.unit + hk'
  have f : det n r w = det n u v := by unfold r w det; ring
  have unit : r ^ 2 + w ^ 2 = 1 := by rw [← split n, e, f, he]; ring
  have hr : u ≤ r := le_add_of_nonneg_right (mul_nonneg hk p.1)
  have hw : v ≤ w := le_add_of_nonneg_right (mul_nonneg hk p.2)
  refine ⟨r, w, ⟨d.1.trans hr, d.2.1.trans hw, unit.le⟩, unit, hr, hw, Strip.pass ?_ unit⟩
  unfold Strip
  rwa [f]


variable {E I : Type*} {o : E → I} {N : E → Ray} {T : E → ℝ}

def Product (o : E → I) (N : E → Ray) (T : E → ℝ) (i : I) :=
  ∃ u v, Disk u v ∧ ∀ e, o e = i → Pass (N e) (T e) u v

def PairMatrix (o : E → I) (N : E → Ray) (T : E → ℝ) :=
  (∀ e, T e ^ 2 ≤ 1) ∧ ∀ i j, i ≠ j → ∃ a b c, Effect a b c ∧
    (∀ e, o e = i → T e ^ 2 ≤ quad a b c (N e).z (N e).x) ∧
    (∀ e, o e = j → T e ^ 2 + quad a b c (N e).x (-(N e).z) ≤ 1)

def Branch (o : E → I) (N : E → Ray) (T : E → ℝ) :=
  ∃ u v, Disk u v ∧ ∃ S : Set I, S.Subsingleton ∧
    (∀ e, Strip (N e) (T e) u v) ∧ ∀ e, o e ∉ S → Pass (N e) (T e) u v

def Both (o : E → I) (N : E → Ray) (T : E → ℝ) (i j : I) :=
  ∃ u v, Disk u v ∧ (∀ e, o e = i → Pass (N e) (T e) u v) ∧
    ∀ e, o e = j → Strip (N e) (T e) u v

lemma pair_branch (p : ∀ e, (N e).Pos) (h : PairMatrix o N T) {i j : I} (ne : i ≠ j) :
    Both o N T i j ∨ Both o N T j i := by
  obtain ⟨a, b, c, m, f, g⟩ := h.2 i j ne
  rcases le_total (a + c) 1 with l | l
  · exact Or.inl ⟨_, _, m.disk l, fun e he => m.pass (p e) (f e he),
      fun e he => m.strip (p e) (g e he)⟩
  · refine Or.inr ⟨_, _, m.flip.disk (by linarith), fun e he => m.flip.pass (p e) ?_,
      fun e he => m.flip.strip (p e) ?_⟩
    · have r := g e he
      unfold quad at *
      linarith [(N e).unit]
    · have r := f e he
      unfold quad at *
      linarith [(N e).unit]

def arc (n : Ray) (t : ℝ) : Set ℝ :=
  Icc 0 1 ∩ {r | Strip n t r (√(1 - r ^ 2))}

lemma closed_arc (n : Ray) (t : ℝ) : IsCompact (arc n t) := by
  apply isCompact_Icc.inter_right
  unfold Strip det
  apply isClosed_le _ continuous_const
  fun_prop

lemma onArc (d : Disk u v) (hd : u ^ 2 + v ^ 2 = 1) (h : Pass n t u v) : u ∈ arc n t := by
  refine ⟨⟨d.1, by nlinarith [sq_nonneg v]⟩, ?_⟩
  change Strip n t u (√(1 - u ^ 2))
  rw [show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq d.2.1]
  exact h.strip d

lemma arc_mono (p : n.Pos) (h : u ∈ arc n t) (g : v ∈ arc n t)
    (lo : u ≤ s) (hi : s ≤ v) : s ∈ arc n t := by
  have f (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      det n a (√(1 - a ^ 2)) ≤ det n b (√(1 - b ^ 2)) :=
    sub_le_sub (mul_le_mul_of_nonneg_left hab p.2)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_left
        (pow_le_pow_left₀ ha hab _) _)) p.1)
  have l := f u s h.1.1 lo
  have r := f s v (h.1.1.trans lo) hi
  refine ⟨⟨h.1.1.trans lo, hi.trans g.1.2⟩, ?_⟩
  change Strip n t s (√(1 - s ^ 2))
  have h₁ : Strip n t u (√(1 - u ^ 2)) := h.2
  have h₂ : Strip n t v (√(1 - v ^ 2)) := g.2
  unfold Strip at *
  rcases le_total 0 (det n s (√(1 - s ^ 2))) with h₀ | h₀
  · exact (add_le_add le_rfl (pow_le_pow_left₀ h₀ r _)).trans h₂
  · nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr l)
      (neg_nonneg.mpr (add_nonpos (l.trans h₀) h₀))]

lemma arc_pair (p : ∀ e, (N e).Pos) (h : PairMatrix o N T)
    (hp : ∀ i, Product o N T i) (e f : E) :
    ∃ r, r ∈ arc (N e) (T e) ∧ r ∈ arc (N f) (T f) := by
  have aux (i j : E) (d : Both o N T (o i) (o j)) :
      ∃ r, r ∈ arc (N i) (T i) ∧ r ∈ arc (N j) (T j) := by
    obtain ⟨u, v, hd, l, r⟩ := d
    obtain ⟨a, b, ha, he, hu, hv, k⟩ := extend hd (p j) (r j rfl)
    exact ⟨a, onArc ha he ((l i rfl).mono (p i) hd hu hv), onArc ha he k⟩
  by_cases ne : o e = o f
  · obtain ⟨u, v, hd, k⟩ := hp (o e)
    exact aux e f ⟨u, v, hd, k, fun i hi => (k i (hi.trans ne.symm)).strip hd⟩
  rcases pair_branch p h ne with d | d
  · exact aux e f d
  · obtain ⟨r, l, g⟩ := aux f e d
    exact ⟨r, g, l⟩

lemma common_arc (p : ∀ e, (N e).Pos)
    (h : ∀ e f, ∃ r, r ∈ arc (N e) (T e) ∧ r ∈ arc (N f) (T f)) :
    ∃ u v, Disk u v ∧ ∀ e, Pass (N e) (T e) u v := by
  have ne (e) : (arc (N e) (T e)).Nonempty := (h e e).imp fun _ k => k.1
  choose m hm using fun e => (closed_arc _ _).exists_isLeast (ne e)
  let A := insert 0 (range m)
  have hb : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro _ (rfl | ⟨e, rfl⟩)
    · exact zero_le_one
    · exact (hm e).1.1.2
  let u := sSup A
  have hu : 0 ≤ u := le_csSup hb (Or.inl rfl)
  have hu' : u ≤ 1 := by
    apply csSup_le (show A.Nonempty from ⟨0, Or.inl rfl⟩)
    rintro _ (rfl | ⟨e, rfl⟩)
    · exact zero_le_one
    · exact (hm e).1.1.2
  have he : u ^ 2 + (√(1 - u ^ 2)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  refine ⟨u, _, ⟨hu, Real.sqrt_nonneg _, he.le⟩, fun e => Strip.pass ?_ he⟩
  obtain ⟨v, hv⟩ := (closed_arc _ _).exists_isGreatest (ne e)
  have hi : u ≤ v := by
    apply csSup_le (show A.Nonempty from ⟨0, Or.inl rfl⟩)
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hv.1.1.1
    obtain ⟨r, hi, hr⟩ := h i e
    exact ((hm i).2 hi).trans (hv.2 hr)
  exact (arc_mono (p e) (hm e).1 hv.1 (le_csSup hb (Or.inr ⟨e, rfl⟩)) hi).2


def region (o : E → I) (N : E → Ray) (T : E → ℝ) (i : I) : Set (ℝ × ℝ) :=
  {r | Disk r.1 r.2 ∧ ∀ e, o e = i → Strip (N e) (T e) r.1 r.2}

lemma region_compact (o : E → I) (N : E → Ray) (T : E → ℝ) (i : I) :
    IsCompact (region o N T i) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := ((0 : ℝ), (0 : ℝ))) (b := (1, 1)))
  · unfold region Disk
    simp only [ofPred_and]
    refine IsClosed.inter (IsClosed.inter (isClosed_le continuous_const continuous_fst)
      (IsClosed.inter (isClosed_le continuous_const continuous_snd) (isClosed_le ?_
        continuous_const))) ?_
    · fun_prop
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro e
    apply isClosed_iInter
    intro _
    unfold Strip det
    apply isClosed_le _ continuous_const
    fun_prop
  · rintro ⟨u, v⟩ ⟨⟨hu, hv, he⟩, _⟩
    change u ^ 2 + v ^ 2 ≤ 1 at he
    exact ⟨⟨hu, hv⟩, ⟨show u ≤ 1 by nlinarith [sq_nonneg v],
      show v ≤ 1 by nlinarith [sq_nonneg u]⟩⟩

lemma Strip.join {r w : ℝ} (p : n.Pos) (h : Strip n t u v) (g : Strip n t r w) :
    Strip n t (max u r) (max v w) := by
  have l : det n (max u r) (max v w) ≤ max (det n u v) (det n r w) := by
    unfold det
    rw [mul_max_of_nonneg _ _ p.2, ← max_sub_sub_right]
    exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) p.1) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) p.1) _)
  have k : -det n (max u r) (max v w) ≤ max (-det n u v) (-det n r w) := by
    unfold det
    simp only [neg_sub]
    rw [mul_max_of_nonneg _ _ p.1, ← max_sub_sub_right]
    exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) p.2) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) p.2) _)
  unfold Strip at *
  have f {a b : ℝ} (ha : t ^ 2 + a ^ 2 ≤ 1) (hb : t ^ 2 + b ^ 2 ≤ 1)
      {x : ℝ} (hx : 0 ≤ x) (le : x ≤ max a b) : t ^ 2 + x ^ 2 ≤ 1 := by
    rcases le_max_iff.mp le with e | e
    · exact (add_le_add le_rfl (pow_le_pow_left₀ hx e _)).trans ha
    · exact (add_le_add le_rfl (pow_le_pow_left₀ hx e _)).trans hb
  rcases le_total 0 (det n (max u r) (max v w)) with e | e
  · exact f h g e l
  · simpa only [neg_sq] using f (by rw [neg_sq]; exact h) (by rw [neg_sq]; exact g)
      (neg_nonneg.mpr e) k

lemma region_mem {i : I} (hn : ¬ Product o N T i) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ e, o e = i → Strip (N e) (T e) u v) : (u, v) ∈ region o N T i := by
  refine ⟨⟨hu, hv, ?_⟩, h⟩
  change u ^ 2 + v ^ 2 ≤ 1
  by_contra! hl
  let d := √(u ^ 2 + v ^ 2)
  have hd : d ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt (by linarith)
  have hpos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have he : (u / d) ^ 2 + (v / d) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hd, div_self (by positivity)]
  apply hn
  refine ⟨_, _, ⟨div_nonneg hu hpos.le, div_nonneg hv hpos.le, he.le⟩, fun e hi => Strip.pass ?_ he⟩
  have g := h e hi
  unfold Strip at *
  rw [show det (N e) (u / d) (v / d) = det (N e) u v / d by unfold det; ring, div_pow]
  exact (add_le_add le_rfl (div_le_self (sq_nonneg _) (by linarith : 1 ≤ d ^ 2))).trans g

/-- If a receiver cannot be a spectator, its feasible set of Bloch
vectors has a greatest point in the coordinatewise order. -/
theorem greatest (p : ∀ e, (N e).Pos) (bnd : ∀ e, T e ^ 2 ≤ 1)
    {i : I} (hn : ¬ Product o N T i) : ∃ r, IsGreatest (region o N T i) r := by
  have ne : (region o N T i).Nonempty := by
    refine ⟨(0, 0), region_mem hn le_rfl le_rfl fun e _ => ?_⟩
    simpa [Strip, det] using bnd e
  obtain ⟨r, hr, hm⟩ := (region_compact o N T i).exists_isMaxOn ne
    (continuous_fst.add continuous_snd).continuousOn
  refine ⟨r, hr, ?_⟩
  intro w hw
  have h := region_mem hn (hr.1.1.trans (le_max_left _ w.1))
    (hr.1.2.1.trans (le_max_left _ w.2)) fun e hi =>
      Strip.join (p e) (hr.2 e hi) (hw.2 e hi)
  have k : max r.1 w.1 + max r.2 w.2 ≤ r.1 + r.2 := hm h
  exact ⟨by linarith [le_max_right r.1 w.1, le_max_left r.2 w.2],
    by linarith [le_max_left r.1 w.1, le_max_right r.2 w.2]⟩

theorem glue (p : ∀ e, (N e).Pos) (h : PairMatrix o N T) : Branch o N T := by
  by_cases hp : ∀ i, Product o N T i
  · obtain ⟨u, v, hd, k⟩ := common_arc p (arc_pair p h hp)
    exact ⟨u, v, hd, ∅, subsingleton_empty, fun e => (k e).strip hd, fun e _ => k e⟩
  push Not at hp
  obtain ⟨i, hi⟩ := hp
  obtain ⟨r, hr, hm⟩ := greatest p h.1 hi
  have f (e) (he : o e ≠ i) : Pass (N e) (T e) r.1 r.2 := by
    rcases pair_branch p h he with ⟨u, v, d, l, g⟩ | ⟨u, v, d, l, _⟩
    · have he' : (u, v) ≤ r := hm (show (u, v) ∈ region o N T i from ⟨d, g⟩)
      exact (l e rfl).mono (p e) d he'.1 he'.2
    · exact (hi ⟨u, v, d, l⟩).elim
  refine ⟨r.1, r.2, hr.1, {i}, subsingleton_singleton, ?_, f⟩
  intro e
  by_cases he : o e = i
  · exact hr.2 e he
  · exact (f e he).strip hr.1

end CHSH.Quantum.Plane
