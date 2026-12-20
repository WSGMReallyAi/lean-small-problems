module

public import LeanSmallProblems.TopKVoting.PackBarrier

/-! # Ballot lengths instead of radii
Shortest paths with terminal costs give the greatest compatible real vector.
No restriction on the number of omitted names is needed.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Fold
open Paper Biased TwoOmissions Cycles

section Difference
variable {α : Type} {E : α → α → ℝ → Prop} {T : α → ℝ → Prop}

/-- A finite walk followed by one terminal charge. Costs may be signed. -/
inductive Route (E : α → α → ℝ → Prop) (T : α → ℝ → Prop) : α → ℝ → Prop
  | stop {a r} : T a r → Route E T a r
  | step {a b d r} : E a b d → Route E T b r → Route E T a (d + r)

def Fits (E : α → α → ℝ → Prop) (T : α → ℝ → Prop) (x : α → ℝ) :=
  (∀ a r, T a r → x a ≤ r) ∧ (∀ a b d, E a b d → x a - x b ≤ d)

def distTo (E : α → α → ℝ → Prop) (T : α → ℝ → Prop) (a : α) :=
  sInf {r | Route E T a r}

variable {x : α → ℝ}

lemma bound (ok : Fits E T x) {a r} (p : Route E T a r) : x a ≤ r := by
  induction p with
  | stop h => exact ok.1 _ _ h
  | step h _ ih => exact (sub_le_iff_le_add.mp (ok.2 _ _ _ h)).trans (by gcongr)

lemma greatest (total : ∀ a, ∃ r, T a r) (ok : Fits E T x) : x ≤ distTo E T := by
  intro a
  obtain ⟨r,h⟩ := total a
  exact le_csInf ⟨r,Route.stop h⟩ (fun _ p => bound ok p)

/-- Negative cycles or violated floors are detected by routes even for signed edges. -/
theorem close (total : ∀ a, ∃ r, T a r) (floor : ∀ a r, Route E T a r → x a ≤ r) :
    x ≤ distTo E T ∧ Fits E T (distTo E T) := by
  have le {a r} (p : Route E T a r) : distTo E T a ≤ r :=
    csInf_le (show BddBelow {s | Route E T a s} from ⟨x a,fun s => floor a s⟩) p
  have lift (a) {v : ℝ} (h : ∀ r, Route E T a r → v ≤ r) : v ≤ distTo E T a := by
    obtain ⟨r,h'⟩ := total a
    exact le_csInf ⟨r,Route.stop h'⟩ h
  refine ⟨fun a => lift a (floor a),fun _ _ h => le (.stop h),?_⟩
  intro a b d e
  rw [sub_le_comm]
  exact lift b fun r p => sub_le_iff_le_add'.mpr (le (.step e p))

theorem paths_iff (total : ∀ a, ∃ r, T a r) :
    (∃ y, x ≤ y ∧ Fits E T y) ↔ ∀ a r, Route E T a r → x a ≤ r := by
  constructor
  · rintro ⟨y,h,f⟩ a r p
    exact (h a).trans (bound f p)
  exact fun h => ⟨_,close total h⟩

end Difference

variable {k n : ℕ} {σ : Profile k n} {u x y : Fin n → ℝ} {d : σ.voters → ℝ}
  {a b w : Fin n} {L : ℝ}

def arc (σ : Profile k n) (d : σ.voters → ℝ) (a b : Fin n) (r : ℝ) :=
  ∃ i, Above (σ.report i) a b ∧ r = d i

def cap (u : Fin n → ℝ) (a : Fin n) (r : ℝ) := r = u a

def roof (σ : Profile k n) (u : Fin n → ℝ) (d : σ.voters → ℝ) :=
  distTo (arc σ d) (cap u)

lemma total (u : Fin n → ℝ) (a) : ∃ r, cap u a r := ⟨_,rfl⟩

open Classical in
lemma lower (h : x ≤ y) (i : σ.voters) (w : Fin n) :
    suffix (σ.report i) x w ≤ suffix (σ.report i) y w :=
  le_inf' _ _ fun a ha => (suffix_le (mem_filter.mp ha).2).trans (h a)

variable [NeZero n]

def drops (σ : Profile k n) (x : Fin n → ℝ) (i : σ.voters) :=
  inversion (σ.report i) x

lemma drops_nonneg (σ : Profile k n) (x : Fin n → ℝ) : 0 ≤ drops σ x :=
  fun _ => le_max_left _ _

lemma drop_iff (hd : 0 ≤ d) (i : σ.voters) :
    drops σ x i ≤ d i ↔ ∀ a b, Above (σ.report i) a b → x a - x b ≤ d i := by
  classical
  refine ⟨fun h _ _ e => (inversion_ge e).trans h,fun h => max_le (hd i) ?_⟩
  apply sup'_le
  rintro ⟨a,b⟩ _
  split
  · exact h _ _ (by assumption)
  exact hd i

lemma fits_iff (hd : 0 ≤ d) :
    Fits (arc σ d) (cap u) x ↔ x ≤ u ∧ drops σ x ≤ d := by
  constructor
  · intro h
    exact ⟨fun a => h.1 a _ rfl,fun i => (drop_iff hd i).mpr fun a b e =>
      h.2 a b _ ⟨i,e,rfl⟩⟩
  rintro ⟨hx,h⟩
  refine ⟨fun a _ e => (hx a).trans_eq (Eq.symm e),?_⟩
  rintro a b _ ⟨i,e,rfl⟩
  exact (drop_iff hd i).mp (h i) a b e

theorem roof_spec (hu : 0 ≤ u) (hd : 0 ≤ d) :
    0 ≤ roof σ u d ∧ roof σ u d ≤ u ∧ drops σ (roof σ u d) ≤ d := by
  have f : Fits (arc σ d) (cap u) 0 := by
    refine ⟨fun a _ h => (hu a).trans_eq (Eq.symm h),?_⟩
    rintro a b _ ⟨i,_,rfl⟩
    simpa using hd i
  obtain ⟨h,p⟩ := close (total u) (fun _ _ e => bound f e)
  exact ⟨h,(fits_iff hd).mp p⟩

theorem maximal (hx : x ≤ u) (h : drops σ x ≤ d) : x ≤ roof σ u d :=
  greatest (total u) ((fits_iff ((drops_nonneg σ x).trans h)).mpr ⟨hx,h⟩)

theorem refold (hu : 0 ≤ u) (hd : 0 ≤ d) :
    roof σ u (drops σ (roof σ u d)) = roof σ u d := by
  have H := roof_spec hu hd
  apply le_antisymm
  · have K := roof_spec hu (drops_nonneg σ (roof σ u d))
    exact maximal K.2.1 (K.2.2.trans H.2.2)
  exact maximal H.2.1 le_rfl

/-- An arbitrary increasing requirement on all suffix values and decreasing
requirement on all drops, applied to one shared vector of radii. -/
def gains (σ : Profile k n) (x : Fin n → ℝ) (i : σ.voters) (a : Fin n) :=
  suffix (σ.report i) x a

theorem joint (hu : 0 ≤ u)
    (P : (σ.voters → Fin n → ℝ) → (σ.voters → ℝ) → Prop)
    (mon : ∀ z z' e e', z ≤ z' → e' ≤ e → P z e → P z' e') :
    (∃ x, 0 ≤ x ∧ x ≤ u ∧ P (gains σ x) (drops σ x)) ↔
    ∃ d, 0 ≤ d ∧ d = drops σ (roof σ u d) ∧ P (gains σ (roof σ u d)) d := by
  constructor
  · rintro ⟨x,_,hx,hp⟩
    have hd := drops_nonneg σ x
    have h := roof_spec hu hd
    refine ⟨_,drops_nonneg σ (roof σ u (drops σ x)),?_,?_⟩
    · rw [refold hu hd]
    rw [refold hu hd]
    exact mon _ _ _ _ (fun i w => lower (maximal hx le_rfl) i w) h.2.2 hp
  rintro ⟨d,hd,_,hp⟩
  have h := roof_spec hu hd
  exact ⟨_,h.1,h.2.1,mon _ _ _ _ le_rfl h.2.2 hp⟩

/-- Free choice of nonnegative lengths, without a fixed point constraint. -/
def price (σ : Profile k n) (u : Fin n → ℝ) (L : ℝ) (w : Fin n)
    (d : σ.voters → ℝ) :=
  share σ fun i => gains σ (roof σ u d) i w - L * d i

lemma price_le (hu : 0 ≤ u) (hd : 0 ≤ d) (hl : 0 ≤ L) :
    price σ u L w d ≤ Joint.margin σ L w (roof σ u d) :=
  mono σ fun i => sub_le_sub_left
    (mul_le_mul_of_nonneg_left ((roof_spec hu hd).2.2 i) hl) _

lemma margin_le (hx : x ≤ u) (σ : Profile k n) (w : Fin n) (L : ℝ) :
    Joint.margin σ L w x ≤ price σ u L w (drops σ x) :=
  mono σ fun i => sub_le_sub (lower (σ := σ) (maximal hx le_rfl) i w) le_rfl

open Classical in
def ceiling (b : Fin n) (t : ℝ) (a : Fin n) := if a = b then 0 else t

/-- A single cap of one suffices for the homogeneous distortion test. -/
theorem single (hl : 0 ≤ L) :
    Flow.Feasible σ L w (Flow.unit b) ↔
    ∀ d, 0 ≤ d → price σ (ceiling b 1) L w d ≤ 0 := by
  classical
  rw [← Flow.single hl]
  constructor
  · intro safe d hd
    have hu : 0 ≤ ceiling b 1 := by intro a; simp [ceiling]; split <;> norm_num
    have h := roof_spec hu hd
    have hb : roof σ (ceiling b 1) d b = 0 :=
      le_antisymm (by simpa [ceiling] using h.2.1 b) (h.1 b)
    exact (price_le hu hd hl).trans
      ((Joint.test hl h.1).mp (safe _ h.1 hb))
  intro h x hx hb
  apply (Joint.test hl hx).mpr
  obtain ⟨a,_,ha⟩ := exists_max_image univ x univ_nonempty
  let t := x a + 1
  have ht : 0 < t := by unfold t; linarith [hx a]
  have he : t⁻¹ • x ≤ ceiling b 1 := by
    intro c
    simp only [ceiling,Pi.smul_apply,smul_eq_mul]
    split
    next e => simp [e,hb]
    rw [inv_mul_le_iff₀ ht,mul_one]
    exact (ha c (mem_univ c)).trans (by unfold t; linarith)
  have hs := (Joint.scale (σ := σ) (w := w) (x := x) hl (inv_pos.mpr ht).le).trans
    ((margin_le he σ w L).trans (h _ (drops_nonneg σ _)))
  exact nonpos_of_mul_nonpos_right hs (inv_pos.mpr ht)

theorem global_iff (hl : 0 ≤ L) :
    Paper.W k n ≤ ENNReal.ofReal (1 + 2 * L) ↔
    ∀ σ : Profile k n, ∃ w, ∀ b d, 0 ≤ d → price σ (ceiling b 1) L w d ≤ 0 := by
  simp only [Flow.global_iff hl,single hl]

/-! Exact partial observations. A selected descent gets the reverse inequality.
Each observed minimum supplies a terminal and lower bounds on its suffix. -/

def tailAt (σ : Profile k n) (i : σ.voters) (w a : Fin n) :=
  w = a ∨ Above (σ.report i) w a

lemma attain (σ : Profile k n) (x : Fin n → ℝ) (i : σ.voters) :
    ∃ a b, tailAt σ i a b ∧ drops σ x i = x a - x b := by
  classical
  by_cases h : drops σ x i ≤ 0
  · exact ⟨0,0,Or.inl rfl,(le_antisymm h (drops_nonneg σ x i)).trans (sub_self _).symm⟩
  obtain ⟨⟨a,b⟩,_,hh⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty
    (fun p : Fin n × Fin n => if Above (σ.report i) p.1 p.2 then x p.1 - x p.2 else 0)
  unfold drops inversion at h
  rw [hh] at h
  simp only [max_le_iff,le_refl,true_and,not_le] at h
  split at h
  next e =>
    refine ⟨a,b,Or.inr e,?_⟩
    unfold drops inversion
    rw [hh,ite_eq_left e,max_eq_right h.le]
  exact (lt_irrefl _ h).elim

omit [NeZero n] in
lemma least (σ : Profile k n) (x : Fin n → ℝ) (i : σ.voters) (w : Fin n) :
    ∃ a, tailAt σ i w a ∧ gains σ x i w = x a := by
  classical
  obtain ⟨a,h,e⟩ := exists_mem_eq_inf' (s := univ.filter fun a => w = a ∨ Above (σ.report i) w a)
    ⟨w,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩ x
  exact ⟨a,(mem_filter.mp h).2,e⟩

variable {l : Fin n → ℝ} {z : σ.voters → Fin n → ℝ} {obs : σ.voters → Fin n → Prop}

def exactArc (σ : Profile k n) (d : σ.voters → ℝ) (p q : σ.voters → Fin n)
    (a b : Fin n) (r : ℝ) :=
  arc σ d a b r ∨ ∃ i, a = q i ∧ b = p i ∧ r = -d i

def exactStop (u : Fin n → ℝ) (obs : σ.voters → Fin n → Prop)
    (z : σ.voters → Fin n → ℝ) (s : σ.voters → Fin n → Fin n)
    (a : Fin n) (r : ℝ) :=
  cap u a r ∨ ∃ i w, obs i w ∧ a = s i w ∧ r = z i w

/-- The only existential choices are names. All specified quantities share one graph. -/
def Audit (σ : Profile k n) (l u : Fin n → ℝ) (d : σ.voters → ℝ)
    (obs : σ.voters → Fin n → Prop) (z : σ.voters → Fin n → ℝ) :=
  0 ≤ d ∧ ∃ (p q : σ.voters → Fin n) (s : σ.voters → Fin n → Fin n),
    (∀ i, tailAt σ i (p i) (q i)) ∧ (∀ i w, obs i w → tailAt σ i w (s i w)) ∧
    ∀ a r, Route (exactArc σ d p q) (exactStop (σ := σ) u obs z s) a r →
      l a ≤ r ∧ ∀ i w, obs i w → tailAt σ i w a → z i w ≤ r

theorem exact_iff :
    (∃ x, l ≤ x ∧ x ≤ u ∧ drops σ x = d ∧ ∀ i w, obs i w → gains σ x i w = z i w) ↔
    Audit σ l u d obs z := by
  classical
  constructor
  · rintro ⟨x,hl,hu,rfl,hz⟩
    choose p q hp eq using attain σ x
    choose s hs es using least σ x
    refine ⟨drops_nonneg σ x,p,q,s,hp,fun i w _ => hs i w,?_⟩
    have f := (fits_iff (drops_nonneg σ x)).mpr (And.intro hu le_rfl)
    have ok : Fits (exactArc σ (drops σ x) p q) (exactStop (σ := σ) u obs z s) x := by
      constructor
      · rintro a r (h|⟨i,w,ho,rfl,rfl⟩)
        · exact f.1 a r h
        rw [← es,hz i w ho]
      rintro a b r (h|⟨i,rfl,rfl,rfl⟩)
      · exact f.2 a b r h
      rw [eq,neg_sub]
    intro a r path
    exact ⟨(hl a).trans (bound ok path),fun i w ho e =>
      (hz i w ho).symm.le.trans ((suffix_le e).trans (bound ok path))⟩
  rintro ⟨hd,p,q,s,hp,hs,h⟩
  let E := exactArc σ d p q
  let T := exactStop (σ := σ) u obs z s
  let x := distTo E T
  have tt : ∀ a, ∃ r, T a r := fun a => ⟨_,Or.inl rfl⟩
  have sol : l ≤ x ∧ Fits E T x := close tt (fun a r path => (h a r path).1)
  have f : Fits (arc σ d) (cap u) x :=
    ⟨fun a r e => sol.2.1 a r (.inl e),fun a b r e => sol.2.2 a b r (.inl e)⟩
  obtain ⟨hu,hx⟩ := (fits_iff hd).mp f
  refine ⟨x,sol.1,hu,le_antisymm hx ?_,?_⟩
  · intro i
    have e := sol.2.2 (q i) (p i) (-d i) (.inr ⟨i,rfl,rfl,rfl⟩)
    have he : x (p i) - x (q i) ≤ drops σ x i := by
      rcases hp i with he|he
      · rw [he,sub_self]; exact drops_nonneg σ x i
      exact inversion_ge he
    linarith
  intro i w ho
  refine le_antisymm ((suffix_le (hs i w ho)).trans
    (sol.2.1 _ _ (.inr ⟨i,w,ho,rfl,rfl⟩))) ?_
  unfold gains suffix; apply le_inf'
  intro a ha
  exact le_csInf (show {r | Route E T a r}.Nonempty from ⟨_,.stop (.inl rfl)⟩)
    (fun r path => (h a r path).2 i w ho (mem_filter.mp ha).2)

end TopKVoting.Fold
