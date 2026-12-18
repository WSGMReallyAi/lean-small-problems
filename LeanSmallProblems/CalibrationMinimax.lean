module
public import LeanSmallProblems.CalibrationDesign
public import LeanSmallProblems.CalibrationLP

/-! Law-level minimax design. A slope w in [-1,1] is the normalized cost with
weights (1+w)/2 and (1-w)/2. Upper cuts avoid infinite constants and division
by zero at degenerate prevalences. -/
@[expose] public section
noncomputable section
namespace Calibration.Design

structure Rule where
  l : ℝ
  r : ℝ
  hl : |l| ≤ 1
  hr : |r| ≤ 1

def defect (w : Rule) (t h s k : ℝ) :=
  |(t / 2 + w.l * h) - (s / 2 + w.r * k)|

variable {b c : Base} {u v K : ℝ} {w z : Rule}

def dev (L : Law b) := L.x - L.t / 2

theorem cost_identity (L : Law b) (a : ℝ) :
    L.t / 2 + a * dev L = (1 + a) / 2 * L.x + (1 - a) / 2 * L.y := by
  unfold dev Law.t
  ring

def Guarantee (b c : Base) (u v K : ℝ) (w z : Rule) :=
  ∀ (L : Law b) (R : Law c) (δ : ℝ), 0 ≤ δ →
    L.gap ≤ δ * u → R.gap ≤ δ * v →
    defect w L.t (dev L) R.t (dev R) ≤ δ →
    defect z L.t (dev L) R.t (dev R) ≤ δ →
    L.t ≤ δ * K ∧ R.t ≤ δ * K

def Test (a d u v K : ℝ) (w z : Rule) :=
  ∀ t h s k : ℝ, |h| ≤ t / 2 → |k| ≤ s / 2 →
    |h - a * t| ≤ u → |k - d * s| ≤ v →
    defect w t h s k ≤ 1 → defect z t h s k ≤ 1 → t ≤ K ∧ s ≤ K

theorem scaled_law (b : Base) {t h r : ℝ} (l : 0 < r) (ht : |h| ≤ t / 2)
    (lt : r * t ≤ 1) :
    ∃ L : Law b, L.t = r * t ∧ dev L = r * h ∧
      L.gap = r * |h - (b.m - 1 / 2) * t| := by
  obtain ⟨lo, hi⟩ := abs_le.mp ht
  obtain ⟨L, x, y, e⟩ := realize b (mul_nonneg l.le (show 0 ≤ t / 2 + h by linarith))
    (mul_nonneg l.le (show 0 ≤ t / 2 - h by linarith)) (by linarith)
  refine ⟨L, ?_, ?_, ?_⟩
  · rw [Law.t, x, y]; ring
  · rw [dev, Law.t, x, y]; ring
  · rw [e, ← abs_of_pos l, ← abs_mul, abs_of_pos l]
    ring_nf

theorem defect_scale (w : Rule) (t h s k : ℝ) {d : ℝ} (e : 0 < d) :
    defect w (d * t) (d * h) (d * s) (d * k) = d * defect w t h s k := by
  unfold defect
  rw [← abs_of_pos e, ← abs_mul, abs_of_pos e]
  congr 1
  ring

theorem coords (L : Law b) :
    |dev L| ≤ L.t / 2 ∧ |dev L - (b.m - 1 / 2) * L.t| ≤ L.gap := by
  have hx : 0 ≤ L.x := Finset.sum_nonneg fun i _ => mul_nonneg (L.neg i) (L.score i).1
  have hy : 0 ≤ L.y := Finset.sum_nonneg fun i _ =>
    mul_nonneg (L.pos i) (sub_nonneg.mpr (L.score i).2)
  constructor
  · unfold dev Law.t; rw [abs_le]; constructor <;> linarith
  · rw [show dev L - (b.m - 1 / 2) * L.t = L.bias by unfold dev Law.t Law.bias; ring]
    exact L.bias_le

theorem bridge (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ K) :
    Guarantee b c u v K w z ↔ Test (b.m - 1 / 2) (c.m - 1 / 2) u v K w z := by
  constructor
  · intro g t h s k ht hs e f p q
    let m := 1 + t + s
    have ht' : 0 ≤ t := by linarith [abs_nonneg h]
    have hs' : 0 ≤ s := by linarith [abs_nonneg k]
    have hm : 0 < m := by unfold m; linarith
    have l := one_div_pos.mpr hm
    obtain ⟨L, a, d, i⟩ := scaled_law b l ht (by
      rw [mul_comm, ← div_eq_mul_one_div]; apply (div_le_one hm).mpr; unfold m; linarith)
    obtain ⟨R, j, n, o⟩ := scaled_law c l hs (by
      rw [mul_comm, ← div_eq_mul_one_div]; apply (div_le_one hm).mpr; unfold m; linarith)
    have gg := g L R _ l.le (i.le.trans (mul_le_mul_of_nonneg_left e l.le))
      (o.le.trans (mul_le_mul_of_nonneg_left f l.le))
    rw [a, d, j, n, defect_scale _ _ _ _ _ l, defect_scale _ _ _ _ _ l] at gg
    obtain ⟨g1, g2⟩ := gg (mul_le_of_le_one_right l.le p) (mul_le_of_le_one_right l.le q)
    exact ⟨le_of_mul_le_mul_left g1 l, le_of_mul_le_mul_left g2 l⟩
  · intro test L R δ hδ e f p q
    have pos (d : ℝ) (hd : 0 < d) (le : δ ≤ d) : L.t ≤ d * K ∧ R.t ≤ d * K := by
      have l := one_div_pos.mpr hd
      have reduce (x : ℝ) (a : ℝ) (g : |x| ≤ δ * a) (ha : 0 ≤ a) :
          |1 / d * x| ≤ a := by
        rw [abs_mul, abs_of_pos l, mul_comm, ← div_eq_mul_one_div]
        apply (div_le_iff₀ hd).mpr
        rw [mul_comm]
        exact g.trans (mul_le_mul_of_nonneg_right le ha)
      have g := test (1 / d * L.t) (1 / d * dev L) (1 / d * R.t) (1 / d * dev R)
      have g1 : ∀ A : Law b, |1 / d * dev A| ≤ 1 / d * A.t / 2 := by
        intro A
        rw [abs_mul, abs_of_pos l, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (coords A).1 l.le
      have g2 : |1 / d * dev R| ≤ 1 / d * R.t / 2 := by
        rw [abs_mul, abs_of_pos l, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (coords R).1 l.le
      specialize g (g1 L) g2
      have sc (A : Rule) (r : defect A L.t (dev L) R.t (dev R) ≤ δ) :
          defect A (1 / d * L.t) (1 / d * dev L) (1 / d * R.t) (1 / d * dev R) ≤ 1 := by
        rw [defect_scale _ _ _ _ _ l, mul_comm, ← div_eq_mul_one_div]
        exact (div_le_one hd).mpr (r.trans le)
      specialize g (by rw [mul_left_comm (b.m - 1 / 2), ← mul_sub]
                       exact reduce _ _ ((coords L).2.trans e) hu)
        (by rw [mul_left_comm (c.m - 1 / 2), ← mul_sub]
            exact reduce _ _ ((coords R).2.trans f) hv) (sc w p) (sc z q)
      constructor
      · rw [mul_comm, ← div_le_iff₀ hd, div_eq_mul_one_div, mul_comm]; exact g.1
      · rw [mul_comm, ← div_le_iff₀ hd, div_eq_mul_one_div, mul_comm]; exact g.2
    rcases hδ.eq_or_lt with rfl | h
    · rw [zero_mul]
      have zero (x : ℝ) (g : ∀ d, 0 < d → x ≤ d * K) : x ≤ 0 := by
        by_contra! hp
        have h := g (x / (K + 1)) (by positivity)
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
        linarith
      exact ⟨zero _ (fun d hd => (pos d hd hd.le).1), zero _ (fun d hd => (pos d hd hd.le).2)⟩
    · exact pos δ h le_rfl

def Possible (a d u v K : ℝ) := ∃ w z, Test a d u v K w z

private theorem orient {a d i j : ℝ} (hi : |i| = 1) (hj : |j| = 1)
    (g : Possible a d u v K) : Possible (i * a) (j * d) u v K := by
  obtain ⟨w,z,test⟩ := g
  let flip (p : Rule) : Rule := ⟨p.l * i, p.r * j,
    by rw [abs_mul, hi, mul_one]; exact p.hl, by rw [abs_mul, hj, mul_one]; exact p.hr⟩
  have adj {x y r s : ℝ} (h : |x| = 1) (e : |y - x * r * s| ≤ u) : |x * y - r * s| ≤ u := by
    have sq : x * x = 1 := by rw [← sq, ← sq_abs, h]; norm_num
    rw [show x * y - r * s = x * (y - x * r * s) by
      rw [mul_sub, ← mul_assoc x (x * r), ← mul_assoc, sq, one_mul], abs_mul, h, one_mul]
    exact e
  refine ⟨flip w, flip z, fun t h s k ht hs e f p q => test t (i * h) s (j * k)
    (by simpa [abs_mul, hi] using ht) (by simpa [abs_mul, hj] using hs)
    (adj hi e) ?_ ?_ ?_⟩
  · have sqj : j * j = 1 := by rw [← sq, ← sq_abs, hj]; norm_num
    rw [show j * k - d * s = j * (k - j * d * s) by
      rw [mul_sub, ← mul_assoc j (j * d), ← mul_assoc, sqj, one_mul], abs_mul, hj, one_mul]
    exact f
  · simpa only [defect, flip, mul_assoc] using p
  · simpa only [defect, flip, mul_assoc] using q

private theorem orient_abs (a d u v K : ℝ) :
    Possible a d u v K ↔ Possible |a| |d| u v K := by
  have sign (x : ℝ) : ∃ i : ℝ, |i| = 1 ∧ i * x = |x| ∧ i * |x| = x := by
    rcases le_total 0 x with h | h
    · exact ⟨1, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1, by simp [abs_of_nonpos h]⟩
  obtain ⟨i,hi,e,f⟩ := sign a
  obtain ⟨j,hj,g,h⟩ := sign d
  exact ⟨fun z => by simpa only [e,g] using orient hi hj z,
    fun z => by simpa only [f,h] using orient hi hj z⟩

private theorem minimize {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (ea : a ≤ 1 / 2) (ed : d ≤ 1 / 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ K) :
    Possible a d u v K ↔
      1 + u ≤ a * K ∨ 1 + v ≤ d * K ∨ 1 + u + v ≤ (a + d) * K := by
  constructor
  · rintro ⟨w,z,test⟩
    by_contra! bad
    obtain ⟨ba,bd,both⟩ := bad
    let r := min (min (1 + u - a * K) (1 + v - d * K)) (1 + u + v - (a + d) * K)
    have hr : 0 < r := lt_min (lt_min (sub_pos.mpr ba) (sub_pos.mpr bd)) (sub_pos.mpr both)
    have ra : r ≤ 1 + u - a * K := (min_le_left _ _).trans (min_le_left _ _)
    have rd : r ≤ 1 + v - d * K := (min_le_left _ _).trans (min_le_right _ _)
    have rb : r ≤ 1 + u + v - (a + d) * K := min_le_right _ _
    obtain ⟨h,k,⟨h0,ht⟩,⟨k0,kt⟩,e,f,g⟩ := universal_witness ha hd ea ed
      (add_nonneg hk hr.le) hu hv
      (by nlinarith) (by nlinarith) (by nlinarith)
    have pol (p : Rule) : defect p (K + r) h (K + r) k ≤ 1 := by
      rw [defect, add_sub_add_left_eq_sub]
      exact g p.l p.r p.hl p.hr
    have ex := test _ _ _ _ (by rwa [abs_of_nonneg h0]) (by rwa [abs_of_nonneg k0])
      e f (pol w) (pol z)
    linarith [ex.1]
  · rintro (l | l | l)
    · refine ⟨⟨1,0,by norm_num, by norm_num⟩, ⟨-1,0,by norm_num,by norm_num⟩,
        fun t h s k _ _ e _ p q => ?_⟩
      simp only [defect, one_mul, zero_mul, neg_mul, add_zero, ← sub_eq_add_neg] at p q
      obtain ⟨r,g⟩ := centered ha ea e p q
      have pos : 0 < a := by by_contra! h; nlinarith
      exact ⟨le_of_mul_le_mul_left (r.trans l) pos, le_of_mul_le_mul_left (g.trans l) pos⟩
    · refine ⟨⟨0,1,by norm_num,by norm_num⟩, ⟨0,-1,by norm_num,by norm_num⟩,
        fun t h s k _ _ _ f p q => ?_⟩
      rw [defect, abs_sub_comm] at p q
      simp only [one_mul, zero_mul, neg_mul, add_zero, ← sub_eq_add_neg] at p q
      obtain ⟨r,g⟩ := centered hd ed f p q
      have pos : 0 < d := by by_contra! h; nlinarith
      exact ⟨le_of_mul_le_mul_left (g.trans l) pos, le_of_mul_le_mul_left (r.trans l) pos⟩
    · refine ⟨⟨1,-1,by norm_num,by norm_num⟩, ⟨-1,1,by norm_num,by norm_num⟩,
        fun t h s k _ _ e f p q => ?_⟩
      simp only [defect, one_mul, neg_mul, ← sub_eq_add_neg] at p q
      obtain ⟨r,g⟩ := crossed ha hd ea ed e f p q
      have pos : 0 < a + d := by by_contra! h; nlinarith
      exact ⟨le_of_mul_le_mul_left (r.trans l) pos, le_of_mul_le_mul_left (g.trans l) pos⟩

/-- Policies are chosen before the laws and before the tolerance scale.
Each disjunct is a division-free upper cut of a candidate constant. -/
theorem group_minimax (b c : Base) (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ K) :
    (∃ w z, Guarantee b c u v K w z) ↔
      1 + u ≤ |b.m - 1 / 2| * K ∨ 1 + v ≤ |c.m - 1 / 2| * K ∨
        1 + u + v ≤ (|b.m - 1 / 2| + |c.m - 1 / 2|) * K := by
  simp_rw [bridge hu hv hk]
  rw [← minimize (abs_nonneg _) (abs_nonneg _)
    (by rw [abs_le]; constructor <;> linarith [b.lo,b.hi])
    (by rw [abs_le]; constructor <;> linarith [c.lo,c.hi]) hu hv hk, ← orient_abs]
  rfl

def Shared (b c : Base) (u v K : ℝ) :=
  ∃ w z : Rule, w.l = w.r ∧ z.l = z.r ∧ Guarantee b c u v K w z

private theorem swap_shared (h : Shared b c u v K) : Shared c b v u K := by
  obtain ⟨w,z,ew,ez,g⟩ := h
  refine ⟨w,z,ew,ez,fun L R d hd e f p q => (g R L d hd f e ?_ ?_).symm⟩
  · rw [defect, ew, abs_sub_comm]; simpa [defect, ew] using p
  · rw [defect, ez, abs_sub_comm]; simpa [defect, ez] using q

private theorem shared_ordered (order : c.m ≤ b.m) (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ K) :
    Shared b c u v K ↔ 1 + u + v ≤ (b.m - c.m) * K := by
  constructor
  · rintro ⟨w,z,ew,ez,g⟩
    have test := (bridge hu hv hk).mp g
    rcases order.eq_or_lt with eq | lt
    · let t := K + 1
      let h := (b.m - 1 / 2) * t
      have ht : |h| ≤ t / 2 := by
        rw [abs_le]
        have hp : 0 < t := by unfold t; linarith
        unfold h
        constructor <;> nlinarith [b.lo,b.hi]
      have p := test t h t h ht ht (by simpa [h] using hu) (by simpa [eq,h] using hv)
        (by simp [defect,ew]) (by simp [defect,ez])
      unfold t at p
      linarith [p.1]
    · let t := (1 + u + v) / (b.m - c.m)
      have dp := sub_pos.mpr lt
      have ht : 0 ≤ t := by unfold t; positivity
      have e : (b.m - c.m) * t = 1 + u + v := mul_div_cancel₀ _ dp.ne'
      obtain ⟨l1,r1,l2,r2,all⟩ := shared_witness b.hi.le c.lo.le ht hu hv e
      let h := b.m * t - u - t / 2
      let k := c.m * t + v - t / 2
      have each (p : Rule) (f : p.l = p.r) : defect p t h t k ≤ 1 := by
        have ha := abs_le.mp p.hl
        have bound := all ((1 + p.l) / 2) (by linarith [ha.1]) (by linarith [ha.2])
        unfold defect h k
        rw [← f]
        convert bound using 2
        ring
      have p := test t h t k (by rw [abs_le]; unfold h; constructor <;> linarith)
        (by rw [abs_le]; unfold k; constructor <;> linarith)
        (by unfold h; rw [abs_le]; constructor <;> linarith)
        (by unfold k; rw [abs_le]; constructor <;> linarith) (each w ew) (each z ez)
      exact e.ge.trans (mul_le_mul_of_nonneg_left p.1 dp.le)
  · intro g
    refine ⟨⟨1,1,by norm_num,by norm_num⟩, ⟨-1,-1,by norm_num,by norm_num⟩,
      rfl,rfl,(bridge hu hv hk).mpr ?_⟩
    intro t h s k _ _ e f p q
    simp only [defect, one_mul, neg_mul] at p q
    have ex := shared_control (t := t) (s := s) b.lo.le b.hi.le c.lo.le c.hi.le e f
      (by convert p using 2; ring) (by convert q using 2; ring)
    have pos : 0 < b.m - c.m := by by_contra! ne; nlinarith
    exact ⟨le_of_mul_le_mul_left (ex.1.trans g) pos, le_of_mul_le_mul_left (ex.2.trans g) pos⟩

theorem shared_minimax (b c : Base) (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 0 ≤ K) :
    Shared b c u v K ↔ 1 + u + v ≤ |b.m - c.m| * K := by
  rcases le_total c.m b.m with e | e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)]
    exact shared_ordered e hu hv hk
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr e), add_right_comm]
    exact (show Shared b c u v K ↔ Shared c b v u K from
      ⟨swap_shared,swap_shared⟩).trans (shared_ordered e hv hu hk)

end Calibration.Design
