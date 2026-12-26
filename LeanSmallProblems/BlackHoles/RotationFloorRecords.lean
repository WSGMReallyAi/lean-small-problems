module
public import LeanSmallProblems.BlackHoles.RotationFloorStair
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Tactic

/-! # Critical values reached on one scalar ray

The two witnesses in Separated come from Rolle's theorem and the last
passage estimate in RotationFloorStair. See notes/rotation-stair.md.
-/
@[expose] public section
noncomputable section
namespace RotationFloorRecords
open Set Topology Filter Metric

variable {K B : Set ℝ} {φ J F : ℝ → ℝ}

/-- J is the second derivative of the potential. -/
def Separated (K : Set ℝ) (φ J : ℝ → ℝ) : Prop :=
  ∀ d ∈ K, ∀ e ∈ K, d < e →
    (∃ u ∈ Icc d e, J u = 0) ∧ (∃ v ∈ Icc d e, 8 * J v ≤ -φ e)

/-- Last passage from d to e, translated to start at time 0. The variable
x is the displacement. F is the first derivative of the potential. -/
structure Passage (φ F : ℝ → ℝ) (d e : ℝ) where
  x : ℝ → ℝ
  v : ℝ → ℝ
  B : ℝ → ℝ
  R : ℝ
  rp : 0 < R
  x0 : x 0 = 0
  v0 : 0 < v 0
  inside : ∀ t > 0, d + x t ∈ Ioo d e
  bp : ∀ t ≥ 0, 0 < B t
  growth : ∀ t ≥ 0, φ e * (R + t) ^ 2 ≤ B t ^ 2
  dx : ∀ t ≥ 0, HasDerivAt x (v t) t
  dv : ∀ t ≥ 0, HasDerivAt v (2 * F (d + x t) / B t ^ 2) t
  xl : Tendsto x atTop (𝓝 (e - d))
  vl : Tendsto (fun t => (R + t) * v t) atTop (𝓝 0)

theorem fromPassages (crit : ∀ x ∈ K, F x = 0) (der : ∀ x, HasDerivAt F (J x) x)
    (ps : ∀ d ∈ K, ∀ e ∈ K, d < e → Nonempty (Passage φ F d e)) : Separated K φ J := by
  intro d hd e he de
  have c : Continuous F := continuous_iff_continuousAt.mpr (fun x => (der x).continuousAt)
  obtain ⟨u,hu,zero⟩ := exists_hasDerivAt_eq_zero (f' := J) de c.continuousOn
    ((crit d hd).trans (crit e he).symm) (fun x _ => der x)
  refine ⟨⟨u,Ioo_subset_Icc_self hu,zero⟩,?_⟩
  obtain ⟨o⟩ := ps d hd e he de
  obtain ⟨t,ht,b⟩ := RotationFloorStair.separation (sub_pos.mpr de) o.rp o.x0 o.v0
    o.dx o.dv o.xl o.vl
  obtain ⟨lt,gt⟩ := o.inside t ht
  obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope F J lt c.continuousOn (fun z _ => der z)
  refine ⟨v,⟨hv.1.le,hv.2.le.trans gt.le⟩,?_⟩
  have xp : 0 < o.x t := by linarith
  have bp := o.bp t ht.le
  rw [eq,crit d hd,sub_zero,add_sub_cancel_left,← mul_div_assoc,div_le_iff₀ xp]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at b
  have k := mul_le_mul_of_nonneg_left (o.growth t ht.le) xp.le
  have rp := o.rp
  apply le_of_mul_le_mul_left _ (show 0 < (o.R + t) ^ 2 by positivity)
  linarith only [b,k]

theorem localSingle (s : Separated K φ J) (p : ∀ x, 0 < φ x)
    (c : Continuous φ) (j : Continuous J) (x : ℝ) :
    ∃ V ∈ 𝓝 x, (K ∩ V).Subsingleton := by
  have ev : ∀ᶠ y in 𝓝 x, φ x / 2 < φ y ∧ |J y - J x| < φ x / 40 := by
    have h : Continuous (fun y => |J y - J x|) := (j.sub continuous_const).abs
    exact ((c.continuousAt.eventually (lt_mem_nhds (show φ x / 2 < φ x by
      linarith [p x]))).and (h.continuousAt.eventually (gt_mem_nhds
        (show |J x - J x| < φ x / 40 by rw [sub_self,abs_zero]; linarith [p x]))))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨ball x r,ball_mem_nhds x hr,?_⟩
  have aux (a b : ℝ) (ha : a ∈ K ∩ ball x r) (hb : b ∈ K ∩ ball x r) (lt : a < b) :
      False := by
    obtain ⟨⟨u,hu,zu⟩,⟨v,hv,neg⟩⟩ := s a ha.1 b hb.1 lt
    have int (z : ℝ) (hz : z ∈ Icc a b) : z ∈ ball x r := by
      rw [Real.ball_eq_Ioo] at ha hb ⊢
      exact ⟨lt_of_lt_of_le ha.2.1 hz.1,lt_of_le_of_lt hz.2 hb.2.2⟩
    have au := abs_lt.mp (sub (int u hu)).2
    have av := abs_lt.mp (sub (int v hv)).2
    have h := (sub hb.2).1
    linarith [p x]
  intro a ha b hb
  exact le_antisymm (le_of_not_gt (aux b a hb ha)) (le_of_not_gt (aux a b ha hb))

theorem onCompact (s : Separated K φ J) (p : ∀ x, 0 < φ x)
    (c : Continuous φ) (j : Continuous J) {L : Set ℝ} (hl : IsCompact L) :
    (K ∩ L).Finite := by
  choose V hv h using localSingle s p c j
  obtain ⟨t,_,sub⟩ := hl.elim_nhds_subcover V (fun x _ => hv x)
  apply (t.finite_toSet.biUnion (t := fun x => K ∩ V x) (fun i _ => (h i).finite)).subset
  rintro x ⟨hx,xL⟩
  obtain ⟨i,hi,v⟩ := mem_iUnion₂.mp (sub xL)
  exact mem_iUnion₂.mpr ⟨i,hi,hx,v⟩

theorem recordsCountable (s : Separated K φ J) (p : ∀ x, 0 < φ x)
    (c : Continuous φ) (j : Continuous J) : K.Countable := by
  have h (n : ℕ) : (K ∩ Icc (-(n : ℝ)) n).Countable :=
    (onCompact s p c j isCompact_Icc).countable
  apply (countable_iUnion h).mono
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n,hx,abs_le.mp hn.le⟩

theorem transfer {L D : Set ℝ} {G : ℝ → ℝ} (k : K.Countable) (l : L.Countable)
    (d : D.Finite) (sub : B ⊆ (F '' K ∪ G '' L) ∪ D) : B.Countable :=
  (((k.image _).union (l.image _)).union d.countable).mono sub

/-- One remaining unbounded ray. All other candidates are in D. -/
theorem outside {D : Set ℝ} {q : ℝ} (d : D.Finite)
    (sub : B ⊆ F '' K ∪ D) (loc : ∀ r, (K ∩ Iic r).Finite)
    (tail : ∀ ε > 0, ∃ r, ∀ x ∈ K, r < x → dist (F x) q < ε)
    (ε : ℝ) (he : 0 < ε) : (B \ ball q ε).Finite := by
  obtain ⟨r,h⟩ := tail ε he
  apply (((loc r).image F).union d).subset
  rintro m ⟨hm,no⟩
  rcases sub hm with ⟨x,hx,rfl⟩ | hm
  · exact Or.inl ⟨x,⟨hx,le_of_not_gt (fun g => no (h x hx g))⟩,rfl⟩
  · exact Or.inr hm

theorem onlyLimit {q y : ℝ} (h : ∀ ε > 0, (B \ ball q ε).Finite)
    (hy : AccPt y (𝓟 B)) : y = q := by
  by_contra ne
  let r := dist y q / 2
  have hr : 0 < r := half_pos (dist_pos.mpr ne)
  apply (Set.Infinite.of_accPt (S := B \ ball q r) (x := y) ?_) (h r hr)
  rw [accPt_iff_frequently] at hy ⊢
  apply (hy.and_eventually (show ∀ᶠ z in 𝓝 y, z ∈ ball y r from ball_mem_nhds y hr)).mono
  rintro z ⟨⟨hne,hz⟩,hzy⟩
  refine ⟨hne,hz,?_⟩
  intro hzq
  rw [mem_ball,dist_comm] at hzy
  rw [mem_ball] at hzq
  unfold r at *
  linarith [dist_triangle y z q]

/-- One ray may accumulate at the floor w. The other ray is the only
possible source of accumulation strictly above the floor. -/
theorem interiorLimit {A C : Set ℝ} {w q y : ℝ}
    (ha : ∀ ε > 0, (A \ ball w ε).Finite) (hc : ∀ ε > 0, (C \ ball q ε).Finite)
    (sub : B ⊆ A ∪ C) (hy : AccPt y (𝓟 B)) (lo : w < y) : y = q := by
  have h : AccPt y (𝓟 A) ∨ AccPt y (𝓟 C) := by
    rw [accPt_iff_nhds] at hy
    rw [accPt_iff_nhds,accPt_iff_nhds]
    by_contra! bad
    obtain ⟨⟨U,hu,a⟩,⟨V,hv,c⟩⟩ := bad
    obtain ⟨z,⟨⟨zu,zv⟩,zb⟩,ne⟩ := hy (U ∩ V) (inter_mem hu hv)
    rcases sub zb with za | zc
    · exact ne (a z ⟨zu,za⟩)
    · exact ne (c z ⟨zv,zc⟩)
  exact h.elim (fun e => (lo.ne (onlyLimit ha e).symm).elim) (onlyLimit hc)

end RotationFloorRecords
