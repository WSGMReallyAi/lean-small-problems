module

public import LeanSmallProblems.GillVariable
public import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.Order.Lattice

/-!
# The fixed-state gap structure function

Gill §6.2 maximizes over machines of exactly k states. We prove attainment
of both extrema, including compactness of the machine parameter space.
-/

@[expose] public section
noncomputable section
namespace Gill.Optimal
open List Finset Filter Asymptotics
variable {A : Type} {k n : ℕ} {w : List A} {a b : A} {δ : ℝ}

def rivals (w : List A) := {v : List A | v.length = w.length ∧ v ≠ w}

def gap (M : PFA A k) (w : List A) : ℝ :=
  sInf ((fun v => M.score w - M.score v) '' rivals w)

def gamma (k : ℕ) (w : List A) : ℝ :=
  sSup (Set.range fun M : PFA A k => gap M w)

private theorem finite_rivals [Finite A] (w : List A) : (rivals w).Finite :=
  (List.finite_length_eq A w.length).subset fun _ hv => hv.1

theorem gap_least [Finite A] (M : PFA A k) (hr : (rivals w).Nonempty) :
    IsLeast ((fun v => M.score w - M.score v) '' rivals w) (gap M w) := by
  classical
  have f := (finite_rivals w).image (fun v => M.score w - M.score v)
  have m := f.toFinset.isLeast_min' (by simpa using hr.image (fun v => M.score w - M.score v))
  simp only [Set.Finite.coe_toFinset] at m
  unfold gap
  rwa [m.csInf_eq]

theorem wins_iff [Finite A] (M : PFA A k) (hr : (rivals w).Nonempty) :
    M.Wins w δ ↔ δ < gap M w := by
  have g := gap_least M hr
  constructor
  · intro win
    obtain ⟨v,⟨hl,hv⟩,eq⟩ := g.1
    linarith [win v hl hv]
  · intro h v hl hv
    have le : gap M w ≤ M.score w - M.score v := g.2 ⟨v,⟨hl,hv⟩,rfl⟩
    linarith

private def rows (k : ℕ) : Set (Fin k → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem compact_rows : IsCompact (rows k) := by
  apply (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1)).of_isClosed_subset
  · unfold rows
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · intro p hp
    refine ⟨hp.1, fun i => ?_⟩
    exact (single_le_sum (fun j _ => hp.1 j) (mem_univ i)).trans_eq hp.2

private abbrev Bit := ↥({0, 1} : Set ℝ)
private abbrev Params (A : Type) (k : ℕ) := ↥(rows k) × (A → Fin k → ↥(rows k)) × (Fin k → Bit)

private def machine (p : Params A k) : PFA A k where
  start := p.1.val
  nonneg := p.1.property.1
  total := p.1.property.2
  P c i := (p.2.1 c i).val
  pos c i := (p.2.1 c i).property.1
  row c i := (p.2.1 c i).property.2
  accept i := (p.2.2 i).val
  binary i := (p.2.2 i).property

private def params (M : PFA A k) : Params A k :=
  (⟨M.start,M.nonneg,M.total⟩, fun c i => ⟨M.P c i,M.pos c i,M.row c i⟩,
    fun i => ⟨M.accept i,M.binary i⟩)

private theorem score_cont (w : List A) :
    Continuous (fun p : Params A k => (machine p).score w) := by
  have back (v : List A) (i : Fin k) :
      Continuous (fun p : Params A k => (machine p).back v i) := by
    induction v generalizing i with
    | nil =>
      change Continuous (fun p : Params A k => (p.2.2 i).val)
      fun_prop
    | cons c v ih =>
      simp only [PFA.back]
      apply continuous_finsetSum
      intro j _
      exact Continuous.mul (show Continuous (fun p : Params A k => (p.2.1 c i).val j)
        from (continuous_apply j).comp (continuous_subtypeVal.comp
          (show Continuous (fun p : Params A k => p.2.1 c i) by fun_prop))) (ih j)
  simp only [PFA.score, PFA.run_eq]
  apply continuous_finsetSum
  intro i _
  exact Continuous.mul (show Continuous (fun p : Params A k => p.1.val i)
    from (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)) (back w i)

private theorem gap_cont [Finite A] (hr : (rivals w).Nonempty) :
    Continuous (fun p : Params A k => gap (machine p) w) := by
  classical
  let s := (finite_rivals w).toFinset
  have ne : s.Nonempty := by simpa [s] using hr
  let f := fun v (p : Params A k) => (machine p).score w - (machine p).score v
  have h := Continuous.finset_inf'_apply (f := f) ne
    (fun v _ => (score_cont w).sub (score_cont v))
  refine h.congr fun p => ?_
  obtain ⟨v,hv,eq⟩ := exists_mem_eq_inf' ne (fun v => f v p)
  have g := gap_least (machine p) hr
  apply le_antisymm
  · obtain ⟨u,hu,he⟩ := g.1
    exact (inf'_le (fun v => f v p) (show u ∈ s by simpa [s] using hu)).trans_eq he
  · rw [eq]
    exact g.2 ⟨v,by simpa [s] using hv,rfl⟩

theorem gamma_greatest [Finite A] (hk : 0 < k) (hr : (rivals w).Nonempty) :
    IsGreatest (Set.range fun M : PFA A k => gap M w) (gamma k w) := by
  let : CompactSpace ↥(rows k) := isCompact_iff_compactSpace.mp compact_rows
  let : CompactSpace Bit := isCompact_iff_compactSpace.mp
    (Set.toFinite ({0, 1} : Set ℝ)).isCompact
  let i : Fin k := ⟨0,hk⟩
  let p : ↥(rows k) := ⟨fun j => if i = j then 1 else 0,
    by intro j; dsimp; split <;> norm_num, by simp⟩
  let x : Params A k := (p,fun _ _ => p,fun _ => ⟨0,by simp⟩)
  obtain ⟨q,_,best⟩ := isCompact_univ.exists_isMaxOn (Set.nonempty_of_mem (Set.mem_univ x))
    (gap_cont hr).continuousOn
  have g : IsGreatest (Set.range fun M : PFA A k => gap M w) (gap (machine q) w) := by
    refine ⟨⟨machine q,rfl⟩, ?_⟩
    rintro _ ⟨M,rfl⟩
    exact best (Set.mem_univ (params M))
  unfold gamma
  rwa [g.csSup_eq]


/-- Add states of zero initial mass with no incoming edges from the old block. -/
theorem pad {l : ℕ} (M : PFA A k) (h : k ≤ l) :
    ∃ N : PFA A l, ∀ v, N.score v = M.score v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  cases m with
  | zero => exact ⟨M,fun _ => rfl⟩
  | succ m =>
    let N : PFA A (m+1) := {
      start := fun i => if i = 0 then 1 else 0
      nonneg := by intro i; split <;> norm_num
      total := by simp
      P := fun _ i j => if i = j then 1 else 0
      pos := by intro c i j; split <;> norm_num
      row := by intro c i; simp
      accept := fun _ => 0
      binary := fun _ => Or.inl rfl }
    exact ⟨M.mix N zero_le_one le_rfl,fun v => by simp [PFA.mix_score]⟩

theorem states_le_iff [Finite A] (hk : 0 < k) (hr : (rivals w).Nonempty) (hd : δ < 1) :
    states w δ hd ≤ k ↔ δ < gamma k w := by
  have g := gamma_greatest hk hr
  constructor
  · intro le
    obtain ⟨M,win⟩ := (states_exact w hd).1
    obtain ⟨N,h⟩ := pad M le
    have hn : N.Wins w δ := by
      intro v hl hv
      rw [h,h]
      exact win v hl hv
    exact ((wins_iff N hr).mp hn).trans_le (g.2 ⟨N,rfl⟩)
  · intro h
    obtain ⟨M,eq⟩ := g.1
    exact states_le hd ⟨M,(wins_iff M hr).mpr (h.trans_eq eq.symm)⟩

/-- The possible least common multiples of lists of positive lengths. -/
def orders (m : ℕ) : Set ℕ :=
  {d | ∃ L : Multiset ℕ, L.sum ≤ m ∧ 0 < L.lcm ∧ L.lcm = d}

def landau (m : ℕ) : ℕ := sSup (orders m)

theorem landau_greatest (m : ℕ) : IsGreatest (orders m) (landau m) := by
  have ne : (orders m).Nonempty := ⟨1,0,by simp,by simp,by simp⟩
  have bd : BddAbove (orders m) := by
    refine ⟨m.factorial, ?_⟩
    rintro _ ⟨L,sz,hp,rfl⟩
    apply Nat.le_of_dvd (Nat.factorial_pos _)
    apply Multiset.lcm_dvd.mpr
    intro j hj
    have pos : 0 < j := Nat.pos_of_ne_zero fun e =>
      hp.ne' ((Multiset.lcm_eq_zero_iff L).mpr (e ▸ hj))
    exact Nat.dvd_factorial pos ((Multiset.le_sum_of_mem hj).trans sz)
  exact ⟨Nat.sSup_mem ne bd, fun _ h => le_csSup bd h⟩

theorem two_rival (ab : a ≠ b) (hn : 0 < n) :
    (rivals (replicate n a ++ replicate n b)).Nonempty := by
  refine ⟨replicate (n+n) b, by simp, ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    simp only [replicate_succ, cons_append]
    intro e
    exact ab (List.cons.inj e).1.symm

private theorem unit_bound [Finite A] (hk : 0 < k) (hr : (rivals w).Nonempty) :
    gamma k w ≤ 1 := by
  obtain ⟨M,eq⟩ := (gamma_greatest hk hr).1
  obtain ⟨v,hv⟩ := hr
  have l : gap M w ≤ M.score w - M.score v := (gap_least M ⟨v,hv⟩).2 ⟨v,hv,rfl⟩
  have nn : 0 ≤ M.score v := by
    rw [PFA.score, PFA.run_eq]
    exact sum_nonneg fun i _ => mul_nonneg (M.nonneg i) (M.back_unit v i).1
  linarith [M.score_le w]

/-- Finite estimates for Gill's maximum gap at exactly k states. -/
theorem two_runs_bounds [Finite A] (ab : a ≠ b) (hk : 2 ≤ k) (hn : 0 < n) :
    let y := gamma k (replicate n a ++ replicate n b)
    1 / (64 * (n : ℝ) ^ 2) ≤ y ∧
      y ≤ min 1 (10 ^ 10 * (k : ℝ) ^ 14 * (landau (2 * k) : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
  let w := replicate n a ++ replicate n b
  have hr := two_rival ab hn
  have kp : 0 < k := by omega
  have h1 := unit_bound kp hr
  refine ⟨?_, le_min h1 ?_⟩
  · obtain ⟨h0,h2,cost⟩ := SmallGap.estimate hn
    obtain ⟨N,same⟩ := pad (SmallGap.witness a b n h0 h2) hk
    apply le_trans _ ((gamma_greatest kp hr).2 (show gap N w ∈ _ from ⟨N,rfl⟩))
    obtain ⟨v,⟨hl,hv⟩,eq⟩ := (gap_least N hr).1
    change N.score w - N.score v = _ at eq
    rw [← eq, same, same]
    exact cost.trans (le_sub_iff_add_le'.mpr (SmallGap.margin ab h0 h2 n n v
      (by simpa using hl) hv))
  · let B := 10 ^ 10 * (k : ℝ) ^ 14 * (landau (2 * k) : ℝ) ^ 2 / (n : ℝ) ^ 2
    change gamma k w ≤ B
    by_contra! bad
    obtain ⟨δ,lo,hi⟩ := exists_between bad
    have hd : 0 ≤ δ := (show 0 ≤ B by unfold B; positivity).trans lo.le
    have hu := hi.trans_le h1
    obtain ⟨M,eq⟩ := (gamma_greatest kp hr).1
    have win := (wins_iff M hr).mpr (hi.trans_eq eq.symm)
    obtain ⟨L,sz,hp,le⟩ := Power.boundary ab hd hu (show Can k w δ from ⟨M,win⟩)
    have d : L.lcm ≤ landau (2 * k) := (landau_greatest _).2 ⟨L,sz,hp,rfl⟩
    have b : n * Real.sqrt δ ≤ 100000 * (k : ℝ) ^ 7 * landau (2 * k) :=
      le.trans (by gcongr)
    have sq := pow_le_pow_left₀ (by positivity) b 2
    rw [mul_pow, Real.sq_sqrt hd] at sq
    unfold B at lo
    rw [div_lt_iff₀ (by positivity)] at lo
    linarith

theorem two_runs_theta [Finite A] (ab : a ≠ b) (hk : 2 ≤ k) :
    (fun n : ℕ => gamma k (replicate n a ++ replicate n b))
      =Θ[atTop] (fun n : ℕ => 1 / (n : ℝ) ^ 2) := by
  constructor
  · apply IsBigO.of_bound (10 ^ 10 * (k : ℝ) ^ 14 * (landau (2 * k) : ℝ) ^ 2)
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨lo,hi⟩ := two_runs_bounds ab hk hn
    simp only [Real.norm_of_nonneg (le_trans (by positivity) lo),
      Real.norm_of_nonneg (show 0 ≤ 1 / (n : ℝ) ^ 2 by positivity)]
    rw [← mul_div_assoc, mul_one]
    exact hi.trans (min_le_right _ _)
  · apply IsBigO.of_bound 64
    filter_upwards [eventually_gt_atTop 0] with n hn
    have lo := (two_runs_bounds ab hk hn).1
    simp only [Real.norm_of_nonneg (le_trans (by positivity) lo),
      Real.norm_of_nonneg (show 0 ≤ 1 / (n : ℝ) ^ 2 by positivity)]
    rw [mul_comm (64 : ℝ), div_mul_eq_div_div] at lo
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).mp lo]

end Gill.Optimal
