module

public import LeanSmallProblems.TopKVoting.Path

/-!
# Reduction to a long cycle

The four local inputs are explicit hypotheses. Their projection certificates
are checked separately by scripts/top-k/Projection.py, outside Lean.
-/

@[expose] public section
noncomputable section
open scoped ENNReal
namespace TopKVoting.LongCycle
open Paper Polar Linear TwoOmissions Cycles PolarLimit Paths

variable {k n : ℕ} [NeZero n] {L r : ℝ} {σ : Profile k n} {a b c d : Fin n}

/-- Weaken the last edge into a low-coverage name. -/
def Link (σ : Profile k n) (L r : ℝ) (c d : Fin n) :=
  r ≤ cov σ c ∧ cov σ d < r ∧ h σ c d < step L (cov σ d)

/-- Local inputs. A second link into d would shorten the path. -/
structure Local (σ : Profile k n) (L r : ℝ) : Prop where
  cap : ∀ {a b c d}, Edge σ L a b → Edge σ L b c → Link σ L r c d →
    ¬ Link σ L r b d → cov σ a < 0.703
  extend : ∀ {x a b c d}, Edge σ L x a → Edge σ L a b → Edge σ L b c →
    Link σ L r c d → ¬ Link σ L r b d → False
  four : ∀ {a b c d}, Edge σ L a b → Edge σ L b c → Edge σ L c d → Edge σ L d a → False
  five : ∀ {a b c d e}, Edge σ L a b → Edge σ L b c → Edge σ L c d → Edge σ L d e →
    Edge σ L e a → False

def Live (σ : Profile k n) (L r : ℝ) (a : Fin n) :=
  r ≤ cov σ a ∧ (∀ d, ¬ Link σ L r a d) ∧
    (∀ b d, Edge σ L a b → ¬ Link σ L r b d) ∧
    ∀ b c d, Edge σ L a b → Edge σ L b c → ¬ Link σ L r c d

lemma source (hl : 1.2 ≤ L) (hr : (1 + L) * r = 1) (e : Edge σ L a b) :
    r ≤ cov σ a := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + L by linarith)
  rw [hr]
  exact e.1

omit [NeZero n] in
lemma link_heavy (u : Link σ L r a d) :
    L - (1 + L) * cov σ d < pair σ a d := by
  have had : a ≠ d := by rintro rfl; exact u.2.1.not_ge u.1
  have hh := u.2.2
  rw [cmp_eq had] at hh
  unfold step at hh
  linarith [(loss_bounds σ (Finset.mem_singleton_self d) a).2]

lemma exists_live (hn : 7 ≤ n) (hk : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) (cert : Local σ L r) : ∃ a, Live σ L r a := by
  have hl : 1.2 ≤ L := by linarith
  obtain ⟨a,ha,hs⟩ := Paths.select hn hk lo hi he hr σ
  have light (d) (hd : cov σ d < r) : pair σ a d ≤ L - (1 + L) * cov σ d := by
    by_contra! hq
    have h := (terminal hl hr hd).trans hq
    rcases hs d hd with h'|h' <;> linarith [together σ a d]
  have tall (d) (hd : cov σ d < r) : 0.703 ≤ cov σ a := by
    rcases hs d hd with h'|h' <;> linarith [pair_pos σ a d]
  have two (b d) (e : Edge σ L a b) (u : Link σ L r b d) : False := by
    have hd := u.2.1
    have hbd : b ≠ d := by rintro rfl; exact hd.not_ge u.1
    have had : a ≠ d := by rintro rfl; exact hd.not_ge ha
    exact (tall d hd).not_gt
      (last_two_weak hk lo hi he hr e hbd had u.2.2 hd (light d hd)).1
  refine ⟨a,ha,fun d u => (light d u.2.1).not_gt (link_heavy u),two,?_⟩
  intro b c d e f u
  exact (tall d u.2.1).not_gt (cert.cap e f u (two b d e))

lemma closed (lo : 1.205 ≤ L) (hr : (1 + L) * r = 1) (cert : Local σ L r)
    (ha : Live σ L r a) (e : Edge σ L a b) : Live σ L r b := by
  have hl : 1.2 ≤ L := by linarith
  have hb : r ≤ cov σ b := by
    by_contra! h
    exact ha.2.1 b ⟨ha.1,h,single hl hr e⟩
  exact ⟨hb,fun d => ha.2.2.1 b d e,fun c d => ha.2.2.2 b c d e,
    fun c t d f g u => cert.extend e f g u (ha.2.2.2 b c d e f)⟩

/-- Failure forces a simple directed cycle of at least six distinct names.
All names on this cycle remain in the live set along any further path. -/
theorem reduction (hn : 7 ≤ n) (hk : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2)
    (hr : (1 + L) * r = 1) (cert : Local σ L r)
    (bad : ∀ a, ENNReal.ofReal (1 + 2 * L) < Biased.worst σ a) :
    ∃ (m : ℕ) (u : ℕ → Fin n), 6 ≤ m ∧ u m = u 0 ∧ Set.InjOn u (Set.Iio m) ∧
      ∀ i, Live σ L r (u i) ∧ Edge σ L (u i) (u (i+1)) := by
  classical
  have hl : 1.2 ≤ L := by linarith
  let S := {a : Fin n // Live σ L r a}
  have outgoing (a : S) : ∃ b : S, Edge σ L a.val b.val := by
    by_contra! hf
    apply (bad a.val).not_ge
    refine iSup_le fun x => iSup_le fun hx => iSup_le ?_
    rintro ⟨b,hb⟩
    by_contra! he'
    have hh : High σ L a.val := by
      unfold High
      linarith [mul_le_mul_of_nonneg_left a.property.1 (show 0 ≤ 1 + L by linarith)]
    have e : Edge σ L a.val b := ⟨hh,x,hx,hb,he'⟩
    exact hf ⟨b,closed lo hr cert a.property e⟩ e
  choose F hF using outgoing
  obtain ⟨s,hs⟩ := exists_live hn hk lo hi he hr cert
  let v : ℕ → Fin n := fun i => (F^[i] ⟨s,hs⟩).val
  have hv (i : ℕ) : Live σ L r (v i) ∧ Edge σ L (v i) (v (i+1)) := by
    unfold v
    rw [Function.iterate_succ_apply']
    exact ⟨Subtype.property _,hF _⟩
  have repeatExists : ∃ m : ℕ, 0 < m ∧ ∃ i, v (i+m) = v i := by
    obtain ⟨i,j,hij,h⟩ := Finite.exists_ne_map_eq_of_infinite v
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact ⟨j-i,by omega,i,by rwa [Nat.add_sub_of_le h'.le,eq_comm]⟩
    · exact ⟨i-j,by omega,j,by rwa [Nat.add_sub_of_le h'.le]⟩
  let m := Nat.find repeatExists
  obtain ⟨hm,j,hj⟩ := Nat.find_spec repeatExists
  let u := fun i => v (j+i)
  have hu (i : ℕ) : Live σ L r (u i) ∧ Edge σ L (u i) (u (i+1)) := hv (j+i)
  have hu0 : u m = u 0 := hj
  have sep (a b : ℕ) (hab : a < b) (hb : b < m) (h : u a = u b) : False := by
    have h' : v (j+a+(b-a)) = v (j+a) := by
      rw [show j+a+(b-a) = j+b by omega]
      exact h.symm
    have H : m ≤ b-a := Nat.find_min' repeatExists ⟨by omega,j+a,h'⟩
    omega
  refine ⟨m,u,?_,hu0,?_,hu⟩
  · have hk' : n ≤ k+2 := by omega
    have h1 := (hu 0).2
    have h2 := (hu 1).2
    have h3 := (hu 2).2
    have h4 := (hu 3).2
    have h5 := (hu 4).2
    change 0 < m at hm
    by_contra! h
    interval_cases m
    · exact Cycles.ne hl h1 hu0.symm
    · rw [show 1+1 = (2:ℕ) by rfl,hu0] at h2
      exact no_pair hl h1 h2
    · rw [show 2+1 = (3:ℕ) by rfl,hu0] at h3
      exact no_triangle hk' hl h1 h2 h3
    · rw [show 3+1 = (4:ℕ) by rfl,hu0] at h4
      exact cert.four h1 h2 h3 h4
    · rw [show 4+1 = (5:ℕ) by rfl,hu0] at h5
      exact cert.five h1 h2 h3 h4 h5
  · intro a ha b hb h
    exact le_antisymm (le_of_not_gt fun hh => sep b a hh ha h.symm)
      (le_of_not_gt fun hh => sep a b hh hb h)

end TopKVoting.LongCycle
