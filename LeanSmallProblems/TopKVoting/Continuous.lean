module

public import LeanSmallProblems.TopKVoting.Split

/-! # No rationality hypothesis on the simultaneous charges -/

@[expose] public section
noncomputable section
open Finset Filter
namespace TopKVoting.Stride
open Paper Polar Linear TwoOmissions Cycles
open Pack (Ticket Allow)
open Load (missing missing_card)

variable {k n : ℕ} {σ : Profile k n} {w : Fin n} {S : Finset (Fin n)}
  {p B d ε : ℝ}

/-- The charge on one missing name, the other name receiving the remainder. -/
def Split (σ : Profile k n) (r : σ.voters → Fin n → ℝ) :=
  (∀ i a, 0 ≤ r i a) ∧ (∀ i a, a ∈ listed σ.report i → r i a = 0) ∧
    (∀ i a b, a ≠ b → missing σ i = {a,b} → r i a + r i b = 1)

theorem round {r : σ.voters → Fin n → ℝ} (ok : Split σ r)
    (hk : k + 2 = n) {D : ℕ} (hd : 0 < D) :
    ∃ C : σ.voters → Fin n → ℕ,
      (∀ i u v, u ≠ v → missing σ i = {u,v} → C i u + C i v = D) ∧
      (∀ i u, u ∈ listed σ.report i → C i u = 0) ∧
      ∀ i u, (C i u : ℝ) / D ≤ r i u + 1 / D := by
  classical
  choose l b ne eq using fun i => card_eq_two.mp (missing_card σ hk i)
  let N (i : σ.voters) := ⌊r i (l i) * D⌋₊
  have total (i) := ok.2.2 i _ _ (ne i) (eq i)
  have low (i) : (N i : ℝ) ≤ r i (l i) * D :=
    Nat.floor_le (mul_nonneg (ok.1 _ _) (by positivity))
  have cap (i) : N i ≤ D := by
    have h : (N i : ℝ) ≤ D := by
      linarith only [low i,mul_le_mul_of_nonneg_right
        (show r i (l i) ≤ 1 by linarith [total i,ok.1 i (b i)]) (Nat.cast_nonneg (α := ℝ) D)]
    exact_mod_cast h
  let C (i : σ.voters) (u : Fin n) := if u = l i then N i else if u = b i then D - N i else 0
  have offspec (i u) : u ∈ missing σ i ↔ u = l i ∨ u = b i := by simp [eq]
  refine ⟨C,?_,?_,?_⟩
  · intro i u v h e
    have hu := (offspec i u).mp (by simp [e])
    have hv := (offspec i v).mp (by simp [e])
    have hn := ne i
    have hc := cap i
    rcases hu with rfl|rfl <;> rcases hv with hv|hv <;> subst v <;>
      simp [C,Ne.symm hn,hn] at * <;> omega
  · intro i u hu
    have none : u ∉ missing σ i := by simp [Load.missing,hu]
    rw [offspec,not_or] at none
    simp [C,none.1,none.2]
  intro i u
  have hD : (0:ℝ) < D := by positivity
  rw [div_le_iff₀ hD,add_mul,div_mul_cancel₀ _ hD.ne']
  unfold C
  split
  next h => rw [h]; linarith [low i]
  split
  next h =>
    rw [h,Nat.cast_sub (cap i)]
    have hn : r i (l i) * D < (N i : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hn,congrArg (fun x : ℝ => x * D) (total i)]
  simp only [Nat.cast_zero]
  exact add_nonneg (mul_nonneg (ok.1 _ _) hD.le) zero_le_one

lemma relax {r s : σ.voters → ℝ} (ha : Allow σ w r p B d)
    (he : 0 ≤ ε) (h : ∀ i, s i ≤ r i + ε) : Allow σ w s p (B + ε) (d + ε) := by
  obtain ⟨R,E,ok,hr,he'⟩ := ha
  refine ⟨R,fun i => E i + ε,?_,by linarith,?_⟩
  · intro i
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ok i
    exact ⟨h₁,add_nonneg h₂ he,by linarith [h i],h₄⟩
  rw [avg_add,avg_const]
  linarith

/-- A single winner satisfies all the ticket tests for the original real shares.
No finite replication is claimed to represent an irrational fraction exactly. -/
theorem real_routing (hk : k + 2 = n) (hs : 3 ≤ S.card)
    {r : σ.voters → Fin n → ℝ} (ok : Split σ r) :
    ∃ w ∈ S, Result σ S w (fun i => r i w) := by
  have freq : ∃ᶠ D : ℕ in atTop, ∃ w ∈ S, ∀ p B d, Allow σ w (fun i => r i w) p B d →
      Ticket σ S w p (B + 1 / D) (d + 1 / D) := by
    apply Eventually.frequently
    filter_upwards [eventually_gt_atTop 0] with D hd
    obtain ⟨C,hb,hz,hc⟩ := round ok hk hd
    obtain ⟨w,hw,hr⟩ := routing (σ := σ) hk hs hd C hb hz
    exact ⟨w,hw,fun _ _ _ ha => hr.2.2 _ _ _ (relax ha (by positivity) (fun i => hc i w))⟩
  obtain ⟨w,hw,h⟩ := (frequently_exists_finset S).mp freq
  refine ⟨w,hw,fun i => ok.1 i w,fun i hi => ok.2.1 i w hi,?_⟩
  intro p B d ha x D Z V A X hA hX hv hz hb ht
  by_contra! fail
  let E := share σ Z - share σ D - ((B-d) * A +
    p * share σ (fun i => (1 - hit (listed σ.report) w i) * V i) + d * X)
  have he : 0 < E := by unfold E; linarith
  obtain ⟨N,hn⟩ := exists_nat_gt (X / E)
  obtain ⟨j,hj,hgt⟩ := (h.and_eventually (eventually_gt_atTop N)).exists
  have ineq := hj p B d ha x D Z V A X hA hX hv hz hb ht
  have hj' : (N : ℝ) < j := by exact_mod_cast hgt
  have hj0 : (0 : ℝ) < j := lt_of_le_of_lt (Nat.cast_nonneg _) hj'
  have sm : 1 / (j : ℝ) * X < E := by
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ hj0]
    linarith only [(div_lt_iff₀ he).mp (hn.trans hj')]
  unfold E at sm
  linarith only [ineq,sm]

end TopKVoting.Stride
