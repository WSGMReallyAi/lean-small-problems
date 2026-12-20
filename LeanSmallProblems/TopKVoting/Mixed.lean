module

public import LeanSmallProblems.TopKVoting.World
public import LeanSmallProblems.TopKVoting.Atoms

/-! # Optimal lotteries: a simultaneous two-sided support bound -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Mixed
open Paper Biased Ballots Variable Decision

variable {n k : ℕ} [NeZero n] {D : ℝ}

abbrev Attack (n : ℕ) := {x : Fin n → ℝ // (∀ a, 0 ≤ x a) ∧ ∃ o, x o = 0}

def test (D : ℝ) (x : Attack n) (b : Report k n) (a : Fin n) :=
  suffix b x.val a - (D - 1) / 2 * inversion b x.val

def solves {V : Type} [Fintype V] (r : V → Report k n) (m : V → ℝ) (D : ℝ) :=
  ∃ p ∈ simplex (Fin n), Safe (d := fun _ => k) r m D p

def feasible (k n : ℕ) [NeZero n] (D : ℝ) :=
  ∀ σ : Profile k n, solves σ.report (fun _ => 1) D

def weighted (k n : ℕ) [NeZero n] (D : ℝ) :=
  ∀ (V : Type) [Fintype V] (r : V → Report k n) (m : V → ℝ), (∀ i, 0 ≤ m i) →
    solves r m D

lemma tests {V : Type} [Fintype V] (r : V → Report k n) (m : V → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hd : 1 ≤ D) :
    solves r m D ↔ ∃ p, Blocker (fun (x : Attack n) a => ∑ i, m i * test D x (r i) a) p := by
  have eq (p : Fin n → ℝ) (hp : ∑ a, p a = 1) (x : Attack n) :
      ∑ a, p a * ∑ i, m i * test D x (r i) a =
      ∑ i, m i * ((∑ a, p a * suffix (r i) x.val a) - (D - 1) / 2 * inversion (r i) x.val) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    simp_rw [mul_left_comm (p _) (m i)]
    rw [← mul_sum]
    simp only [test,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul]
  constructor
  · rintro ⟨p,hp,h⟩
    refine ⟨p,hp.1,hp.2,fun x => ?_⟩
    rw [eq p hp.2]
    exact (lottery (d := fun _ => k) r m hm hd p hp.1 hp.2).mp h x.val x.property.1 x.property.2
  · rintro ⟨p,hp,ht,h⟩
    refine ⟨p,⟨hp,ht⟩,(lottery (d := fun _ => k) r m hm hd p hp ht).mpr ?_⟩
    intro x hx hz
    exact (eq p ht ⟨x,hx,hz⟩).symm.le.trans (h _)

def blend (D : ℝ) (t : Finset (Attack n)) (z : Attack n → ℝ)
    (b : Report k n) (a : Fin n) := ∑ x ∈ t, z x * test D x b a

theorem failure {V : Type} [Fintype V] (r : V → Report k n) (m : V → ℝ)
    (hm : ∀ i, 0 ≤ m i) (hd : 1 ≤ D) :
    ¬ solves r m D ↔ ∃ t : Finset (Attack n), t.card ≤ n ∧ ∃ z : Attack n → ℝ,
      (∀ x ∈ t, 0 ≤ z x) ∧ ∀ a, 0 < ∑ i, m i * blend D t z (r i) a := by
  rw [tests r m hm hd,obstruction]
  refine exists_congr fun t => and_congr_right fun _ => exists_congr fun z =>
    and_congr_right fun _ => forall_congr' fun a => ?_
  simp only [blend,mul_sum]
  rw [sum_comm]
  exact iff_of_eq (congrArg (fun v : ℝ => 0 < v)
    (sum_congr rfl fun i _ => sum_congr rfl fun x _ => mul_left_comm _ _ _))

/-- A product of two independent nonnegative measures. The ballot mixture
is shared by all scenarios and the scenario mixture by all candidates. -/
def Rectangle (k n : ℕ) [NeZero n] (D : ℝ) :=
  ∃ t : Finset (Attack n), t.card ≤ n ∧ ∃ z : Attack n → ℝ, (∀ x ∈ t, 0 ≤ z x) ∧
    ∃ s : Finset (Report k n), s.card ≤ n ∧ ∃ u : Report k n → ℝ, (∀ b ∈ s, 0 ≤ u b) ∧
      ∀ a, 0 < ∑ b ∈ s, u b * blend D t z b a

theorem rectangle (hd : 1 ≤ D) : ¬ weighted k n D ↔ Rectangle k n D := by
  classical
  unfold weighted
  push Not
  constructor
  · rintro ⟨V,inst,r,m,hm,h⟩
    obtain ⟨t,ht,z,hz,hg⟩ := (failure r m hm hd).mp h
    refine ⟨t,ht,z,hz,(obstruction (blend (k := k) D t z)).mp ?_⟩
    rintro ⟨p,hp,htp,hp'⟩
    obtain ⟨a,ha⟩ : ∃ a, 0 < p a := by
      by_contra! hh
      linarith [sum_nonpos (s := univ) fun i _ => hh i]
    have hh := sum_pos' (s := univ) (fun i _ => mul_nonneg (hp i) (hg i).le)
      ⟨a,mem_univ _,mul_pos ha (hg a)⟩
    simp_rw [mul_sum] at hh
    rw [sum_comm] at hh
    apply hh.not_ge
    apply sum_nonpos
    intro i _
    have hi := mul_nonpos_of_nonneg_of_nonpos (hm i) (hp' (r i))
    rw [mul_sum] at hi
    exact le_trans (sum_le_sum fun _ _ => le_of_eq (mul_left_comm _ _ _)) hi
  · rintro ⟨t,ht,z,hz,s,hs,u,hu,hg⟩
    refine ⟨s,inferInstance,fun i => i.val,fun i => u i,fun i => hu i i.property,?_⟩
    apply (failure _ _ _ hd).mpr
    · refine ⟨t,ht,z,hz,fun a => ?_⟩
      simpa only [← attach_eq_univ,sum_attach] using
        (show 0 < ∑ b ∈ s.attach, u b.val * blend D t z b.val a by
          rw [sum_attach s (fun b => u b * blend D t z b a)]
          exact hg a)
    · exact fun i => hu i i.property

theorem sparse (hd : 1 ≤ D) (h : Rectangle k n D) :
    ∃ σ : Profile k n, Uses σ n ∧ ¬ solves σ.report (fun _ => 1) D := by
  obtain ⟨t,ht,z,hz,hs⟩ := h
  obtain ⟨σ,hu,hp⟩ := build ((obstruction (blend (k := k) D t z)).mpr hs)
  refine ⟨σ,hu,(failure _ _ (fun _ => zero_le_one) hd).mpr ⟨t,ht,z,hz,?_⟩⟩
  simpa only [Pass,one_mul] using hp

theorem exact_test (hd : 1 ≤ D) : ¬ feasible k n D ↔ Rectangle k n D := by
  constructor
  · exact fun h => (rectangle hd).mp fun hw => h fun σ =>
      hw _ σ.report (fun _ => 1) (fun _ => zero_le_one)
  · intro h hf
    obtain ⟨σ,_,hs⟩ := sparse hd h
    exact hs (hf σ)

theorem weighted_iff (hd : 1 ≤ D) : weighted k n D ↔ feasible k n D :=
  not_iff_not.mp ((rectangle hd).trans (exact_test hd).symm)

end TopKVoting.Mixed
