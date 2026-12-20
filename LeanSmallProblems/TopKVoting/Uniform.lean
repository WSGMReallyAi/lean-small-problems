module

public import LeanSmallProblems.TopKVoting.Split

/-! # A uniform 92/25 bound for every ordered top-(n−2) election with n ≥ 5 -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Stride
open Paper Polar Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut RingCut Quota
open Pack (Ticket Allow)

variable {k n : ℕ} {σ : Profile k n} {w : Fin n} {S : Finset (Fin n)}
  {g : Fin n → Fin n} {r : σ.voters → ℝ}

lemma quiet (nd : ¬ Donor σ g w) (na : ¬ Active σ g w)
    (expensive : 0.156 < h σ w (g w)) (v : Fin n) : offer σ g w v = 0 := by
  have hn : ¬ Request σ g w v := fun h => na ⟨_,h⟩
  have hne : ¬ (g w = v ∧ h σ w v ≤ 0.156) := by
    rintro ⟨rfl,hv⟩
    exact expensive.not_ge hv
  simp [offer,nd,hn,hne]

variable [NeZero n]

lemma passive (hk : k + 2 = n) (hu : Core σ L S g) (hw : w ∈ S)
    (hr : Result σ S w r) (loc : Local σ g w r)
    (nd : ¬ Donor σ g w) (na : ¬ Active σ g w)
    (expensive : 0.156 < h σ w (g w)) : False := by
  have no := quiet nd na expensive
  have mx := cap_rate hk hr loc (K := 0) (fun v => (no v).le) (p := 0.5) (by norm_num)
  have tk := hr.2.2 _ _ _ (Pack.direct mx le_rfl)
  obtain ⟨hg,ed⟩ := hu.2.1 w hw
  have sup := Pack.support tk hg (Cycles.ne lo ed)
  have lim : share σ r ≤ 0.5 * (1 - cov σ w) := by
    rw [cov,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
    exact mono σ fun i => (mx i).2
  have pos : 0 ≤ share σ r := by
    unfold share
    exact div_nonneg (sum_nonneg fun i _ => hr.1 i) (by positivity)
  obtain ⟨_,_,_,_,_,q⟩ := ledger hg ed (floor_bound hk hu hw).le tk
  have big : 0.23502 < share σ r := lt_of_not_ge (protected_level q lim pos)
  rcases sources hk hu hw (by linarith) (by linarith) with ⟨a,ha,ne,ok⟩|⟨b,hb,ok⟩
  · have pay' : (pay σ g w a : ℝ) ≤ 100 - 200 * 0.125 := by
      rw [pay,no]
      simp [offer,ha,nd]
      norm_num
    exact big.not_ge ((discount_rate hr loc mx ne pay').trans ok)
  have ne : b ≠ w := hb.choose_spec.2.2.2.1
  have pay' : (pay σ g w b : ℝ) ≤ 100 - 200 * 0.055 := by
    rw [pay,no]
    unfold offer
    rw [ite_eq_right nd]
    split_ifs <;> norm_num
  exact big.not_ge ((discount_rate hr loc mx ne pay').trans ok)

/-- No single successor map, on any minimal internally failing set, survives
the same local policy applied to every omitted pair. -/
theorem eliminate (hk : k + 2 = n) (hu : Core σ L S g) (hw : w ∈ S)
    (hr : Result σ S w r) (loc : Local σ g w r) : False := by
  obtain ⟨hg,ed⟩ := hu.2.1 w hw
  have ht := floor_bound hk hu hw
  have m : 0 ≤ 1 - cov σ w := by linarith only [together σ w w,pair_pos σ w w]
  by_cases dd : Donor σ g w
  · have mx := cap_rate hk hr loc (bound σ g w) (p := 0.625) (by norm_num)
    have sup := Pack.support (hr.2.2 _ _ _ (simple mx)) hg (Cycles.ne lo ed)
    unfold Donor at dd
    linarith
  by_cases ac : Active σ g w
  · have tk := hr.2.2 _ _ _ (middle_allow hk hr loc dd ac ht)
    have good := active_floor hk hu hw ac (Pack.support tk hg (Cycles.ne lo ed))
    obtain ⟨_,_,_,_,_,q⟩ := ledger hg ed ht.le tk
    exact middle q rfl (by positivity) good
  by_cases cheap : h σ w (g w) ≤ 0.156
  · have ub (v) : offer σ g w v ≤ 6 := by
      have hn : ¬ Request σ g w v := fun h => ac ⟨_,h⟩
      unfold offer
      rw [ite_eq_right dd,ite_eq_right hn]
      split_ifs <;> decide
    have mx := cap_rate hk hr loc ub (p := 0.53) (by norm_num)
    obtain ⟨_,_,_,_,_,q⟩ := ledger hg ed ht.le (hr.2.2 _ _ _ (simple mx))
    exact donor q rfl (by positivity) cheap
  exact passive hk hu hw hr loc dd ac (lt_of_not_ge cheap)

theorem acyclic (hk : k + 2 = n) (S : Finset (Fin n)) : ¬ Bad σ L S := by
  intro bad
  obtain ⟨T,g,hu⟩ := core_of_bad bad
  have ht : Bad σ L T := ⟨hu.1,fun a ha => ⟨_,hu.2.1 a ha⟩⟩
  obtain ⟨w,hw,_,hr,loc⟩ := shared (σ := σ) hk (Pairs.size_one (by norm_num [L]) ht) g
  exact eliminate hk hu hw hr loc

theorem flows (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n) :
    ∃ w, ∀ b, Flow.Feasible σ (67 / 50) w (Flow.unit b) := by
  rw [show (67 / 50 : ℝ) = L by norm_num [L]]
  exact RingCut.flows σ hk hn high (acyclic hk)

theorem winner (σ : Profile k n) (hk : k + 2 = n) (hn : 5 ≤ n) :
    ∃ w, distortion σ w ≤ ENNReal.ofReal (92 / 25) := by
  obtain ⟨w,hw⟩ := RingCut.winner σ hk hn high (acyclic hk)
  refine ⟨w,?_⟩
  rwa [← Biased.pointwise,show (92 / 25 : ℝ) = 1 + 2 * L by norm_num [L]]

theorem upper (hk : k + 2 = n) (hn : 5 ≤ n) :
    Paper.W k n ≤ ENNReal.ofReal (92 / 25) := by
  rw [show (92 / 25 : ℝ) = 1 + 2 * (67 / 50) by norm_num,Flow.global_iff (by norm_num)]
  exact fun σ => flows σ hk hn

theorem biased (hk : k + 2 = n) (hn : 5 ≤ n) :
    Biased.W k n ≤ ENNReal.ofReal (92 / 25) := by
  rw [Biased.global_eq]
  exact upper hk hn

end TopKVoting.Stride
