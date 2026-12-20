module
public import LeanSmallProblems.BlackHoles.RotationRangeMass

/-! # A compact finite-time criterion for a single trajectory and its projections -/
@[expose] public section
noncomputable section
namespace RotationJetSurvival
open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

structure Tests (K : ℕ → Set X) : Prop where
  decrease : ∀ n, K (n + 1) ⊆ K n
  first : IsCompact (K 0)
  closed : ∀ n, IsClosed (K n)

variable {K : ℕ → Set X}

theorem simultaneous (h : Tests K) :
    (∃ x, ∀ n, x ∈ K n) ↔ ∀ n, (K n).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩ n
    exact ⟨x,hx n⟩
  · intro he
    obtain ⟨x,hx⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K h.decrease he
        h.first h.closed
    exact ⟨x,mem_iInter.mp hx⟩

theorem projection [T1Space Y] (h : Tests K) {f : X → Y} (hf : Continuous f) :
    f '' (⋂ n, K n) = ⋂ n, f '' K n := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact mem_iInter.mpr fun n => ⟨x,mem_iInter.mp hx n,rfl⟩
  intro hy
  let A := fun n => K n ∩ f ⁻¹' ({y} : Set Y)
  have hc : IsClosed (f ⁻¹' ({y} : Set Y)) := isClosed_singleton.preimage hf
  have ha : Tests A := ⟨fun n _ hx => ⟨h.decrease n hx.1,hx.2⟩,
    h.first.inter_right hc,fun n => (h.closed n).inter hc⟩
  obtain ⟨x,hx⟩ := (simultaneous ha).mpr (by
    intro n
    obtain ⟨z,hz,he⟩ := mem_iInter.mp hy n
    exact ⟨z,hz,he⟩)
  exact ⟨x,mem_iInter.mpr fun n => (hx n).1,(hx 0).2⟩

theorem finite_exclusion (h : Tests K) {U : Set X} (hu : IsOpen U)
    (hi : (⋂ n, K n) ⊆ U) : ∃ n, K n ⊆ U := by
  let A := fun n => K n ∩ Uᶜ
  have ha : Tests A := ⟨fun n _ hx => ⟨h.decrease n hx.1,hx.2⟩,
    h.first.inter_right hu.isClosed_compl,fun n => (h.closed n).inter hu.isClosed_compl⟩
  by_contra! hn
  obtain ⟨x,hx⟩ := (simultaneous ha).mpr (fun n => by
    obtain ⟨x,hx,he⟩ := not_subset.mp (hn n)
    exact ⟨x,hx,he⟩)
  exact (hx 0).2 (hi (mem_iInter.mpr fun n => (hx n).1))

theorem compact_slices [T2Space Y] {f : X → Y} (hf : Continuous f)
    (L : ℕ → ℕ → Set X) (hl : ∀ k, Tests (L k)) :
    ∀ k, IsCompact (⋂ n, f '' (L k n)) ∧ IsClosed (⋂ n, f '' (L k n)) := by
  intro k
  rw [← projection (hl k) hf]
  have hc : IsCompact (⋂ n, L k n) :=
    (hl k).first.of_isClosed_subset (isClosed_iInter (hl k).closed) (iInter_subset _ 0)
  exact ⟨hc.image hf,(hc.image hf).isClosed⟩

theorem barrier {t h v s : ℝ} (hh : 0 ≤ h) (ht : h ≤ t)
    (he : t ^ 2 + s = h ^ 2 + 4 * v) :
    s ≤ 4 * v ∧ -2 * v + h * (t - h) = -((t - h) ^ 2 + s) / 2 := by
  constructor
  · nlinarith
  · linarith

theorem flux {t h v s : ℝ} (hh : 0 ≤ h) (ht : h ≤ t)
    (he : t ^ 2 + s = h ^ 2 + 4 * v) (hs : 0 ≤ s) :
    0 ≤ s ∧ s ≤ -2 * (-2 * v) := by
  exact ⟨hs,by linarith [(barrier hh ht he).1]⟩

end RotationJetSurvival
