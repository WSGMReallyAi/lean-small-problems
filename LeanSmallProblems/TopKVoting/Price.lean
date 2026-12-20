module

public import LeanSmallProblems.TopKVoting.Subset

/-! # Testing only permutation patterns above the base size -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Price
open Paper Biased Ballots Simultaneous TwoOmissions Cycles Atoms

variable {n k : ℕ} {L : ℝ}

/-- No cycle of length below four. Every proper nonempty union of cycles
and its complement both have size at most six. -/
def Pattern (f : Equiv.Perm (Fin n)) : Prop :=
  (∀ i, f i ≠ i ∧ f (f i) ≠ i ∧ f (f (f i)) ≠ i) ∧
  ∀ U : Finset (Fin n), U.Nonempty → U ≠ univ → (∀ a, f a ∈ U ↔ a ∈ U) →
    U.card ≤ 6 ∧ Uᶜ.card ≤ 6

/-- This formulation of a single orbit needs no choice of starting point. -/
theorem one_orbit {f : Equiv.Perm (Fin n)} (hp : Pattern f) (hn : 13 ≤ n)
    {U : Finset (Fin n)} (hu : U.Nonempty) (hf : ∀ a, f a ∈ U ↔ a ∈ U) : U = univ := by
  by_contra h
  obtain ⟨h₁,h₂⟩ := hp.2 U hu h hf
  rw [card_compl,Fintype.card_fin] at h₂
  omega

/-- For sizes strictly below n, keep the same number of omissions. -/
def Below (n : ℕ) (L : ℝ) : Prop :=
  ∀ m : ℕ, ∀ [NeZero m], 7 ≤ m → m < n → Biased.W (m - 2) m ≤ ENNReal.ofReal (1 + 2 * L)

variable [NeZero n] {σ : Profile k n}

lemma invariant_size (hk : k + 2 = n) (hl : 0 ≤ L) (hs : Below n L)
    {f : Equiv.Perm (Fin n)} (he : ∀ i, Fails σ L i (f i))
    (U : Finset (Fin n)) (hu : U ≠ univ) (hf : ∀ a, f a ∈ U ↔ a ∈ U) :
    U.card ≤ 6 := by
  by_contra! h
  have : NeZero U.card := ⟨by omega⟩
  have hc : U.card < n := by
    have ht := card_lt_card (show U ⊂ univ from ssubset_univ_iff.mpr hu)
    simpa using ht
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let s : Fin U.card ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  apply (hs U.card h hc).not_gt (closed s (by omega) hl (σ := σ) ?_)
  intro i
  have hj : f (s i) ∈ U := (hf _).mpr (e i).property
  obtain ⟨j,ej⟩ := e.surjective ⟨f (s i),hj⟩
  have hx : s j = f (s i) := congrArg Subtype.val ej
  exact ⟨j,hx.symm ▸ he (s i)⟩

theorem shape (hn : 8 ≤ n) (hk : k + 2 = n) (hl : 1.2 ≤ L) (hs : Below n L)
    (bad : ∀ i, ENNReal.ofReal (1 + 2 * L) < worst σ i) :
    (∀ i, High σ L i) ∧ ∃ f : Equiv.Perm (Fin n), Pattern f ∧
      ∀ i j, Fails σ L i j ↔ j = f i := by
  have hl0 : 0 ≤ L := by linarith
  have recd : (∀ i, High σ L i) ∧ ∃ f : Equiv.Perm (Fin n), (∀ i, f i ≠ i) ∧
      ∀ i j, Fails σ L i j ↔ j = f i := by
    cases n with
    | zero => omega
    | succ m =>
      cases k with
      | zero => omega
      | succ r =>
        have : NeZero m := ⟨by omega⟩
        have sm := hs m (by omega) (by omega)
        rw [show m - 2 = r by omega] at sm
        exact record (by omega) hl0 sm bad
  obtain ⟨hh,f,hnf,hf⟩ := recd
  have he (i) : Fails σ L i (f i) := (hf _ _).mpr rfl
  have edge (i) : Edge σ L i (f i) := ⟨hh i,he i⟩
  refine ⟨hh,f,⟨fun i => ⟨hnf i,?_,?_⟩,?_⟩,hf⟩
  · intro e
    have ht := edge (f i)
    rw [e] at ht
    exact no_pair hl (edge i) ht
  · intro e
    have ht := edge (f (f i))
    rw [e] at ht
    exact no_triangle hk.ge hl (edge i) (edge (f i)) ht
  · intro U hu hu' hc
    refine ⟨invariant_size hk hl0 hs he U hu' hc,invariant_size hk hl0 hs he Uᶜ ?_ ?_⟩
    · obtain ⟨i,hi⟩ := hu
      intro e
      exact mem_compl.mp (e.symm ▸ mem_univ i) hi
    · intro a
      rw [mem_compl,mem_compl,hc]

/-- No template matrices other than these are needed at an induction step. -/
def Check (k n : ℕ) [NeZero n] (L : ℝ) : Prop :=
  ∀ f : Equiv.Perm (Fin n), Pattern f → ∀ y : Fin n → Row n,
    (∀ i, y i ∈ library n) → (∀ i j, y i j = 0 ↔ j = f i) →
      ∃ p, Blocker (table k L y) p

theorem step_iff (hn : 8 ≤ n) (hk : k + 2 = n) (hl : 1.2 ≤ L) (hs : Below n L) :
    Biased.W k n ≤ ENNReal.ofReal (1 + 2 * L) ↔ Check k n L := by
  have hl0 : 0 ≤ L := by linarith
  constructor
  · intro h f _ y hy he
    by_contra hp
    exact h.not_gt ((strict_test k hl0).mpr ⟨y,hy,fun i => ⟨_,(he i _).mpr rfl⟩,hp⟩)
  · intro test
    by_contra! h
    obtain ⟨τ,_,y,hy,hz,ha⟩ := Atoms.counterexample hl0 h
    have bad (i) : ENNReal.ofReal (1 + 2 * L) < worst τ i := by
      simp only [worst,lt_iSup_iff]
      obtain ⟨j,hj⟩ := hz i
      exact ⟨vec (y i),fun a => Nat.cast_nonneg _,⟨j,by simp [vec,hj]⟩,ha i⟩
    obtain ⟨_,f,hf,he⟩ := shape hn hk hl hs bad
    have zero (i j) (e : y i j = 0) : j = f i :=
      (he i j).mp ⟨vec (y i),fun _ => Nat.cast_nonneg _,by simp [vec,e],ha i⟩
    have pat (i j) : y i j = 0 ↔ j = f i := by
      obtain ⟨u,hu⟩ := hz i
      exact ⟨zero i j,fun e => (e.trans (zero i u hu).symm) ▸ hu⟩
    exact (Simultaneous.possible (fun _ => hl0) (fun i j => Nat.cast_nonneg (α := ℝ) (y i j))
      (w := id) (k := k)).mp ⟨τ,ha⟩ (test f hf y hy pat)

/-- A single statement for all sizes, without an assumption on smaller elections. -/
theorem all_sizes (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    (∀ n : ℕ, ∀ [NeZero n], 7 ≤ n →
      Biased.W (n - 2) n = Biased.polarW (n - 2) n) ↔
    (∀ y : Fin 7 → Row 7, (∀ i, y i ∈ library 7) → legal y →
        ∃ p, Blocker (table 5 L y) p) ∧
    (∀ n : ℕ, ∀ [NeZero n], 8 ≤ n → Check (n - 2) n L) := by
  have hl : 1.2 ≤ L := by linarith
  have base := Atoms.two_omissions (n := 7) (k := 5) (by decide) rfl lo hi he
  have eq (r : ℕ) [NeZero r] (hr : 7 ≤ r) :
      Biased.W (r - 2) r = Biased.polarW (r - 2) r ↔
        Biased.W (r - 2) r ≤ ENNReal.ofReal (1 + 2 * L) := by
    have h : Biased.polarW (r - 2) r ≤ Biased.W (r - 2) r :=
      (polar_le_binary (by omega)).trans
        ((binary_le_mixed (r := 0)).trans mixed_le_biased)
    rw [le_antisymm_iff,and_iff_left h,exact_polar hr (by omega) lo hi he]
  constructor
  · intro h
    refine ⟨base.mp (h 7 le_rfl),?_⟩
    intro r inst hr
    have hs : Below r L := fun m _ hm _ => (eq m hm).mp (h m hm)
    exact (step_iff hr (by omega) hl hs).mp ((eq r (by omega)).mp (h r (by omega)))
  · rintro ⟨hb,hc⟩ r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro inst hr
      by_cases heq : r = 7
      · subst r; exact base.mpr hb
      have hs : Below r L := fun m _ hm lt => (eq m hm).mp (ih m lt hm)
      exact (eq r hr).mpr ((step_iff (by omega) (by omega) hl hs).mpr (hc r (by omega)))

end TopKVoting.Price
