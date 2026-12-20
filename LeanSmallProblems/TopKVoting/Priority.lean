module

public import LeanSmallProblems.TopKVoting.Kernel

/-!
# A zero-pattern criterion for finite distortion

Ballot types may also be generators of a finitely generated cone of profiles.
For each possible order of their masses, some action must be safe on every
initial segment on which the comparator has cost zero.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Priority

variable {B S A : Type} [Fintype B] {c : S → A → B → ℝ} {d : S → B → ℝ}

/-- Larger ranks denote more important ballot types. Ties are allowed. -/
def Covers (c : S → A → B → ℝ) (d : S → B → ℝ) :=
  ∀ r : B → ℕ, ∃ a, ∀ s b, 0 < c s a b → ∃ j, 0 < d s j ∧ r b ≤ r j

def Pure (c : S → A → B → ℝ) (d : S → B → ℝ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ u : B → ℝ, (∀ b, 0 ≤ u b) →
    ∃ a, ∀ s, ∑ b, u b * c s a b ≤ D * ∑ b, u b * d s b

def Random [Fintype A] (c : S → A → B → ℝ) (d : S → B → ℝ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ u : B → ℝ, (∀ b, 0 ≤ u b) →
    ∃ p : A → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
      ∀ s, ∑ a, p a * (∑ b, u b * c s a b) ≤ D * ∑ b, u b * d s b

omit [Fintype B] in
lemma ranks [Finite B] (u : B → ℝ) : ∃ r : B → ℕ, ∀ b j, r b ≤ r j → u b ≤ u j := by
  classical
  let := Fintype.ofFinite B
  refine ⟨fun b => (univ.filter fun i => u i ≤ u b).card, ?_⟩
  intro b j h
  by_contra! hn
  apply (not_lt_of_ge h)
  apply card_lt_card
  constructor
  · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans hn.le⟩
  · intro he
    exact hn.not_ge (mem_filter.mp (he (mem_filter.mpr ⟨mem_univ b,le_rfl⟩))).2

lemma bound {I : Type} [Finite I] (f : I → ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, f i ≤ M := by
  let := Fintype.ofFinite I
  refine ⟨∑ i, |f i|, sum_nonneg fun _ _ => abs_nonneg _, fun i => ?_⟩
  exact (le_abs_self _).trans (single_le_sum (f := fun j => |f j|)
    (fun _ _ => abs_nonneg _) (mem_univ i))

theorem sufficient [Finite S] [Finite A] (hd : ∀ s j, 0 ≤ d s j)
    (h : Covers c d) : Pure c d := by
  obtain ⟨M,hm,hM⟩ := bound (fun t : S × A × B × B => c t.1 t.2.1 t.2.2.1 / d t.1 t.2.2.2)
  refine ⟨(Fintype.card B : ℝ) * M,by positivity,?_⟩
  intro u hu
  obtain ⟨r,hr⟩ := ranks u
  obtain ⟨a,ha⟩ := h r
  refine ⟨a,fun s => ?_⟩
  have hs : 0 ≤ ∑ j, u j * d s j := sum_nonneg fun j _ => mul_nonneg (hu j) (hd s j)
  have he (b : B) : u b * c s a b ≤ M * ∑ j, u j * d s j := by
    by_cases hp : 0 < c s a b
    · obtain ⟨j,hj,hbj⟩ := ha s b hp
      have hh := (div_le_iff₀ hj).mp (hM (s,a,b,j))
      calc
        _ ≤ u j * (M * d s j) := mul_le_mul (hr b j hbj) hh hp.le (hu j)
        _ = M * (u j * d s j) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => u j * d s j)
          (fun j _ => mul_nonneg (hu j) (hd s j)) (mem_univ j)) hm
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hu b) (le_of_not_gt hp)) (mul_nonneg hm hs)
  apply (sum_le_sum (s := univ) (fun b _ => he b)).trans
  simp [mul_assoc]

theorem necessary [Finite A] (hc : ∀ s a b, 0 ≤ c s a b) (hd : ∀ s b, 0 ≤ d s b)
    (h : Pure c d) : Covers c d := by
  obtain ⟨D,hD,H⟩ := h
  intro r
  by_contra! hf
  choose s b hb hh using hf
  obtain ⟨M,hm,hM⟩ := bound (fun a => D * (∑ j, d (s a) j) / c (s a) a (b a))
  let K := M + 1
  have hk : 1 ≤ K := by unfold K; linarith
  have hk' : 0 < K := by linarith
  let u (i : B) := K ^ r i
  have hu (i : B) : 0 < u i := by unfold u; positivity
  obtain ⟨a,ha⟩ := H u (fun i => (hu i).le)
  have hh' (j : B) : K * (u j * d (s a) j) ≤ u (b a) * d (s a) j := by
    by_cases hj : 0 < d (s a) j
    · rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hj.le
      unfold u
      rw [mul_comm,← pow_succ]
      exact pow_le_pow_right₀ hk (hh a j hj)
    rw [le_antisymm (le_of_not_gt hj) (hd _ _)]
    simp
  have he := sum_le_sum (s := univ) fun j _ => hh' j
  rw [← mul_sum, ← mul_sum] at he
  have ht := (div_lt_iff₀ (hb a)).mp (lt_of_le_of_lt (hM a) (show M < K by unfold K; linarith))
  have hl := single_le_sum (f := fun j => u j * c (s a) a j)
    (fun j _ => mul_nonneg (hu j).le (hc _ _ _)) (mem_univ (b a))
  have ht' := mul_lt_mul_of_pos_left ht (hu (b a))
  linarith only [ht', mul_le_mul_of_nonneg_left he hD,
    mul_le_mul_of_nonneg_left (hl.trans (ha (s a))) hk'.le]

theorem random_of_pure [Fintype A] (h : Pure c d) : Random c d := by
  classical
  obtain ⟨D,hD,H⟩ := h
  refine ⟨D,hD,fun u hu => ?_⟩
  obtain ⟨a,ha⟩ := H u hu
  refine ⟨fun i => if i = a then 1 else 0,fun i => by by_cases e : i = a <;> simp [e],by simp,?_⟩
  simpa using ha

theorem pure_of_random [Fintype A] (hc : ∀ s a b, 0 ≤ c s a b)
    (h : Random c d) : Pure c d := by
  classical
  obtain ⟨D,hD,H⟩ := h
  let N : ℝ := Fintype.card A
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨N*D,mul_nonneg hn hD,fun u hu => ?_⟩
  obtain ⟨p,hp,hs,ha⟩ := H u hu
  have hex : ∃ a, 1 ≤ N * p a := by
    by_contra! hf
    have hne : univ.Nonempty (α := A) := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at hs
      norm_num at hs
    have he := sum_lt_sum_of_nonempty hne (fun a _ => hf a)
    rw [← mul_sum,hs] at he
    simp [N] at he
  obtain ⟨a,hpa⟩ := hex
  refine ⟨a,fun s => ?_⟩
  let g (i : A) := ∑ b, u b * c s i b
  have hg (i : A) : 0 ≤ g i := sum_nonneg fun b _ => mul_nonneg (hu b) (hc s i b)
  have hl := single_le_sum (f := fun i => p i * g i)
    (fun i _ => mul_nonneg (hp i) (hg i)) (mem_univ a)
  calc
    g a ≤ N*p a*g a := le_mul_of_one_le_left (hg a) hpa
    _ ≤ _ := by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left (hl.trans (ha s)) hn

theorem classification [Fintype A] [Finite S]
    (hc : ∀ s a b, 0 ≤ c s a b) (hd : ∀ s b, 0 ≤ d s b) :
    (Pure c d ↔ Covers c d) ∧ (Random c d ↔ Covers c d) :=
  ⟨⟨necessary hc hd,sufficient hd⟩,
    ⟨fun h => necessary hc hd (pure_of_random hc h),fun h => random_of_pure (sufficient hd h)⟩⟩

end TopKVoting.Priority
