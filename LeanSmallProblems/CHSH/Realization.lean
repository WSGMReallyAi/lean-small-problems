module

public import LeanSmallProblems.CHSH.Qubit

/-!
# Realization and compression to at most one entangled pair
All index types may be infinite. The two columns are the projections onto
the half-sum and half-difference of the same two observables of Alice.
-/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace CHSH.Quantum

variable {I J K : Type*} {L : J → I} {R : K → I} {u : J → ℝ} {v : K → ℝ}
  {p : ℝ}

lemma scale {a t : ℝ} (ha : a ^ 2 ≤ t) :
    (a / √t) ^ 2 ≤ 1 ∧ √t * (a / √t) = a := by
  rcases ((sq_nonneg a).trans ha).eq_or_lt with h | h
  · subst t
    have hz := sq_eq_zero_iff.mp (le_antisymm ha (sq_nonneg a))
    simp [hz]
  · rw [div_pow, Real.sq_sqrt h.le]
    exact ⟨(div_le_iff₀ h).mpr (by simpa), mul_div_cancel₀ _ (Real.sqrt_pos.mpr h).ne'⟩

lemma normalize {a b : ℝ} (h : Cross a b p) :
    (a / √p) ^ 2 + (b / √(1 - p)) ^ 2 ≤ 1 := by
  rcases ((sq_nonneg a).trans h.1).eq_or_lt with h₁ | h₁
  · simpa [← h₁] using (scale h.2.1).1
  rcases ((sq_nonneg b).trans h.2.1).eq_or_lt with h₂ | h₂
  · simpa [← h₂] using (scale h.1).1
  rw [div_pow, div_pow, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le,
    div_add_div _ _ h₁.ne' h₂.ne', div_le_iff₀ (mul_pos h₁ h₂)]
  linarith [h.2.2]

def peak (f : J → ℝ) := sSup (insert 0 (Set.range fun i => f i ^ 2))

lemma peak_spec {f : J → ℝ} (hf : ∀ i, f i ^ 2 ≤ 1) :
    0 ≤ peak f ∧ peak f ≤ 1 ∧ ∀ i, f i ^ 2 ≤ peak f := by
  have hb : BddAbove (insert 0 (Set.range fun i => f i ^ 2)) := by
    refine ⟨1, ?_⟩
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact zero_le_one
    · exact hf i
  refine ⟨le_csSup hb (Or.inl rfl), ?_, fun i => le_csSup hb (Or.inr ⟨i, rfl⟩)⟩
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact zero_le_one
  · exact hf i

lemma peak_le {f : J → ℝ} {r : ℝ} (h : 0 ≤ r) (hf : ∀ i, f i ^ 2 ≤ r) : peak f ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact h
  · exact hf i

/-- Each violation of the unit disk must be internal to one receiver.
Two such violations with different owners contradict the crossed bounds. -/
def special (L : J → I) (R : K → I) (z : J → ℝ) (x : K → ℝ) : Set I :=
  {a | ∃ i j, L i = a ∧ R j = a ∧ 1 < z i ^ 2 + x j ^ 2}

lemma unique_special {z : J → ℝ} {x : K → ℝ}
    (h : ∀ i j, L i ≠ R j → z i ^ 2 + x j ^ 2 ≤ 1) :
    (special L R z x).Subsingleton := by
  rintro a ⟨i, j, hi, hj, hij⟩ b ⟨k, l, hk, hl, hkl⟩
  by_contra hn
  have h₁ : L i ≠ R l := by simpa [hi, hl] using hn
  have h₂ : L k ≠ R j := by simpa [hk, hj] using Ne.symm hn
  linarith [h i l h₁, h k j h₂]

/-- A witness on two real qubits. Only the party in S can act nontrivially
on the second tensor factor. -/
def Small (m : Model Q L R) : Prop :=
  (∃ a b, a ^ 2 + b ^ 2 = 1 ∧ m.A = alice a b ∧ m.D = alice a (-b)) ∧
  ∃ S : Set I, S.Subsingleton ∧ S ⊆ range L ∩ range R ∧ (∀ i, Local (L i ∈ S) (m.B i)) ∧
    (∀ j, Local (R j ∈ S) (m.C j))


/-- A single normalized two-qubit vector and local contractions work for every
setting simultaneously. The certificate preserves the angle parameter. -/
theorem realize (h : Allowed L R u v p) :
    ∃ m : Model Q L R, Small m ∧ Hits m u v ∧ angle m.A m.D m.w = p := by
  let z := fun i => u i / √p
  let x := fun j => v j / √(1 - p)
  have hz (i) : z i ^ 2 ≤ 1 := (scale (h.left i)).1
  have hx (j) : x j ^ 2 ≤ 1 := (scale (h.right j)).1
  have cross (i j) (hn : L i ≠ R j) : z i ^ 2 + x j ^ 2 ≤ 1 :=
    normalize (h.cross i j hn)
  let S := special L R z x
  have hs : S.Subsingleton := unique_special cross
  have hs' : S ⊆ range L ∩ range R := by
    rintro a ⟨i, j, hi, hj, _⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  obtain ⟨hz₀, hz₁, hz₂⟩ := peak_spec hz
  obtain ⟨hx₀, hx₁, hx₂⟩ := peak_spec hx
  let r := min (peak z) (1 - peak x)
  let t := 1 - peak z
  have hr : 0 ≤ r := le_min hz₀ (sub_nonneg.mpr hx₁)
  have ht : 0 ≤ t := sub_nonneg.mpr hz₁
  have hr₁ : r ≤ peak z := min_le_left _ _
  have hr₂ : r ≤ 1 - peak x := min_le_right _ _
  have hrt : r + t ≤ 1 := by unfold t; linarith
  obtain ⟨w, hw, hwz, hwx⟩ := state hr ht hrt
  have outer (i j) (hv : 1 < z i ^ 2 + x j ^ 2) : L i ∈ S ∧ R j ∈ S := by
    have e : L i = R j := by by_contra hn; exact (not_lt_of_ge (cross i j hn)) hv
    exact ⟨⟨i, j, rfl, e.symm, hv⟩, ⟨i, j, e, rfl, hv⟩⟩
  have left (i) (hn : L i ∉ S) : z i ^ 2 ≤ r := by
    refine le_min (hz₂ i) ?_
    have he : peak x ≤ 1 - z i ^ 2 := by
      refine peak_le (sub_nonneg.mpr (hz i)) ?_
      intro j
      linarith [le_of_not_gt (fun hv => hn (outer i j hv).1 :
        ¬1 < z i ^ 2 + x j ^ 2)]
    linarith
  have right (j) (hn : R j ∉ S) : x j ^ 2 ≤ t := by
    have he : peak z ≤ 1 - x j ^ 2 := by
      refine peak_le (sub_nonneg.mpr (hx j)) ?_
      intro i
      linarith [le_of_not_gt (fun hv => hn (outer i j hv).2 :
        ¬1 < z i ^ 2 + x j ^ 2)]
    unfold t
    linarith
  have lb (i) : z i ^ 2 ≤ 1 - t := by unfold t; linarith [hz₂ i]
  have rb (j) : x j ^ 2 ≤ 1 - r := by linarith [hx₂ j]
  choose B hb hab hbl heb using fun i => response hwz (lb i) (left i)
  choose C hc hac hcl hec using fun j => response hwx (rb j) (right j)
  have h₀ := Real.sq_sqrt h.range.1
  have h₁ := Real.sq_sqrt (sub_nonneg.mpr h.range.2)
  have ha : √p ^ 2 + √(1 - p) ^ 2 = 1 := by linarith
  let m : Model Q L R :=
    { w := w, unit := hw, A := alice √p √(1 - p), D := alice √p (-√(1 - p))
      B := B, C := C, ha := alice_obs ha, hd := alice_obs (by rw [neg_sq]; exact ha)
      hb := hb, hc := hc, ab := fun i => hab i _ _, ac := fun j => hac j _ _
      db := fun i => hab i _ _, dc := fun j => hac j _ _
      bb := fun i j hn => separate hs hn (hbl i) (hbl j)
      cc := fun i j hn => separate hs hn (hcl i) (hcl j)
      bc := fun i j hn => separate hs hn (hbl i) (hcl j) }
  refine ⟨m, ⟨⟨_, _, ha, rfl, rfl⟩, S, hs, hs', hbl, hcl⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    dsimp only [m]
    rw [plus_eq, map_smul, real_inner_smul_right, heb]
    exact (scale (h.left i)).2
  · intro j
    dsimp only [m]
    rw [minus_eq, map_smul, real_inner_smul_right, hec]
    exact (scale (h.right j)).2
  · dsimp only [m, angle]
    have e (a b : ℝ) : ⟪alice a b w, alice a (-b) w⟫ = (a ^ 2 - b ^ 2) * ⟪w, w⟫ := by
      rw [dot, dot]
      simp [alice]
      ring
    rw [e, hw, h₀, h₁]
    ring


/-- Compression preserves all the projected coordinates and the common
Alice parameter, not arbitrary unobserved correlations. -/
theorem compress {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : Model H L R} (h : Hits m u v) :
    ∃ n : Model Q L R, Small n ∧ Hits n u v ∧ angle n.A n.D n.w = angle m.A m.D m.w :=
  realize (necessary h)

def Attains (L : J → I) (R : K → I) (u : J → ℝ) (v : K → ℝ) :=
  ∃ m : Model Q L R, Small m ∧ Hits m u v

theorem attains_iff : Attains L R u v ↔ ∃ p, Allowed L R u v p := by
  constructor
  · rintro ⟨m, _, h⟩
    exact ⟨_, necessary h⟩
  · rintro ⟨p, hp⟩
    obtain ⟨m, hm, h, _⟩ := realize hp
    exact ⟨m, hm, h⟩

theorem binary_iff (a b : I → ℝ) : Attains id id a b ↔ Feasible a b univ := by
  rw [attains_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.range, fun i _ j _ => ⟨hp.left i, hp.right j, hp.cross i j⟩⟩
  · rintro ⟨p, hp, h⟩
    have hh (i j : I) := h i trivial j trivial
    exact ⟨p, hp, fun i => (hh i i).1, fun j => (hh j j).2.1, fun i j => (hh i j).2.2⟩

theorem quantum_scores (s : I → ℝ) :
    (∃ a b, Attains id id a b ∧ ∀ i, 2 * (a i + b i) = s i) ↔
    (∀ i, s i ^ 2 ≤ 8) ∧ ∀ i j, i ≠ j → s i ^ 2 + s j ^ 2 ≤ 8 := by
  simp only [binary_iff, scores_iff]

theorem quantum_triples (a b : I → ℝ) :
    Attains id id a b ↔ ∀ i j k, Feasible a b {i, j, k} := by
  rw [binary_iff, triple_iff]

end CHSH.Quantum
