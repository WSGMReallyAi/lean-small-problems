module

public import LeanSmallProblems.FairCloneRange

/-! Transfer back to ordinary EFk, normalized diminishing returns and the
first failure of uniform EFk. -/
@[expose] public section
namespace FairMany
open Clone Set
variable {n m k r : ℕ}

def cloneSupply (n k : ℕ) := 2*k*n+4+overhead k n

lemma Clone.Built.failure (h : Built k n r) (s : r ≤ m) : Ordinary.Fails n m k := by
  obtain ⟨G,f,c,⟨P⟩⟩ := h
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp ((by decide : 0 < 2).trans_le P.agents)
  intro all
  have g := Ordinary.pull (I := Fin n) (G := G) (Nat.card_fin _) (c.trans_le s) all
  obtain ⟨b⟩ := ‹Nonempty (Fin n)›
  obtain ⟨X,p,po,w⟩ := g.solve (u := fun i ↦ P.u (side b i)) (fun _ ↦ P.mono _)
  exact P.fails b (Nat.card_fin _) X p po (Observers.ef (by decide : 0 < 1) w)

theorem Ordinary.clone_failure (hn : 2 ≤ n) (hk : 1 ≤ k) (hm : cloneSupply n k ≤ m) :
    Ordinary.Fails n m k := by
  obtain ⟨_,u,t⟩ := build_all hk hn
  exact u.failure (t.trans hm)

theorem Ordinary.clone_counterexample (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hm : cloneSupply n k ≤ m) :
    ∃ u : Fin n → Set (Fin m) → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ EF k u Y := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := clone_failure hn hk hm
  unfold Ordinary.Fails Grouped at h
  rw [cover_iff_dr] at h
  simp only [not_forall,exists_prop] at h
  obtain ⟨u,hu,z,dr,fail⟩ := h
  refine ⟨u,hu,z,dr,?_⟩
  rintro ⟨Y,p,po,f⟩
  exact fail ⟨Y,p,po,f.observers⟩

lemma Ordinary.first_le (hn : 2 ≤ n) (h : Ordinary.Fails n m k) : firstBad n k ≤ m := by
  apply failure_le
  intro yes
  apply h
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  apply cover_iff.mpr
  intro u hu
  obtain ⟨Y,p,po,f⟩ := yes.solve (Nat.card_fin _) (Nat.card_fin _).le hu
  exact ⟨Y,p,po,f.ef.observers⟩

theorem clone_upper (hn : 2 ≤ n) (hk : 1 ≤ k) :
    firstBad n k ≤ min (reserveSupply n k) (cloneSupply n k) :=
  le_min (reserve_upper hn) (Ordinary.first_le hn (Ordinary.clone_failure hn hk le_rfl))

theorem clone_flat (hn : 4 ≤ n) (hk : 2 ≤ k) : firstBad n k ≤ 2*k*n+4 := by
  exact Ordinary.first_le (by omega) ((flat_range hk hn).failure le_rfl)

/-- A single finite population below the old slope for every positive k. -/
theorem ten_witness (hk : 1 ≤ k) : ¬ Universal 10 (5*(4*k+3)-1) k := by
  obtain ⟨m,h,c⟩ := layered (n := 10) hk 1 (by decide) (by decide)
  have z := Ordinary.first_le (by decide : 2 ≤ 10) (h.failure le_rfl)
  rw [universal_iff_lt (by decide : 2 ≤ 10)]
  omega

end FairMany
