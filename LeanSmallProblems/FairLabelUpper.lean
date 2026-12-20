module

public import LeanSmallProblems.FairLabelImage

/-! An upper bound for every population. It already holds against
ordinary observer-specific deletions. -/
@[expose] public section
namespace FairMany
open PairBlock Set

variable {g n m k s : ℕ}

def extraSupply (g k : ℕ) := 2 * k * g / (4 * k + 1) + 1

def labelSupply (n k : ℕ) :=
  n / 2 * (4*k+3) + extraSupply (n/2) k + n % 2 * (3*k+1)

lemma extraSupply_lt (g k : ℕ) : 2 * k * g < (4 * k + 1) * extraSupply g k := by
  unfold extraSupply
  rw [Nat.mul_add,mul_one]
  have := Nat.mod_add_div (2*k*g) (4*k+1)
  have := Nat.mod_lt (2*k*g) (by omega : 0 < 4*k+1)
  omega

lemma extraSupply_le (g k : ℕ) : (4 * k + 1) * extraSupply g k ≤ 2 * k * g + (4 * k + 1) := by
  unfold extraSupply
  rw [Nat.mul_add,mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem Ordinary.label_even (hk : 0 < k) (hg : 0 < g) (big : 2 * k * g < (4 * k + 1) * s) :
    Ordinary.Fails (2*g) (g*(4*k+3)+s) k := by
  have pos : 0 < s := by by_contra! h; rw [show s = 0 by omega,mul_zero] at big; omega
  have : Nonempty (Fin g) := Fin.pos_iff_nonempty.mp hg
  let z : Fin s := ⟨0,pos⟩
  let D := poolCopies (Fin g) z k
  let C : Set (PoolStock (Fin g) (Fin s) k) := range Sum.inl
  have p : Supply D C := poolCopies_supply _ _ _
  have count : C.ncard = s := by
    rw [ncard_range_of_injective Sum.inl_injective,Nat.card_fin]
  have goods := p.goods
  rw [Nat.card_fin,count] at goods
  have actors : Nat.card (Fin g × Bool) = 2*g := by simp [mul_comm]
  intro ok
  have a := Ordinary.pull actors goods.le ok
  have le := (p.all_lists hk (by decide : 0 < 1) hk).mp (fun E _ ↦
    a.solve (u := personal D E) (fun i ↦ (D i.1).listed_strict _ _))
  rw [Nat.card_fin,count] at le
  exact big.not_ge (le.resolve_left (lt_irrefl _))

theorem Ordinary.label_failure (hk : 0 < k) (hn : 2 ≤ n) (hm : labelSupply n k ≤ m) :
    Ordinary.Fails n m k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have x := Ordinary.label_even hk (show 0 < n/2 by omega) (extraSupply_lt _ _)
  unfold labelSupply at hm
  by_cases e : n%2 = 0
  · rw [show 2*(n/2) = n by omega] at x
    exact fun h ↦ x (Ordinary.pull (Nat.card_fin _) (by rw [Nat.card_fin]; omega) h)
  have t := x.add (by omega)
  rw [show 2*(n/2)+1 = n by omega] at t
  rw [show n%2 = 1 by omega,one_mul] at hm
  exact fun h ↦ t (Ordinary.pull (Nat.card_fin _) (by rw [Nat.card_fin]; omega) h)

theorem Ordinary.label_counterexample (hk : 0 < k) (hn : 2 ≤ n) (hm : labelSupply n k ≤ m) :
    ∃ u : Fin n → Set (Fin m) → ℕ, (∀ i, StrictMono (u i)) ∧
      (∀ i, u i ∅ = 0) ∧ (∀ i, FairDivision.DR (u i)) ∧
      ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ EF k u Y := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have h := Ordinary.label_failure hk hn hm
  unfold Ordinary.Fails Grouped at h
  rw [cover_iff_dr] at h
  simp only [not_forall,exists_prop] at h
  obtain ⟨u,hu,z,dr,fail⟩ := h
  refine ⟨u,hu,z,dr,?_⟩
  rintro ⟨Y,p,po,f⟩
  exact fail ⟨Y,p,po,f.observers⟩

theorem label_upper (hk : 0 < k) (hn : 2 ≤ n) : firstBad n k ≤ labelSupply n k := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  apply failure_le
  intro yes
  obtain ⟨u,hu,_,_,bad⟩ := Ordinary.label_counterexample hk hn (le_refl (labelSupply n k))
  obtain ⟨Y,p,po,f⟩ := yes.solve (Nat.card_fin _) (Nat.card_fin _).le hu
  exact bad ⟨Y,p,po,f.ef⟩

end FairMany
