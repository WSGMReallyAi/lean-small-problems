module

public import Mathlib

/-!
# 固定一侧后，哪些列因子能在另一侧连续读出

任意有限指标集合，允许有缺口。每个除数出现的位置必须是一个完整的剩余类。
-/

@[expose] public section
namespace Erdos677.StepDecode
open Finset

variable {S : Finset ℕ} {V : ℕ → ℕ} {x y G : ℕ}

def regular (S : Finset ℕ) (V : ℕ → ℕ) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ d, d ∣ V i → (d ∣ V j ↔ i ≡ j [MOD d])

def reads (S : Finset ℕ) (V : ℕ → ℕ) (x : ℕ) := ∀ i ∈ S, V i ∣ x + i

lemma move {i j d : ℕ} (hd : d ∣ x + i) :
    d ∣ x + j ↔ i ≡ j [MOD d] := by
  rw [← Nat.modEq_zero_iff_dvd]
  have h := Nat.modEq_zero_iff_dvd.mpr hd
  exact ⟨fun h' => Nat.ModEq.add_left_cancel' x (h.trans h'.symm),
    fun e => (e.symm.add_left x).trans h⟩

lemma detect (hf : ∀ i ∈ S, V i ≠ 0) (D : ℕ)
    (h : ∀ i ∈ S, (V i).gcd G ∣ D) : (S.lcm V).gcd G ∣ D := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨hu,hg⟩ := Nat.dvd_gcd_iff.mp hd
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hf), factorization_lcm hf,
    Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero he)] at hu
  obtain ⟨i,hi,hi'⟩ := hu
  exact (Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization (hf i hi)).mpr hi') hg).trans (h i hi)

lemma lift (hf : ∀ i ∈ S, V i ≠ 0)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≡ j [MOD (V i).gcd (V j)]) : ∃ x, reads S V x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [reads]⟩
  | @insert j S _ ih =>
    have sub : S ⊆ insert j S := subset_insert _ _
    have hj := mem_insert_self j S
    have hf' := fun i hi => hf i (sub hi)
    obtain ⟨x,hx⟩ := ih hf' (fun i hi l hl => hp i (sub hi) l (sub hl))
    have hd : (S.lcm V).gcd (V j) ∣ x + j := by
      apply detect hf'
      intro i hi
      exact (move ((Nat.gcd_dvd_left (V i) (V j)).trans (hx i hi))).mpr
        (hp i (sub hi) j hj)
    let u := V j - j % V j
    have hu : V j ∣ u + j := by
      apply Nat.modEq_zero_iff_dvd.mp
      have he : j ≡ j % V j [MOD V j] := (Nat.mod_mod _ _).symm
      apply (he.add_left u).trans
      rw [show u + j % V j = V j from Nat.sub_add_cancel
        (Nat.mod_lt _ (Nat.pos_of_ne_zero (hf j hj))).le]
      exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
    have hm : x ≡ u [MOD (S.lcm V).gcd (V j)] :=
      Nat.ModEq.add_right_cancel' j (hd.modEq_zero_nat.trans
        ((Nat.gcd_dvd_right _ _).trans hu).modEq_zero_nat.symm)
    obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder' hm
    refine ⟨z,fun i hi => ?_⟩
    rcases mem_insert.mp hi with rfl|hi'
    · exact Nat.modEq_zero_iff_dvd.mp ((hz'.add_right _).trans hu.modEq_zero_nat)
    exact Nat.modEq_zero_iff_dvd.mp (((hz.of_dvd (dvd_lcm hi')).add_right i).trans
      (hx i hi').modEq_zero_nat)

lemma exact_read (hf : ∀ i ∈ S, V i ≠ 0) (hr : regular S V) (hx : reads S V x) :
    ∀ j ∈ S, (S.lcm V).gcd (x + j) = V j := by
  intro j hj
  refine Nat.dvd_antisymm (detect hf _ ?_) (Nat.dvd_gcd (dvd_lcm hj) (hx j hj))
  intro i hi
  have hd := Nat.gcd_dvd_left (V i) (x + j)
  exact (hr i hi j hj _ hd).mpr ((move (hd.trans (hx i hi))).mp (Nat.gcd_dvd_right _ _))

theorem criterion (hf : ∀ i ∈ S, V i ≠ 0) :
    regular S V ↔ ∃ x, ∀ j ∈ S, (S.lcm V).gcd (x + j) = V j := by
  constructor
  · intro hr
    obtain ⟨x,hx⟩ := lift hf (fun i hi j hj =>
      (hr i hi j hj _ (Nat.gcd_dvd_left _ _)).mp (Nat.gcd_dvd_right _ _))
    exact ⟨x,exact_read hf hr hx⟩
  · rintro ⟨z,hz⟩ i hi j hj d hd
    rw [← hz i hi, Nat.dvd_gcd_iff] at hd
    rw [← hz j hj, Nat.dvd_gcd_iff, and_iff_right hd.1]
    exact move hd.2

theorem residue (hx : reads S V x) : reads S V y ↔ y ≡ x [MOD S.lcm V] := by
  constructor
  · intro hy
    have h (i) (hi : i ∈ S) : y ≡ x [MOD V i] := Nat.ModEq.add_right_cancel' i
      ((hy i hi).modEq_zero_nat.trans (hx i hi).modEq_zero_nat.symm)
    rcases le_total y x with h₁|h₁
    · exact Nat.modEq_of_dvd' h₁ (lcm_dvd fun i hi => (h i hi).dvd')
    · exact (Nat.modEq_of_dvd' h₁ (lcm_dvd fun i hi => (h i hi).symm.dvd')).symm
  · intro hy i hi
    exact Nat.modEq_zero_iff_dvd.mp (((hy.of_dvd (dvd_lcm hi)).add_right i).trans
      (hx i hi).modEq_zero_nat)

theorem fixed (hf : ∀ i ∈ S, V i ≠ 0) (hr : regular S V) (hx : reads S V x)
    (hg : G ∣ S.lcm V) (j : ℕ) (hj : j ∈ S) :
    G.gcd (x + j) = G.gcd (V j) := by
  rw [← exact_read hf hr hx j hj, ← Nat.gcd_assoc, Nat.gcd_eq_left hg]

end Erdos677.StepDecode
