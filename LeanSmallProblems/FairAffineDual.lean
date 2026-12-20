module

public import LeanSmallProblems.FairAffinePlane
import Mathlib.Tactic.Linarith

/-! Two coordinate sections of the original universal EFk + PO region.
The same support construction handles both coordinates. A contact at
a finite market excludes equality, even when the infimum is rational. -/
@[expose] public section
namespace FairMany.Affine
open Set

variable {a c : ℝ} {n k : ℕ}

theorem fair_iff : fair a c ↔
    ∀ n k : ℕ, 2 ≤ n → 0 < k → a * n + c * k < (firstBad n k : ℝ) := by
  constructor
  · intro p n k hn hk
    exact lt_of_not_ge fun h ↦ firstBad_fails hn (p n _ k (by omega) hk h)
  intro h n m k hn hk b
  by_cases ne : 2 ≤ n
  · exact (universal_iff_lt ne).mpr (Nat.cast_lt.mp (b.trans_lt (h n k ne hk)))
  rw [show n = 1 by omega]
  exact universal_one

/-- Every market is a strict half-plane, including at the first
failure when an + ck is already integral. -/
theorem mix {x y t : ℝ} (p : fair a c) (q : fair x y) (lo : 0 ≤ t) (hi : t ≤ 1) :
    fair (t * a + (1 - t) * x) (t * c + (1 - t) * y) := by
  rw [fair_iff] at *
  intro n k hn hk
  have l := p n k hn hk
  have r := q n k hn hk
  rcases lo.eq_or_lt with h | h
  · subst t; simpa using r
  linarith [mul_lt_mul_of_pos_left l h,mul_le_mul_of_nonneg_left r.le (sub_nonneg.mpr hi)]

def num (n _k : ℕ) := n
def bud (_n k : ℕ) := k

/-- x is held fixed and y gets the variable coefficient. -/
def prices (x y : ℕ → ℕ → ℕ) (b : ℝ) : Set ℝ :=
  {v | ∃ n k, 2 ≤ n ∧ 0 < k ∧ v = ((firstBad n k : ℝ) - b * x n k) / y n k}

noncomputable def budgetLimit (a : ℝ) := sInf (prices num bud a)
noncomputable def peopleLimit (c : ℝ) := sInf (prices bud num c)

def sectionAt (s : Set ℝ) := {z : ℝ | z < sInf s ∨ (z = sInf s ∧ z ∉ s)}

lemma section_iff {s : Set ℝ} (e : s.Nonempty) (b : BddBelow s) {z : ℝ} :
    z ∈ sectionAt s ↔ ∀ p ∈ s, z < p := by
  constructor
  · rintro (lt | ⟨eq,miss⟩) p hp
    · exact lt.trans_le (csInf_le b hp)
    exact lt_of_le_of_ne (eq.le.trans (csInf_le b hp)) (fun h ↦ miss (h.symm ▸ hp))
  intro h
  rcases (le_csInf e fun p hp ↦ (h p hp).le).eq_or_lt with eq | l
  · exact .inr ⟨eq,fun a ↦ (h z a).false⟩
  exact .inl l

lemma inhabited_prices (x y : ℕ → ℕ → ℕ) (b : ℝ) : (prices x y b).Nonempty :=
  ⟨_,2,1,le_rfl,by omega,rfl⟩

lemma dual {x y : ℕ → ℕ → ℕ} {b z : ℝ}
    (hy : ∀ n k, 2 ≤ n → 0 < k → 0 < y n k) (hz : 0 ≤ z) :
    (∀ n k, 2 ≤ n → 0 < k → b * x n k + z * y n k < (firstBad n k : ℝ)) ↔
    (∀ n k, 2 ≤ n → 0 < k → b * x n k < (firstBad n k : ℝ)) ∧
      z ∈ sectionAt (prices x y b) := by
  have step (h : ∀ n k, 2 ≤ n → 0 < k → b * x n k < (firstBad n k : ℝ)) :
      z ∈ sectionAt (prices x y b) ↔
      ∀ n k, 2 ≤ n → 0 < k → b * x n k + z * y n k < (firstBad n k : ℝ) := by
    have bd : BddBelow (prices x y b) := by
      refine ⟨0,?_⟩
      rintro _ ⟨n,k,hn,hk,rfl⟩
      exact div_nonneg (sub_nonneg.mpr (h n k hn hk).le) (Nat.cast_nonneg _)
    rw [section_iff (inhabited_prices _ _ _) bd]
    constructor
    · intro s n k hn hk
      have w := s _ ⟨n,k,hn,hk,rfl⟩
      rw [lt_div_iff₀ (by exact_mod_cast hy n k hn hk : (0 : ℝ) < y n k)] at w
      linarith
    intro p
    rintro _ ⟨n,k,hn,hk,rfl⟩
    rw [lt_div_iff₀ (by exact_mod_cast hy n k hn hk : (0 : ℝ) < y n k)]
    linarith [p n k hn hk]
  refine ⟨fun p ↦ ?_,fun h ↦ (step h.1).mp h.2⟩
  have h (n k) (hn : 2 ≤ n) (hk : 0 < k) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hz (Nat.cast_nonneg (y n k))))
      (p n k hn hk)
  exact ⟨h,(step h).mpr p⟩

theorem budget_section (hc : 0 ≤ c) :
    fair a c ↔ fair a 0 ∧ c ∈ sectionAt (prices num bud a) := by
  rw [fair_iff,fair_iff]
  simpa only [num,bud,zero_mul,add_zero] using
    (dual (x := num) (y := bud) (b := a) (fun _ _ _ h ↦ h) hc)

theorem people_section (ha : 0 ≤ a) :
    fair a c ↔ fair 0 c ∧ a ∈ sectionAt (prices bud num c) := by
  rw [fair_iff,fair_iff]
  simpa only [num,bud,zero_mul,zero_add,add_zero,add_comm] using
    (dual (x := bud) (y := num) (b := c) (fun _ _ h _ ↦ lt_of_lt_of_le (by decide) h) ha)

theorem axis : fair a 0 ↔ a ≤ density 1 ∧
    ∀ n : ℕ, 2 ≤ n → a * n ≠ (firstBad n 1 : ℝ) := by
  rw [fair_iff]
  simp only [zero_mul,add_zero]
  constructor
  · intro h
    refine ⟨density_iff.mpr ?_,fun n b ↦ (h n 1 b (by omega)).ne⟩
    intro n hn m w
    exact (universal_iff_lt hn).mpr (Nat.cast_lt.mp (w.trans (h n 1 hn (by omega))))
  rintro ⟨p,b⟩ n k hn hk
  have v := (le_div_iff₀ (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)).mp
    (p.trans (density_le hn))
  exact (lt_of_le_of_ne v (b n hn)).trans_le (Nat.cast_le.mpr (firstBad_mono hn hk))

theorem outer (hc : 0 ≤ c) (p : fair a c) :
    a ≤ density 1 ∧ a ≤ 2 ∧ c ≤ 4 ∧ (a < 2 ∨ c < 4) := by
  have ax := (axis.mp ((budget_section hc).mp p).1).1
  have up : a ≤ 2 := ax.trans (by simpa using density_clone (k := 1) le_rfl)
  have top (k : ℕ) (hk : 0 < k) := fair_iff.mp p 2 k le_rfl hk
  have e (k : ℕ) (hk : 0 < k) : (c - 4) * k < 4 - 2 * a := by
    have h := top k hk
    rw [firstBad_two hk] at h
    push_cast at h
    linarith
  have h := per_unit e
  have w := e 1 (by omega)
  norm_num at w
  exact ⟨ax,up,by linarith,by grind⟩

end FairMany.Affine
