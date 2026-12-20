module

public import LeanSmallProblems.FairSurplus
public import LeanSmallProblems.FairPadding
import Mathlib.Tactic.Linarith

/-! The population can vary together with the supply and deletion
budget. A single population controls the entire product test. -/
@[expose] public section
namespace FairMany

/-- The product certificate, without an auxiliary surplus variable. -/
def RimRange (n m k : ℕ) : Prop :=
  m ≤ n + 2 * k ∧ ∀ x b : ℕ, x < n → n + k + x + b ≤ m + 1 → x * b ≤ k + 2

def criticalPop (lo hi m k : ℕ) :=
  max lo (min hi ((m - k + 2) / 4 + 1))

variable {n m k lo hi M K : ℕ}

theorem RimRange.closed (hn : 0 < n) :
    RimRange n m k ↔ m ≤ n + 2 * k ∧
      peak n (m - (n + k)) * (m - (n + k) + 1 - peak n (m - (n + k))) ≤ k + 2 := by
  let d := m - (n + k)
  let p := peak n d
  have le : p ≤ n - 1 := min_le_left _ _
  have half : p ≤ (d + 1) / 2 := min_le_right _ _
  change _ ↔ _ ∧ p * (d + 1 - p) ≤ k + 2
  constructor
  · rintro ⟨size,h⟩
    refine ⟨size,?_⟩
    by_cases z : m < n + k
    · have : p = 0 := by unfold d at half; omega
      rw [this,zero_mul]; omega
    apply h _ _ (by omega)
    unfold d; omega
  rintro ⟨size,h⟩
  refine ⟨size,fun x b nx cost ↦ ?_⟩
  by_cases two : 2 ≤ b
  · have test := (product_peak (n := n) (d := d) (by omega : 0 < k + 2)).mpr h
    have := test (x+1) b nx two (by unfold d; omega)
    rw [Nat.succ_mul] at this; omega
  have : x * b ≤ x * 1 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_one] at this
  omega

theorem RimRange.solve {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
    {u : I → Set G → R} (h : RimRange (Nat.card I) (Nat.card G) k)
    (hu : ∀ i, StrictMono (u i)) (hk : 0 < k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨a,p⟩ := (RimRange.closed Nat.card_pos).mp h
  exact peak_surplus hu hk (by omega) p (by omega)

private lemma parabola {D r x b : ℕ} (cap : 2 * x + b ≤ D)
    (side : (x ≤ r ∧ 2 * (x + r) ≤ D) ∨ (r ≤ x ∧ D ≤ 2 * (x + r))) :
    x * b ≤ r * (D - 2 * r) := by
  have c := Nat.mul_le_mul_left x cap
  have e := Nat.mul_le_mul_left r (show D ≤ D - 2 * r + 2 * r by omega)
  rcases side with ⟨l,h⟩|⟨l,h⟩
  · have a := Nat.mul_le_mul_left (r - x) h
    have b := congrArg (fun z ↦ z * D) (Nat.sub_add_cancel l)
    have f := congrArg (fun z ↦ z * (x + r)) (Nat.sub_add_cancel l)
    linarith
  have a := Nat.mul_le_mul_left (x - r) h
  have b := congrArg (fun z ↦ z * D) (Nat.sub_add_cancel l)
  have f := congrArg (fun z ↦ z * (x + r)) (Nat.sub_add_cancel l)
  linarith

/-- Exact for the certificate. The maximizing population need not
be either endpoint. Both m and k are allowed to vary independently. -/
theorem rim_box (pos : 0 < lo) (range : lo ≤ hi) :
    (∀ n m k, lo ≤ n → n ≤ hi → m ≤ M → K ≤ k → RimRange n m k) ↔
    M ≤ lo + 2 * K ∧ RimRange (criticalPop lo hi M K) M K := by
  let r := criticalPop lo hi M K - 1
  have spec : r + 1 = criticalPop lo hi M K := by unfold r criticalPop; omega
  constructor
  · intro all
    exact ⟨(all lo M K le_rfl range le_rfl le_rfl).1,
      all _ _ _ (by unfold criticalPop; omega) (by unfold criticalPop; omega) le_rfl le_rfl⟩
  rintro ⟨size,test⟩ n m k l h a z
  rw [← spec] at test
  refine ⟨by omega,fun x b nx cost ↦ ?_⟩
  by_cases easy : x ≤ r ∧ r + 1 ≤ n
  · exact (test.2 x b (by omega) (by omega)).trans (by omega)
  have cap : 2 * x + b ≤ M - K := by omega
  have side : (x ≤ r ∧ 2 * (x + r) ≤ M - K) ∨ (r ≤ x ∧ M - K ≤ 2 * (x + r)) := by
    unfold criticalPop at spec
    omega
  apply (parabola cap side).trans
  by_cases small : M - K ≤ 2 * r
  · rw [Nat.sub_eq_zero_of_le small,Nat.mul_zero]; omega
  exact (test.2 r _ (by omega) (by omega)).trans (by omega)

theorem rim_tail (pos : 0 < lo) :
    (∀ n m k, lo ≤ n → m ≤ M → K ≤ k → RimRange n m k) ↔
      M ≤ lo + 2 * K ∧ RimRange (max lo ((M - K + 2) / 4 + 1)) M K := by
  constructor
  · intro h
    exact ⟨(h lo M K le_rfl le_rfl le_rfl).1,h _ M K (le_max_left _ _) le_rfl le_rfl⟩
  intro test n m k l a b
  let hi := max n ((M - K + 2) / 4 + 1)
  apply (rim_box (M := M) (K := K) pos (show lo ≤ hi by unfold hi; omega)).mpr _
    n m k l (le_max_left _ _) a b
  simpa only [criticalPop,hi,min_eq_right (le_max_right _ _)] using test

/-- Below three agents the separate two-person theorem covers the
missing cases. For n ≥ 3 this is the exact combined product test. -/
theorem rim_small_start (hk : 0 < K) (hl : 1 ≤ lo) (hs : lo ≤ 3) :
    (∀ n m k, lo ≤ n → m ≤ M → K ≤ k → RimRange n m k) ↔
      M ≤ lo + 2 * K ∧ (M - K)^2 ≤ 8 * K + 23 := by
  constructor
  · intro all
    have cap := (all lo M K le_rfl le_rfl le_rfl).1
    refine ⟨cap,?_⟩
    by_cases small : M - K ≤ 5
    · have := Nat.pow_le_pow_left small 2; omega
    -- The unrestricted quadratic maximum is attained with x ≥ 2.
    let x := (M - K + 2) / 4
    have h := all (x+1) M K (by unfold x; omega) le_rfl le_rfl
    have p := h.2 x (M - K - 2 * x) (by omega) (by unfold x; omega)
    have eq : M - K - 2 * x + 2 * x = M - K := by unfold x; omega
    have b : 4 * x ≤ M - K + 2 := by unfold x; omega
    have c : M - K ≤ 4 * x + 2 := by unfold x; omega
    zify at b c p eq ⊢
    nlinarith
  rintro ⟨limit,bound⟩ n m k hn hm hk
  refine ⟨by omega,fun x b nx cost ↦ ?_⟩
  have cap : 2 * x + b ≤ M - K := by omega
  have sq := (Nat.pow_le_pow_left cap 2).trans bound
  zify at sq hk ⊢
  nlinarith [sq_nonneg (2 * (x : ℤ) - b)]

/-- The least positive budget certified for all populations by the
product test from three onwards, with the other cases filled separately. -/
def populationBudget (m : ℕ) :=
  max 1 (max ((m - 2) / 2) (m + 4 - Nat.sqrt (8 * m + 39)))

theorem populationBudget_iff :
    populationBudget M ≤ K ↔
      0 < K ∧ ∀ n m k, 3 ≤ n → m ≤ M → K ≤ k → RimRange n m k := by
  unfold populationBudget
  by_cases hk : 0 < K
  · rw [rim_small_start hk (by decide : 1 ≤ 3) le_rfl]
    have sq : M + 4 - K ≤ Nat.sqrt (8 * M + 39) ↔ (M - K)^2 ≤ 8 * K + 23 := by
      rw [Nat.le_sqrt]
      by_cases e : K ≤ M
      · have a : M + 4 - K = M - K + 4 := by omega
        rw [a]
        have b : M = M - K + K := by omega
        constructor <;> intro h <;> nlinarith
      have a := Nat.mul_self_le_mul_self (show M + 4 - K ≤ 4 by omega)
      rw [Nat.sub_eq_zero_of_le (show M ≤ K by omega),zero_pow (by decide : 2 ≠ 0)]
      omega
    omega
  omega

open Set
variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R}

theorem at_most_two (hu : ∀ i, StrictMono (u i)) (hn : Nat.card I ≤ 2)
    (hk : 0 < k) (m : Nat.card G ≤ 4 * k + 3) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases few : Nat.card G ≤ k
  · obtain ⟨Y,a,b,p,e⟩ := extra_goods hk (by omega : Nat.card G ≤ Nat.card I + k + 1) hu
    exact ⟨Y,⟨a,b⟩,p,e⟩
  by_cases one : Nat.card I = 1
  · have : Subsingleton I := (Nat.card_eq_one_iff_unique.mp one).1
    obtain ⟨X,hx,ha,hp,_⟩ := extend hu (Z := fun _ ↦ ∅) (by simp [Feasible])
    refine ⟨X,⟨hx,ha⟩,hp,fun j ↦ ⟨∅,empty_subset _,by simp,fun l ↦ ?_⟩⟩
    rw [sdiff_empty,Subsingleton.elim j l]
  have pos := Nat.card_pos (α := I)
  obtain ⟨i,j,ne,eq⟩ := ncard_eq_two.mp
    (show (univ : Set I).ncard = 2 by rw [ncard_univ]; omega)
  have none (l : I) (a : l ≠ i) (b : l ≠ j) : False := by
    have h := mem_univ l
    rw [eq] at h
    simp [a,b] at h
  obtain ⟨Y,f,a,p,e⟩ := retained_bundles (P := univ) (Z := fun _ ↦ ∅) ne hk
    (by rw [ncard_univ]; omega) (by rwa [ncard_univ]) hu (by simp [Feasible])
    (by simp) (fun l a b ↦ (none l a b).elim) (fun l a b ↦ (none l a b).elim)
    (fun l a b ↦ (none l a b).elim)
  exact ⟨Y,⟨f,a⟩,p,e⟩

theorem uniform_population (hu : ∀ i, StrictMono (u i))
    (budget : populationBudget (Nat.card G) ≤ k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨hk,all⟩ := populationBudget_iff.mp budget
  by_cases n : Nat.card I ≤ 2
  · have := (rim_small_start hk (lo := 3) (by omega) le_rfl).mp all
    exact at_most_two hu n hk (by omega)
  exact (all _ _ _ (by omega : 3 ≤ Nat.card I) le_rfl le_rfl).solve hu hk

end FairMany
