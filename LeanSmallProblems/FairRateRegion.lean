module

public import LeanSmallProblems.FairBudgetTests

/-! Exact projections of the compensation certificate, including
independent parameter intervals and an unbounded supply of goods. -/
@[expose] public section
namespace FairMany
open Set

namespace Rate

variable {n m k e c b t : ℕ}

/-- The arithmetic test. Positivity of c is required in the application. -/
def Fits (n m k e c b t : ℕ) : Prop :=
  e ≤ k ∧ (c - 1) * t + max b 1 ≤ k ∧ m + t * e < n * (t + 1) + k

def Region (n m k e c b : ℕ) : Prop := ∃ t, Fits n m k e c b t

/-- Least depth that can satisfy the population inequality, provided
there is one. -/
def depth (n m k e : ℕ) :=
  if m < n + k then 0 else (m - (n + k)) / (n - e) + 1

lemma count (h : e ≤ n) : m + t * e < n * (t + 1) + k ↔ m < n + k + t * (n - e) := by
  have a : t * (n - e) + t * e = t * n := by rw [← Nat.mul_add,Nat.sub_add_cancel h]
  rw [Nat.mul_succ,Nat.mul_comm n t]
  omega

lemma supply_iff (ne : e < n) :
    m + t * e < n * (t + 1) + k ↔ depth n m k e ≤ t := by
  rw [count ne.le]
  unfold depth
  have d := Nat.div_lt_iff_lt_mul (show 0 < n - e by omega)
    (x := m - (n + k)) (y := t)
  split <;> omega

theorem region_iff :
    Region n m k e c b ↔ e ≤ k ∧ (m < n + k ∨ e < n) ∧
      (c - 1) * depth n m k e + max b 1 ≤ k := by
  by_cases ne : e < n
  · constructor
    · rintro ⟨t,h,a,z⟩
      have := Nat.mul_le_mul_left (c-1) ((supply_iff ne).mp z)
      exact ⟨h,.inr ne,by omega⟩
    exact fun ⟨h,_,a⟩ ↦ ⟨_,h,a,(supply_iff ne).mpr le_rfl⟩
  constructor
  · rintro ⟨t,h,a,z⟩
    have le := Nat.mul_le_mul_left t (le_of_not_gt ne)
    rw [Nat.mul_succ,Nat.mul_comm n t] at z
    have lt : m < n + k := by omega
    exact ⟨h,.inl lt,by rw [depth,ite_eq_left lt,Nat.mul_zero]; omega⟩
  rintro ⟨h,w,a⟩
  have lt := w.resolve_right ne
  rw [depth,ite_eq_left lt] at a
  exact ⟨0,h,a,by simpa⟩

theorem supply_range (hc : 1 < c) :
    Region n m k e c b ↔ e ≤ k ∧ max b 1 ≤ k ∧
      m < n + k + (k - max b 1) / (c - 1) * (n - e) := by
  rw [region_iff]
  by_cases ne : e < n
  · have q := Nat.le_div_iff_mul_le (show 0 < c-1 by omega)
      (x := depth n m k e) (y := k - max b 1)
    rw [Nat.mul_comm (depth n m k e)] at q
    rw [← count ne.le, supply_iff ne]
    omega
  rw [Nat.sub_eq_zero_of_le (le_of_not_gt ne),Nat.mul_zero,add_zero]
  unfold depth
  split
  · rw [Nat.mul_zero]; omega
  omega

/-- A single auxiliary depth works on the entire box. -/
theorem box {N M K E C B : ℕ} :
    Region N M K E C B ↔
    ∃ t, ∀ n m k e c b, N ≤ n → m ≤ M → K ≤ k → e ≤ E → c ≤ C → b ≤ B →
      Fits n m k e c b t := by
  constructor
  · rintro ⟨t,h,a,z⟩
    refine ⟨t,?_⟩
    intro n m k e c b hn hm hk he hc hb
    have := Nat.mul_le_mul_right t (Nat.sub_le_sub_right hc 1)
    have := Nat.mul_le_mul_left t he
    have := Nat.mul_le_mul_right (t+1) hn
    unfold Fits; omega
  exact fun ⟨t,h⟩ ↦ ⟨t,h _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl⟩

/-- n and m can vary independently, at a fixed common budget and
with fixed numerical test parameters, precisely in the following regime. -/
theorem all_supplies {N : ℕ} (hc : 0 < c) :
    (∀ n m, N ≤ n → Region n m k e c b) ↔
    e < N ∧ e ≤ k ∧ c = 1 ∧ max b 1 ≤ k := by
  constructor
  · intro all
    obtain ⟨h,s,a⟩ := region_iff.mp (all N (N+k) le_rfl)
    have one : c = 1 := by
      by_contra! g
      obtain ⟨_,_,bad⟩ := (supply_range (show 1 < c by omega)).mp
        (all N (N + k + (k - max b 1) / (c - 1) * (N - e)) le_rfl)
      exact (lt_irrefl _ bad)
    exact ⟨by omega,h,one,by omega⟩
  rintro ⟨l,h,rfl,a⟩ n m hn
  exact region_iff.mpr ⟨h,.inr (l.trans_le hn),by simpa using a⟩

end Rate

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G] [Nonempty I]
  {u : I → Set G → R} {H : Set G} {c b k : ℕ}

theorem Rate.Region.solve
    (h : Rate.Region (Nat.card I) (Nat.card G) k H.ncard c b)
    (hu : ∀ i, StrictMono (u i)) (hc : 0 < c) (test : Substitutes u H c b) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  obtain ⟨_,size,cap,m⟩ := h
  exact population_rate hu size hc test cap m

theorem population_supply (hu : ∀ i, StrictMono (u i)) (hc : 1 < c)
    (test : Substitutes u H c b) (he : H.ncard ≤ k) (hb : max b 1 ≤ k)
    (m : Nat.card G < Nat.card I + k + (k - max b 1) / (c - 1) * (Nat.card I - H.ncard)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y :=
  ((Rate.supply_range hc).mpr ⟨he,hb,m⟩).solve hu (by omega) test

end FairMany
