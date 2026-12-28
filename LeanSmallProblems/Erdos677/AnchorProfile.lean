module

public import LeanSmallProblems.Erdos677.AnchorDivision

/-!
# 两条曲线的逐行公共点数

给定若干行，在每行任选不同的公共点。余式列次数为 r，则选中多于 r 个
公共点的每一行都消去余式的首系数。允许另外指定网格外的公共点。
-/

@[expose] public section
namespace Erdos677.AnchorProfile
open Polynomial Finset AnchorDivision
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K] {F G R : K[X][Y]} {S : Finset K}
  {T : K → Finset K} {d k r : ℕ}

def vanishes (F : K[X][Y]) (S : Finset K) (T : K → Finset K) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T x, F.evalEval x y = 0

theorem roots_le {P : K[X]} (hp : P ≠ 0) (he : ∀ x ∈ S, P.eval x = 0) :
    S.card ≤ P.natDegree := by
  apply card_le_degree_of_subset_roots
  intro x hx
  exact (mem_roots hp).mpr (he x hx)

theorem per_row (hf : F.Monic) (he : vanishes F S T) (x : K) (hx : x ∈ S) :
    (T x).card ≤ F.natDegree := by
  obtain ⟨hm,hd⟩ := fiber_monic hf x
  rw [← hd]
  exact roots_le hm.ne_zero (fun y hy ↦ by rw [fiber_eval, he x hx y hy])

theorem erase (he : vanishes R S T) {x : K} (hx : x ∈ S)
    (hr : R.natDegree < (T x).card) : fiber R x = 0 := by
  by_contra h
  have h₁ : (T x).card ≤ (fiber R x).natDegree :=
    roots_le h (fun y hy ↦ by rw [fiber_eval, he x hx y hy])
  exact hr.not_ge (h₁.trans natDegree_map_le)

theorem profile (hb : bound k R) (hn : R ≠ 0) (he : vanishes R S T) :
    R.natDegree + #{x ∈ S | R.natDegree < (T x).card} ≤ k := by
  have hl : R.coeff R.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hn
  refine (Nat.add_le_add_left (roots_le hl ?_) _).trans (hb _ hl)
  intro x hx
  obtain ⟨hx,ht⟩ := mem_filter.mp hx
  rw [← coeff_fiber, erase he hx ht, coeff_zero]

theorem outside (hb : bound S.card R) (hn : R ≠ 0) (he : vanishes R S T)
    (hr : R.natDegree = 0) {u v : K} (hu : u ∉ S) (hv : R.evalEval u v = 0) :
    ∃ x ∈ S, (T x).card = 0 := by
  classical
  have hl : R.coeff 0 ≠ 0 := by
    rw [← hr, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have h₀ : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero hr
  by_contra! h
  have hs : (insert u S).card ≤ (R.coeff 0).natDegree := by
    apply roots_le hl
    intro x hx
    rcases mem_insert.mp hx with hxu|hxs
    · subst x
      rwa [h₀, evalEval_C] at hv
    rw [← coeff_fiber, erase he hxs (hr ▸ Nat.pos_of_ne_zero (h x hxs)), coeff_zero]
  rw [card_insert_of_notMem hu] at hs
  have := hb 0 hl
  omega

omit [Field K] in
theorem cost (ht : ∀ x ∈ S, (T x).card ≤ d) (r : ℕ) :
    (∑ x ∈ S, (T x).card) + #{x ∈ S | ¬r < (T x).card} * (d - r) ≤ S.card * d := by
  let L := S.filter (fun x ↦ ¬r < (T x).card)
  have hl : L.card * (d - r) ≤ ∑ x ∈ S, (d - (T x).card) := by
    calc
      _ = ∑ _x ∈ L, (d - r) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ L, (d - (T x).card) := Finset.sum_le_sum fun x hx ↦
        Nat.sub_le_sub_left (le_of_not_gt (mem_filter.mp hx).2) _
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  rw [sum_tsub_distrib S ht, sum_const, smul_eq_mul] at hl
  have ha := sum_le_card_nsmul S (fun x ↦ (T x).card) d ht
  rw [smul_eq_mul] at ha
  change _ + L.card * _ ≤ _
  omega

theorem lost (ht : ∀ x ∈ S, (T x).card ≤ d) (hb : bound S.card R)
    (hn : R ≠ 0) (he : vanishes R S T) :
    (∑ x ∈ S, (T x).card) + R.natDegree * (d - R.natDegree) ≤ S.card * d := by
  have h₀ := profile hb hn he
  have h₁ := card_filter_add_card_filter_not (s := S) (fun x ↦ R.natDegree < (T x).card)
  exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) (cost ht R.natDegree)

theorem gap (ht : ∀ x ∈ S, (T x).card ≤ d) (hb : bound S.card R)
    (hn : R ≠ 0) (he : vanishes R S T) (hr : R.natDegree < d)
    {u v : K} (hu : u ∉ S) (hv : R.evalEval u v = 0) :
    (∑ x ∈ S, (T x).card) + (d - 1) ≤ S.card * d := by
  by_cases hz : R.natDegree = 0
  · obtain ⟨x,hx,h₀⟩ := outside hb hn he hz hu hv
    have hp : 1 ≤ #{x ∈ S | ¬0 < (T x).card} :=
      card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, by omega⟩⟩
    have h₁ := cost ht 0
    have h₂ := Nat.mul_le_mul_right (d - 0) hp
    omega
  have h₁ : d - 1 ≤ R.natDegree * (d - R.natDegree) := by
    have hp : 1 ≤ R.natDegree := by omega
    have hq : 1 ≤ d - R.natDegree := by omega
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
    rw [hb,ha]
    have hh : d - 1 = 1 + a + b := by omega
    rw [hh]
    nlinarith
  exact (Nat.add_le_add_left h₁ _).trans (lost ht hb hn he)

end Erdos677.AnchorProfile
