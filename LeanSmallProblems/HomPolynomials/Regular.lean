module
public import LeanSmallProblems.HomPolynomials.Incidence
public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! # A full-rank regular obstruction at exactly half the volume
The two permutations in the multiplicity matrix have different weights.
This retains the conjugacy class and makes the determinant odd. -/
@[expose] public section
noncomputable section
namespace HomRegular
open Finset HomIncidence HomIncidence.Graph Equiv Equiv.Perm
variable {p q : ℕ}

def edge (σ : Perm (Fin p)) (i j : Fin p) : ℕ :=
  2 + (if i = j then 1 else 0) + (if σ i = j then 2 else 0)

abbrev model (σ : Perm (Fin p)) : Graph where
  l := p
  r := p
  A := edge σ
  left i := ⟨i,by unfold edge; omega⟩
  right j := ⟨j,by unfold edge; omega⟩

theorem positive (σ : Perm (Fin p)) (i j : Fin p) : 2 ≤ (model σ).A i j := by
  change 2 ≤ edge σ i j
  unfold edge
  omega

theorem regular (σ : Perm (Fin p)) (i : Fin p) :
    (∑ j, edge σ i j) = 2 * p + 3 ∧ (∑ j, edge σ j i) = 2 * p + 3 := by
  constructor
  · simp [edge,sum_add_distrib]; omega
  · simp [edge,sum_add_distrib,← Equiv.eq_symm_apply]; omega

theorem rank (σ : Perm (Fin p)) : rho (model σ) = p := by
  let M : Matrix (Fin p) (Fin p) ℤ := Matrix.of fun i j => (edge σ i j : ℤ)
  have h : (Int.castRingHom (ZMod 2)).mapMatrix M = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Int.coe_castRingHom, Matrix.map_apply, M,
      Matrix.of_apply, edge, Matrix.one_apply]
    split_ifs <;> decide
  have nz : M.det ≠ 0 := by
    intro bad
    have eq := (Int.castRingHom (ZMod 2)).map_det M
    rw [h,bad,map_zero,Matrix.det_one] at eq
    exact zero_ne_one eq
  have u : ((Int.castRingHom ℚ).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    simpa using nz
  have v := Matrix.rank_of_det_ne_zero u
  have e : (Int.castRingHom ℚ).mapMatrix M =
      Matrix.of fun i j => (edge σ i j : ℚ) := by ext; simp [M]
  rw [e,Fintype.card_fin] at v
  exact v

theorem orbit {σ τ : Perm (Fin p)} :
    (model σ).Same (model τ) ↔ σ.partition = τ.partition := by
  rw [← partition_eq_of_isConj, isConj_iff]
  constructor
  · rintro ⟨f,g,h⟩
    change ∀ i j : Fin p, edge σ i j = edge τ (f i) (g j) at h
    have fg : f = g := by
      ext i
      have e := h i i
      unfold edge at e
      split_ifs at e <;> omega
    subst g
    change Perm (Fin p) at f
    refine ⟨f,?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Equiv.ext; intro i
    have e := h i (σ i)
    simp only [edge,ite_true] at e
    change f (σ i) = τ (f i)
    split_ifs at e <;> first | exact Eq.symm (by assumption) | omega
  · rintro ⟨f,h⟩
    rw [mul_inv_eq_iff_eq_mul] at h
    refine ⟨f,f,?_⟩
    intro i j
    change Fin p at i j
    change edge σ i j = edge τ (f i) (f j)
    have h' : f (σ i) = τ (f i) := DFunLike.congr_fun h i
    simp [edge,← h',f.injective.eq_iff]

theorem allParts (a : Nat.Partition (Fintype.card (Fin p))) :
    ∃ σ : Perm (Fin p), σ.partition = a := by
  let s := a.parts.filter fun j => 2 ≤ j
  let u := a.parts.filter fun j => ¬2 ≤ j
  have split : s + u = a.parts := Multiset.filter_add_not _ _
  have ht : s.sum + u.sum = Fintype.card (Fin p) := by
    rw [← Multiset.sum_add,split,a.parts_sum]
  have ones : u = Multiset.replicate u.card 1 := by
    apply Multiset.eq_replicate_of_mem
    intro j hj
    obtain ⟨mem,small⟩ := Multiset.mem_filter.mp hj
    have := a.parts_pos mem
    omega
  have sum1 : u.sum = u.card := by
    calc
      _ = (Multiset.replicate u.card 1).sum := congrArg Multiset.sum ones
      _ = _ := by simp
  obtain ⟨σ,hσ⟩ := (exists_with_cycleType_iff (Fin p) (m := s)).mpr
    ⟨by omega,fun _ h => (Multiset.mem_filter.mp h).2⟩
  have size : u.card = Fintype.card (Fin p) - σ.support.card := by
    rw [← sum_cycleType,hσ]
    omega
  refine ⟨σ,Nat.Partition.ext_iff.mpr ?_⟩
  rw [parts_partition,hσ,← size,← ones,split]

abbrev Colours (p q : ℕ) := (Fin p → Fin q) × (Fin p → Fin q)

theorem hide (σ τ : Perm (Fin p)) (c : Colours p q) (same : ∀ i, c.1 (τ i) = c.1 i) :
    (model (σ * τ)).table c = (model σ).table c := by
  funext x y
  change (∑ i with c.1 i = x, ∑ j with c.2 j = y, edge (σ * τ) i j) =
    ∑ i with c.1 i = x, ∑ j with c.2 j = y, edge σ i j
  simp only [edge,Perm.mul_apply,sum_add_distrib]
  congr 1
  simp only [sum_filter]
  exact Fintype.sum_equiv τ _ _ fun i => by rw [same]; rfl

def sg (σ : Perm (Fin p)) : ℚ := ((Perm.sign σ : ℤ) : ℚ)

theorem cancel (hq : q < p) : Vanishes (model (p:=p)) sg q := by
  classical
  intro b
  have form (σ : Perm (Fin p)) : ((model σ).coeff b : ℚ) =
      ∑ c : Colours p q, if (model σ).table c = b then (1:ℚ) else 0 := by
    rw [← Finset.sum_filter]
    simp [coeff]
  simp_rw [form,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun c _ => ?_
  obtain ⟨x,y,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt c.1 (by simpa using hq)
  have same (i) : c.1 (swap x y i) = c.1 i := by
    rw [swap_apply_def]
    split_ifs <;> simp_all only
  let f := fun σ : Perm (Fin p) => sg σ * (if (model σ).table c = b then (1:ℚ) else 0)
  have u : (∑ σ, f σ) = ∑ σ, -(f σ) := by
    refine Fintype.sum_equiv (Equiv.mulRight (swap x y)) _ _ fun σ => ?_
    change f σ = -f (σ * swap x y)
    simp [f,hide σ _ c same,sg,Perm.sign_swap ne]
    split <;> simp
  rw [sum_neg_distrib] at u
  change (∑ σ, f σ) = 0
  linarith

theorem sharp (p : ℕ) : (∀ q < p, Vanishes (model (p:=p)) sg q) ∧
    ¬ Vanishes (model (p:=p)) sg p := by
  refine ⟨fun _ h => cancel h,?_⟩
  intro h
  let e : Perm (Fin p) := 1
  let c : Colours p p := (id,id)
  specialize h ((model e).table c)
  rw [sum_eq_single e] at h
  · have nz := (appears (G := model e) c).ne'
    exact (mul_ne_zero (by simp [e,sg]) (Nat.cast_ne_zero.mpr nz)) h
  · intro σ _ ne
    suffices (model σ).coeff ((model e).table c) = 0 by simp [this]
    by_contra bad
    obtain ⟨t,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    rcases collision (G := model e) (F := model σ) (p := c) (t := t)
      Function.injective_id Function.injective_id (mem_filter.mp ht).2.symm with a|a
    · have r := orbit.mp a
      rw [← partition_eq_of_isConj,isConj_iff] at r
      obtain ⟨f,hf⟩ := r
      exact ne (by simpa [e] using hf.symm)
    · exact lt_irrefl (p+p) a.2.2
  · simp

theorem equalCoeff {σ τ : Perm (Fin p)} (h : σ.partition = τ.partition) (b : Table q) :
    (model σ).coeff b = (model τ).coeff b := by
  obtain ⟨f,g,e⟩ := orbit.mpr h
  change Perm (Fin p) at f g
  let a := f.arrowCongr (Equiv.refl (Fin q))
  let d := g.arrowCongr (Equiv.refl (Fin q))
  change ∀ i j : Fin p, edge σ i j = edge τ (f i) (g j) at e
  have he (c : Colours p q) : (model σ).table c =
      (model τ).table (a c.1,d c.2) := by
    funext x y
    simp only [table,sum_filter]
    refine Fintype.sum_equiv f _ _ fun i => ?_
    simp only [a,arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply,refl_apply]
    split
    · refine Fintype.sum_equiv g _ _ fun j => ?_
      simp only [d,arrowCongr_apply,Function.comp_apply,Equiv.symm_apply_apply,refl_apply,e]
    · rfl
  unfold coeff
  simp only [Finset.card_filter]
  refine Fintype.sum_equiv (a.prodCongr d) _ _ fun c => ?_
  rw [he]
  rfl

abbrev Part (p : ℕ) := Nat.Partition (Fintype.card (Fin p))

def pick (a : Part p) := (allParts (p:=p) a).choose

def weight (a : Part p) : ℚ :=
  ((univ.filter fun σ : Perm (Fin p) => σ.partition = a).card : ℚ) * sg (pick a)

theorem weight_ne (a : Part p) : weight a ≠ 0 := by
  have h := (allParts (p:=p) a).choose_spec
  apply mul_ne_zero
  · exact Nat.cast_ne_zero.mpr (card_pos.mpr ⟨pick a,mem_filter.mpr ⟨mem_univ _,h⟩⟩).ne'
  · exact Int.cast_ne_zero.mpr (Units.ne_zero _)

theorem group (p q : ℕ) :
    Vanishes (fun a : Part p => model (pick a)) weight q ↔
    Vanishes (model (p:=p)) sg q := by
  unfold Vanishes
  apply forall_congr'
  intro b
  rw [← sum_fiberwise univ (fun σ : Perm (Fin p) => σ.partition)]
  suffices (∑ a : Part p, weight a * ((model (pick a)).coeff b : ℚ)) =
      ∑ a : Part p, ∑ σ : Perm (Fin p) with σ.partition = a, sg σ * ((model σ).coeff b : ℚ) by
    rw [this]
  refine sum_congr rfl fun a _ => ?_
  unfold weight
  rw [mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun σ hs => ?_
  have h : (pick a).partition = σ.partition :=
    (allParts (p:=p) a).choose_spec.trans (mem_filter.mp hs).2.symm
  rw [equalCoeff h]
  rw [← partition_eq_of_isConj,isConj_iff] at h
  obtain ⟨f,rfl⟩ := h
  have eq : sign (f * pick a * f⁻¹) = sign (pick a) := by
    rw [map_mul,map_mul,map_inv,mul_comm (sign f),mul_assoc,mul_inv_cancel,mul_one]
  unfold sg
  rw [eq]

theorem support (p : ℕ) :
    (∀ a b : Part p, (model (pick a)).Same (model (pick b)) → b = a) ∧
    (∀ a : Part p, weight a ≠ 0) ∧
    (∀ q < p, Vanishes (fun a : Part p => model (pick a)) weight q) ∧
    ¬ Vanishes (fun a : Part p => model (pick a)) weight p := by
  refine ⟨?_,weight_ne,fun q h => (group p q).mpr (cancel h),mt (group p p).mp (sharp p).2⟩
  intro a b h
  exact (allParts (p:=p) b).choose_spec.symm.trans
    ((orbit.mp h).symm.trans (allParts (p:=p) a).choose_spec)

end HomRegular
