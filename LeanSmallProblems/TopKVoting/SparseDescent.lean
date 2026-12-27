module

public import LeanSmallProblems.TopKVoting.SparseLeader

/-! # An extremal obstruction must be covered by leading high-degree names

We allow voter weights and demands to decrease together, with the original
supports and predecessor relation fixed. This keeps the weak inequalities
closed, including when some demands become zero.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseDescent
open SparseGreedy SparseRegions SparseEdges SparseDegree SparseLeader SparseHigh

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

def penalty (h W : ℝ) := (W - 2*h)^2 + (max (W - 3*h) 0)^2

def slope (h W : ℝ) := W - 2*h + max (W - 3*h) 0

lemma gain {W t : ℝ} (ht : 0 ≤ t) :
    2*slope h W*t - 2*t^2 ≤ penalty h W - penalty h (W-t) := by
  have hm : max (W-t-3*h) 0 ^ 2 ≤ (max (W-3*h) 0-t)^2 := by
    rcases le_total (W-t-3*h) 0 with he|he
    · rw [max_eq_right he]
      simpa using sq_nonneg (max (W-3*h) 0-t)
    rw [max_eq_left he,max_eq_left (by linarith : 0 ≤ W-3*h)]
    exact le_of_eq (congrArg (fun r : ℝ => r^2) (by ring))
  unfold penalty slope
  linarith only [hm]

def Score (S : A → Finset V) (h ε : ℝ) (z : (V → ℝ) × (A → ℝ)) :=
  2 * edges S z.2 - penalty h (∑ i, z.1 i) - ε * ((∑ i, z.1 i) - 2*h)

def domain (S : A → Finset V) (P : A → Finset A) (w : V → ℝ) (x : A → ℝ) (h : ℝ) :
    Set ((V → ℝ) × (A → ℝ)) :=
  Set.Icc 0 (w,x) ∩ {z | 2*h ≤ ∑ i, z.1 i} ∩ {z | Fits S P z.1 h z.2}

lemma maximum (S : A → Finset V) (P : A → Finset A) (h ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a) (hf : Fits S P w h x)
    (hl : 2 * h ≤ ∑ i, w i) :
    ∃ z ∈ domain S P w x h, IsMaxOn (Score S h ε) (domain S P w x h) z := by
  classical
  have hn : (w,x) ∈ domain S P w x h := ⟨⟨⟨⟨hw,hx⟩,le_rfl⟩,hl⟩,hf⟩
  have hc : IsCompact (domain S P w x h) := by
    refine (isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).inter_right ?_
    unfold Fits
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun a => ?_
    simp_rw [imp_iff_not_or,not_lt]
    change IsClosed ({z : (V → ℝ) × (A → ℝ) | z.2 a ≤ 0} ∪
      {z | h + (∑ b ∈ P a, z.2 b) ≤ ∑ i ∈ S a, z.1 i})
    refine IsClosed.union ?_ ?_
    · exact isClosed_le (by fun_prop) continuous_const
    exact isClosed_le (by fun_prop) (by fun_prop)
  have ht : Continuous (Score S h ε) := by
    unfold Score edges away penalty
    simp only [← sum_filter]
    fun_prop
  exact hc.exists_isMaxOn ⟨(w,x),hn⟩ ht.continuousOn

def Covered (S : A → Finset V) (P : A → Finset A) (w : V → ℝ) (x : A → ℝ) (h : ℝ) :=
  ∀ i, 0 < w i → ∃ a, Leads S P x i a ∧ slope h (∑ j, w j) < 2 * away S x a

theorem optimal (hk : History S P k) {v : V → ℝ} {y : A → ℝ} {ε : ℝ}
    (hp : 0 < ε) (hz : (v, y) ∈ domain S P w x h)
    (hm : IsMaxOn (Score S h ε) (domain S P w x h) (v, y))
    (hl : 2 * h < ∑ i, v i) :
    Covered S P v y h := by
  intro i hi
  by_contra! hn
  let W := ∑ i, v i
  have hd : 0 < W - 2*h := sub_pos.mpr hl
  have hc : 0 ≤ slope h W := add_nonneg hd.le (le_max_right _ _)
  obtain ⟨v',y',t,hv,hx,hf,ht,ht',he,hq⟩ := step hk hz.1.1.1.1 hz.1.1.1.2 hz.2 hi
    (lt_min hd (show 0 < ε/4 by positivity)) (slope h W) hc hn
  have he' : (∑ j, v' j) = W - t := eq_sub_of_add_eq he
  have h₁ : t ≤ W - 2*h := ht'.trans (min_le_left _ _)
  have h₂ : t ≤ ε/4 := ht'.trans (min_le_right _ _)
  have hz' : (v',y') ∈ domain S P w x h := by
    refine ⟨⟨⟨⟨fun j => (hv j).1,fun a => (hx a).1⟩,
      le_trans (b:=(v, y)) ⟨fun j => (hv j).2,fun a => (hx a).2⟩ hz.1.1.2⟩,?_⟩,hf⟩
    change 2*h ≤ ∑ j, v' j
    linarith only [he',h₁]
  have hle := hm hz'
  change 2 * edges S y' - penalty h (∑ j, v' j) - ε * ((∑ j, v' j) - 2*h) ≤
    2 * edges S y - penalty h W - ε * (W - 2*h) at hle
  rw [he'] at hle
  linarith only [hle,gain (h:=h) (W:=W) ht.le,hq,mul_le_mul_of_nonneg_right h₂ ht.le,
    mul_pos hp ht]

theorem reduce (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hl : 2 * h ≤ ∑ i, w i)
    (bad : penalty h (∑ i, w i) < 2 * edges S x) :
    ∃ (v : V → ℝ) (y : A → ℝ), (∀ i, 0 ≤ v i ∧ v i ≤ w i) ∧
      (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧ Fits S P v h y ∧ 2*h < (∑ i, v i) ∧
      penalty h (∑ i, v i) < 2 * edges S y ∧ Covered S P v y h := by
  let W := ∑ i, w i
  let ε := (2*edges S x-penalty h W)/(W-2*h+1)
  have hb : 0 ≤ W - 2*h := sub_nonneg.mpr hl
  have ht : 0 < W - 2*h + 1 := by positivity
  have hp : 0 < ε := div_pos (sub_pos.mpr bad) ht
  have hr : ε*(W-2*h+1) = 2*edges S x-penalty h W := div_mul_cancel₀ _ ht.ne'
  obtain ⟨⟨v,y⟩,hz,hm⟩ := maximum S P h ε hw hx hf hl
  have hle := hm (show (w,x) ∈ domain S P w x h from ⟨⟨⟨⟨hw,hx⟩,le_rfl⟩,hl⟩,hf⟩)
  change 2*edges S x-penalty h W - ε*(W-2*h) ≤
    2*edges S y - penalty h (∑ i, v i) - ε * ((∑ i, v i) - 2*h) at hle
  have hlv : 2*h ≤ ∑ i, v i := hz.1.2
  have hv : penalty h (∑ i, v i) < 2*edges S y := by
    linarith only [hle,hr,hp,mul_nonneg hp.le (sub_nonneg.mpr hlv)]
  have hs : 2*h < ∑ i, v i := by
    rcases hlv.eq_or_lt with he|he
    · have hd := all_weights hk hz.1.1.1.1 hz.1.1.1.2 hz.2 hh
      change edges S y ≤ (max ((∑ i, v i) - 2*h) 0)^2 at hd
      rw [← he,sub_self,max_self] at hd
      unfold penalty at hv
      linarith only [hd,hv,sq_nonneg ((∑ i, v i) - 2*h),sq_nonneg (max ((∑ i, v i) - 3*h) 0)]
    exact he
  exact ⟨v,y,fun i => ⟨hz.1.1.1.1 i,hz.1.1.2.1 i⟩,fun a => ⟨hz.1.1.1.2 a,hz.1.1.2.2 a⟩,
    hz.2,hs,hv,optimal hk hp hz hm hs⟩

end TopKVoting.SparseDescent
