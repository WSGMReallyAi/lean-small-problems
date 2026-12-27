module

public import LeanSmallProblems.TopKVoting.SparseHigh

/-! # A one-voter variation of the quadratic disjointness sum -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseLeader
open SparseGreedy SparseRegions SparseEdges SparseHigh

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x y : A → ℝ} {h : ℝ}

omit [Fintype V] in
lemma bilateral (S : A → Finset V) (x y : A → ℝ) :
    ∑ a, x a * away S y a = ∑ a, y a * away S x a := by
  classical
  simp only [away,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases he : Disjoint (S a) (S b)
  · simp [he,he.symm,mul_comm]
  simp [he,show ¬Disjoint (S b) (S a) from fun hn => he hn.symm]

omit [Fintype V] in
lemma variation (S : A → Finset V) (x y : A → ℝ) :
    edges S x - edges S y = ∑ a, (x a-y a)*(away S x a+away S y a) := by
  simp only [edges,sub_mul,mul_add,sum_sub_distrib,sum_add_distrib]
  linarith only [bilateral S x y]

omit [Fintype V] in
lemma drop_le (S : A → Finset V) (hy : ∀ a, y a ≤ x a) (c t : ℝ) (hc : 0 ≤ c)
    (ht : (∑ a, x a) ≤ (∑ a, y a) + t)
    (hl : ∀ a, y a < x a → 2 * away S x a ≤ c) :
    edges S x - edges S y ≤ c*t := by
  rw [variation]
  have hb (a) : (x a - y a) * (away S x a + away S y a) ≤ (x a - y a)*c := by
    rcases (hy a).eq_or_lt with he|he
    · simp [he]
    have hd : away S y a ≤ away S x a :=
      sum_le_sum fun b _ => by split <;> first | exact hy b | exact le_rfl
    exact mul_le_mul_of_nonneg_left (by linarith only [hl a he,hd]) (sub_nonneg.mpr he.le)
  refine (sum_le_sum fun a _ => hb a).trans ?_
  rw [← sum_mul,sum_sub_distrib,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [ht]) hc

def Leads (S : A → Finset V) (P : A → Finset A) (x : A → ℝ) (i : V) (a : A) :=
  0 < x a ∧ i ∈ S a ∧ ∀ b, 0 < x b → i ∈ S b → a ∈ P b

omit [Fintype A] [Fintype V] in
lemma leader [Finite A] (hk : History S P k) (i : V) (he : ∃ a, 0 < x a ∧ i ∈ S a) :
    ∃ a, Leads S P x i a := by
  classical
  let := Fintype.ofFinite A
  let U := univ.filter fun a => 0 < x a ∧ i ∈ S a
  have hu : U.Nonempty := he.imp fun a ha => mem_filter.mpr ⟨mem_univ _,ha⟩
  obtain ⟨a,ha,hm⟩ := exists_min_image U (k i) hu
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp ha).2
  exact ⟨a,h₁,h₂,fun b hb hi => hk i _ _ h₂ hi
    (hm b (mem_filter.mpr ⟨mem_univ _,hb,hi⟩))⟩

omit [Fintype V] in
lemma at_voter (hk : History S P k) (hx : ∀ a, 0 ≤ x a) (i : V) {ε : ℝ}
    (hp : 0 < ε) (c : ℝ) (hc : 0 ≤ c)
    (hl : ∀ a, Leads S P x i a → 2 * away S x a ≤ c) :
    ∃ t : ℝ, 0 < t ∧ t ≤ ε ∧ ∃ y : A → ℝ,
      (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧ edges S x - edges S y ≤ c*t ∧
      ∀ a, 0 < y a → i ∈ S a → (∑ b ∈ P a, y b) + t ≤ ∑ b ∈ P a, x b := by
  classical
  by_cases hn : ∃ a, 0 < x a ∧ i ∈ S a
  · obtain ⟨a,ha⟩ := leader hk i hn
    let t := min ε (x a)
    let y (b : A) := x b - if b = a then t else 0
    have ht : 0 < t := lt_min hp ha.1
    have hy (b) : 0 ≤ y b ∧ y b ≤ x b := by
      by_cases h : b = a
      · subst b
        simp [y,sub_nonneg.mpr (show t ≤ x a from min_le_right _ _),ht.le]
      simp [y,h,hx b]
    have he (U : Finset A) (h : a ∈ U) : (∑ b ∈ U, y b) + t = ∑ b ∈ U, x b := by
      simp [y,sum_sub_distrib,sum_ite_eq',h]
    refine ⟨t,ht,min_le_left _ _,y,hy,
      drop_le S (fun b => (hy b).2) c t hc (he _ (mem_univ _)).ge ?_,
      fun b hb hi => (he _ (ha.2.2 b (hb.trans_le (hy b).2) hi)).le⟩
    intro b hb
    by_cases h : b = a
    · exact h.symm ▸ hl a ha
    simp [y,h] at hb
  refine ⟨ε,hp,le_rfl,x,fun a => ⟨hx a,le_rfl⟩,by
    simpa only [sub_self] using mul_nonneg hc hp.le,fun a ha hi => ?_⟩
  exact (hn ⟨a,ha,hi⟩).elim

theorem step (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) {i : V} (hi : 0 < w i)
    {ε : ℝ} (hp : 0 < ε) (c : ℝ) (hc : 0 ≤ c)
    (hl : ∀ a, Leads S P x i a → 2 * away S x a ≤ c) :
    ∃ (v : V → ℝ) (y : A → ℝ) (t : ℝ),
      (∀ j, 0 ≤ v j ∧ v j ≤ w j) ∧ (∀ a, 0 ≤ y a ∧ y a ≤ x a) ∧
      Fits S P v h y ∧ 0 < t ∧ t ≤ ε ∧
      (∑ j, v j) + t = (∑ j, w j) ∧ edges S x - edges S y ≤ c*t := by
  classical
  obtain ⟨t,ht,ht',y,hy,hd,hsub⟩ := at_voter hk hx i (lt_min hp hi) c hc hl
  let v j := w j - if j = i then t else 0
  have hv (j) : 0 ≤ v j ∧ v j ≤ w j := by
    by_cases h : j = i
    · subst j
      simp [v,sub_nonneg.mpr (ht'.trans (min_le_right _ _)),ht.le]
    simp [v,h,hw j]
  refine ⟨v,y,t,hv,hy,?_,ht,ht'.trans (min_le_left _ _),?_,hd⟩
  · intro a ha
    have hfit := hf a (ha.trans_le (hy a).2)
    by_cases he : i ∈ S a
    · simp only [v,sum_sub_distrib,sum_ite_eq',he,ite_true]
      linarith only [hfit,hsub a ha he]
    have hs : ∑ b ∈ P a, y b ≤ ∑ b ∈ P a, x b := sum_le_sum fun b _ => (hy b).2
    simp only [v,sum_sub_distrib,sum_ite_eq',ite_eq_right he,sub_zero]
    exact (add_le_add le_rfl hs).trans hfit
  simp [v,sum_sub_distrib,sum_ite_eq']

end TopKVoting.SparseLeader
