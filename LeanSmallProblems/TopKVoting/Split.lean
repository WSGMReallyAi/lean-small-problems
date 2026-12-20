module

public import LeanSmallProblems.TopKVoting.Stride

/-! # A single integer routing for every unordered pair of omitted names -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Stride
open Paper Polar Biased Linear TwoOmissions Cycles Paths Square PolarLimit Cut RingCut Quota
open Pack (Ticket Allow)
open Load (missing missing_card)

variable {k n : ℕ} {σ : Profile k n} {a b w : Fin n} {S : Finset (Fin n)}
  {g : Fin n → Fin n} {p B d : ℝ}

def Result (σ : Profile k n) (S : Finset (Fin n)) (w : Fin n) (r : σ.voters → ℝ) :=
  (∀ i, 0 ≤ r i) ∧ (∀ i, w ∈ listed σ.report i → r i = 0) ∧
    ∀ p B d, Allow σ w r p B d → Ticket σ S w p B d

/-- Arbitrary integer splits are implemented all at once. No assumption on a cycle. -/
theorem routing (hk : k + 2 = n) (hs : 3 ≤ S.card) {D : ℕ} (hd : 0 < D)
    (C : σ.voters → Fin n → ℕ)
    (balance : ∀ i u v, u ≠ v → missing σ i = {u,v} → C i u + C i v = D)
    (off : ∀ i u, u ∈ listed σ.report i → C i u = 0) :
    ∃ w ∈ S, Result σ S w (fun i => (C i w : ℝ) / D) := by
  classical
  choose l b ne eq using fun i => card_eq_two.mp (missing_card σ hk i)
  let f : Copies σ D → Slot n := fun j =>
    (if j.2.val < C j.1 (l j.1) then l j.1 else b j.1,false)
  have fit : Fits (menu σ (fun _ => univ))
      (fun c => (univ.filter fun j => f j = c).card) f := by
    refine ⟨?_,fun _ => le_rfl⟩
    intro j
    refine mem_filter.mpr ⟨mem_univ _,?_,Or.inr (mem_univ _)⟩
    rw [eq]
    unfold f
    split <;> simp
  obtain ⟨w,hw,hq⟩ := ticket hk hs hd fit
  have clear (i : σ.voters) :
      fraction (σ := σ) f (w,false) i + fraction (σ := σ) f (w,true) i = (C i w : ℝ) / D := by
    have no : (univ.filter fun j => f (i,j) = (w,true)) = ∅ := by
      ext j
      simp [f]
    unfold fraction
    rw [no,card_empty,Nat.cast_zero,zero_div,add_zero]
    congr 2
    have h := balance i _ _ (ne i) (eq i)
    by_cases e : w = l i
    · rw [e,show C i (l i) = D - (0 + (D - C i (l i))) from by omega] -- size of the first window
      have z := interval D 0 (D - C i (l i))
      rw [← z]
      apply congrArg Finset.card
      ext j
      simp only [mem_filter,mem_univ,true_and,f,Prod.mk.injEq,zero_le]
      rw [show D - (D - C i (l i)) = C i (l i) by omega]
      split <;> rename_i hh <;> simp [hh,Ne.symm (ne i)]
    by_cases eb : w = b i
    · subst w
      have z := interval D (C i (l i)) 0
      rw [show C i (b i) = D - (C i (l i) + 0) by omega,← z]
      apply congrArg Finset.card
      ext j
      simp only [mem_filter,mem_univ,true_and,f,Prod.mk.injEq,Nat.sub_zero,j.isLt,and_true]
      split <;> simp [ne i] <;> omega
    have hw' : w ∈ listed σ.report i := by
      by_contra hn
      have hh : w ∈ missing σ i := mem_compl.mpr hn
      simp [eq,e,eb] at hh
    rw [off i _ hw',card_eq_zero]
    ext j
    simp only [mem_filter,mem_univ,true_and,f,Prod.mk.injEq,notMem_empty,iff_false,and_true]
    split <;> simp [Ne.symm e,Ne.symm eb]
  refine ⟨w,hw,fun i => by positivity,fun i hi => by simp [off i _ hi],?_⟩
  simp_rw [clear] at hq
  exact hq


/- The transfer is made locally. In particular, a beneficiary is allowed to be
an intermediary for a different pair. -/
open Classical in
def offer (σ : Profile k n) (g : Fin n → Fin n) (u v : Fin n) : ℕ :=
  if Donor σ g v then 0 else if Donor σ g u then 25 else
  if Request σ g u v then 11 else if g u = v ∧ h σ u v ≤ 0.156 then 6 else 0

def pay (σ : Profile k n) (g : Fin n → Fin n) (u v : Fin n) :=
  100 + offer σ g u v - offer σ g v u

lemma bound (σ : Profile k n) (g : Fin n → Fin n) (u v : Fin n) :
    offer σ g u v ≤ 25 := by
  unfold offer
  split_ifs <;> decide

lemma balance (σ : Profile k n) (g : Fin n → Fin n) (u v : Fin n) :
    pay σ g u v + pay σ g v u = 200 := by
  unfold pay
  have := bound σ g u v
  have := bound σ g v u
  omega

def Local (σ : Profile k n) (g : Fin n → Fin n) (w : Fin n) (r : σ.voters → ℝ) :=
  ∀ i v, w ≠ v → w ∈ missing σ i → v ∈ missing σ i →
    r i = (pay σ g w v : ℝ) / 200

theorem shared (hk : k + 2 = n) (hs : 3 ≤ S.card) (g : Fin n → Fin n) :
    ∃ w ∈ S, ∃ r, Result σ S w r ∧ Local σ g w r := by
  classical
  let C (i : σ.voters) (w : Fin n) :=
    if w ∈ missing σ i then ∑ v ∈ missing σ i, if w = v then 0 else pay σ g w v else 0
  have bal (i u v) (ne : u ≠ v) (eq : missing σ i = {u,v}) : C i u + C i v = 200 := by
    simpa [C,eq,ne,Ne.symm ne] using balance σ g u v
  obtain ⟨w,hw,hr⟩ := routing (σ := σ) hk hs (by decide : 0 < 200) C bal
    (by intro i u hu; simp [C,Load.missing,hu])
  refine ⟨w,hw,_,hr,?_⟩
  intro i v ne h₁ h₂
  have eq : missing σ i = {w,v} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset h₁ (singleton_subset_iff.mpr h₂))
    simp [missing_card σ hk,ne]
  simp [C,eq,ne]

variable {r : σ.voters → ℝ}

lemma cap_rate (hk : k + 2 = n) (hr : Result σ S w r) (loc : Local σ g w r)
    {K : ℕ} (ub : ∀ v, offer σ g w v ≤ K) {p : ℝ}
    (hp : 100 + (K : ℝ) ≤ 200 * p) (i : σ.voters) :
    0 ≤ r i ∧ r i ≤ p * (1 - hit (listed σ.report) w i) := by
  refine ⟨hr.1 i,?_⟩
  by_cases hw : w ∈ listed σ.report i
  · simp [hr.2.1 i hw,hit,hw]
  have ho : w ∈ missing σ i := mem_compl.mpr hw
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (missing_card σ hk i)
  obtain ⟨v,hv,hn⟩ : ∃ v ∈ missing σ i, w ≠ v := by
    rw [eq] at ho ⊢
    rcases mem_insert.mp ho with ha|hb
    · exact ⟨b,by simp,by rwa [ha]⟩
    exact ⟨a,by simp,by rw [mem_singleton.mp hb]; exact Ne.symm ne⟩
  have h₁ : pay σ g w v ≤ 100 + K := by unfold pay; have := ub v; omega
  have h₂ : (pay σ g w v : ℝ) ≤ 100 + K := by exact_mod_cast h₁
  simp only [loc i v hn ho hv,hit,hw,ite_false,sub_zero,mul_one]
  linarith

lemma simple {p : ℝ} (hp : ∀ i, 0 ≤ r i ∧ r i ≤ p * (1 - hit (listed σ.report) w i)) :
    Allow σ w r p (p * (1 - cov σ w)) 0 := by
  refine Pack.direct hp ?_
  rw [cov,← avg_const (σ := σ) 1,← avg_sub,← avg_mul]
  exact mono σ fun i => (hp i).2

lemma middle_allow (hk : k + 2 = n) (hr : Result σ S w r) (loc : Local σ g w r)
    (nd : ¬ Donor σ g w) (ac : Active σ g w) (floor : 0.507 < cov σ w) :
    Allow σ w r 0.47 (0.47 * (1 - cov σ w) + 0.01326) 0.01326 := by
  have mx := cap_rate hk hr loc (K := 11)
    (fun v => by unfold offer; rw [ite_eq_right nd]; split_ifs <;> decide)
    (p := 0.555) (by norm_num)
  obtain ⟨_,a,ga,ne,_,_,small,_⟩ := ac
  have gt : 0.156 < h σ w a := by
    linarith only [directions σ ne.symm,together σ w a,small,floor]
  have low : pay σ g w a ≤ 94 := by
    have no : ¬ Request σ g w a := by
      rintro ⟨_,_,_,_,_,_,_,_,_,h⟩
      linarith
    unfold pay offer
    simp only [ite_eq_right nd,ite_eq_right no,not_le.mpr gt,and_false,ite_false,ga,
      small, and_self, ite_true]
    split_ifs <;> decide
  refine ⟨fun i => 0.47 * (1 - hit (listed σ.report) w i),
    fun i => 0.085 * Paths.cmp σ a w i,?_,?_,?_⟩
  · intro i
    have h₁ := (mx i).2
    have h₂ : 0 ≤ Paths.cmp σ a w i := by unfold Paths.cmp; split <;> norm_num
    refine ⟨by simp only [hit]; split <;> norm_num,by positivity,?_,le_rfl⟩
    by_cases hw : w ∈ listed σ.report i
    · simp only [hit,hw,ite_true] at h₁ ⊢
      linarith
    by_cases ha : a ∈ listed σ.report i
    · obtain ⟨j,_,rfl⟩ := mem_map.mp ha
      simp only [hit,hw,ite_false,Paths.cmp,above_of_missing j hw,ite_true] at h₁ ⊢
      linarith
    rw [loc i a ne.symm (mem_compl.mpr hw) (mem_compl.mpr ha)]
    simp only [hit,hw,ite_false]
    have hh : (pay σ g w a : ℝ) ≤ 94 := by exact_mod_cast low
    linarith
  · rw [avg_mul,avg_sub,avg_const,cov]; linarith
  · rw [avg_mul]
    unfold Paths.h at small
    linarith

lemma discount_rate (hr : Result σ S w r) (loc : Local σ g w r)
    (mx : ∀ i, 0 ≤ r i ∧ r i ≤ 0.5 * (1 - hit (listed σ.report) w i))
    (ne : a ≠ w) {δ : ℝ} (hpay : (pay σ g w a : ℝ) ≤ 100 - 200 * δ) :
    share σ r ≤ (1 - cov σ w) / 2 - δ * pair σ a w := by
  change _ ≤ (1 - share σ (hit (listed σ.report) w)) / 2 -
    δ * share σ (fun i => (1 - hit (listed σ.report) a i) * (1 - hit (listed σ.report) w i))
  rw [div_eq_inv_mul,← avg_const (σ := σ) 1,← avg_sub,← avg_mul,← avg_mul,← avg_sub]
  apply mono
  intro i
  simp only [avg_const]
  have h := (mx i).2
  by_cases hw : w ∈ listed σ.report i
  · simp [hit,hw,hr.2.1 i hw]
  by_cases ha : a ∈ listed σ.report i
  · simp [hit,hw,ha] at h ⊢
    linarith
  rw [loc i a ne.symm (mem_compl.mpr hw) (mem_compl.mpr ha)]
  simp [hit,hw,ha]
  linarith
end TopKVoting.Stride
