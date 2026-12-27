module

public import LeanSmallProblems.TopKVoting.StairLevel

/-! # A single vector attains all local constraints at once -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.StairSufficient
open SparseBlock SparseHeights SparseOffers StairNumbers StairReports StairLevel

variable {k R p : ℕ} {δ : ℝ} {hk : 0 < k}

def prices (k R p : ℕ) (δ : ℝ) : A k R → ℝ
  | none => W k R - δ - R * kept k p δ
  | some (_,j) => if j = 0 then kept k p δ else 0

lemma prices0 (hk : 0 < k) (hR : 0 < R) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (p : ℕ) :
    ∀ a, 0 ≤ prices k R p δ a := by
  rintro (_ | ⟨v,j⟩)
  · simp only [prices,W,renorm hk,kept]
    linarith only [h1,show (1:ℝ) ≤ R by exact_mod_cast hR,
      mul_nonneg (Nat.cast_nonneg R) (e0 hk hδ p)]
  simp only [prices]
  split <;> [apply kept0 hk;exact le_rfl]

lemma retained (k p : ℕ) (δ) (v : Fin R) :
    group (prices k R p δ) v = kept k p δ := by simp [group,prices]

lemma total (hk : 0 < k) (R p : ℕ) (δ) :
    ∑ a, prices k R p δ a = (B hk R).W - δ := by
  rw [gamma,mass]
  simp [prices,retained]

lemma split (k R p : ℕ) (δ) (X : A k R → ℝ) :
    dot (prices k R p δ) X = (W k R - δ - R * kept k p δ) * X none +
      ∑ v : Fin R, kept k p δ * X (some (v,0)) := by
  rw [dot,Fintype.sum_option,Fintype.sum_prod_type]
  simp [prices,ite_mul]

lemma costs (k R : ℕ) (I : V R → ℝ) :
    dot (wt k) I = ∑ v : Fin R, (c k * I (v,false) + 2 * c k * I (v,true)) := by
  rw [dot,Fintype.sum_prod_type]
  simp [wt,SparseStairs.w,add_comm]

variable {d : ℝ} {X : A k R → ℝ} {I : V R → ℝ}
lemma available (hR : 0 < R) (s : A k R) :
    ∃ v : Fin R, ∃ j : SparseStairs.Name k, embed v j = s := by
  rcases s with _|⟨v,j⟩
  · exact ⟨⟨0,hR⟩,_,final k _⟩
  exact ⟨v,_,local_name v j⟩

lemma foreign (v u : Fin R) (j : SparseStairs.Name k) (hvu : u ≠ v)
    (hr : Row (B hk R) true (embed v j) d X I) :
    X (some (u,0)) ≤ I (u,true) ∧ ∀ i, X none ≤ I (u,i) := by
  have hz := hr.listed (u,true) (some (u,0)) ((seen_iff _ _ _).mpr rfl)
  change X _ ≤ I _ +
    if rank (k:=k) (u,true) (some (u,0)) < rank (u,true) (embed v j) then d else 0 at hz
  constructor
  · have he : ¬ rank (k:=k) (u,true) (some (u,0)) < rank (u,true) (embed v j) := by
      unfold embed; split <;> simp [rank,hvu,SparseStairs.key,SparseStairs.order]
    simpa [he] using hz
  intro i
  have h := hr.listed (u,i) none (seen _)
  change X none ≤ I _ + if rank (k:=k) (u,i) none < rank (u,i) (embed v j) then d else 0 at h
  have he : ¬ rank (k:=k) (u,i) none < rank (u,i) (embed v j) := by
    unfold embed;split <;> simp [rank,hvu]
  simpa [he] using h

lemma combine (hδ : 0 ≤ δ) (v : Fin R) (j : SparseStairs.Name k)
    (hr : Row (B hk R) true (embed v j) d X I)
    (hv : kept k p δ * X (some (v, 0)) + (1 - δ + extra k p δ) * X none ≤
      c k * I (v, false) + 2 * c k * I (v, true) + (1 - δ) * d) :
    dot (prices k R p δ) X ≤ dot (wt k) I + (1 - δ) * d := by
  let Z u := kept k p δ * X (some (u,0))
  let C u := c k * I (u,false) + 2*c k * I (u,true)
  let gain := (3*c k - kept k p δ)*X none
  have hc : 1-δ+extra k p δ = 3*c k - kept k p δ - δ := by
    rw [renorm hk,kept];ring
  have he (u : Fin R) : Z u + gain ≤ C u + if u = v then δ*X none+(1-δ)*d else 0 := by
    unfold Z gain C
    by_cases h : u = v
    · subst u
      rw [ite_eq_left rfl]
      rw [hc] at hv
      linarith only [hv]
    rw [ite_eq_right h,add_zero]
    obtain ⟨h0,hx⟩ := foreign v u j h hr
    have ht : 0 ≤ 2*c k - kept k p δ := by linarith only [kept_le hk hδ p,cpos hk]
    linarith only [mul_le_mul_of_nonneg_left h0 (kept0 hk p δ),
      mul_le_mul_of_nonneg_left (hx false) (cpos hk).le,mul_le_mul_of_nonneg_left (hx true) ht]
  have ht := sum_le_sum (s:=univ) fun u _ => he u
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,↓reduceIte] at ht
  rw [split,costs,W]
  change _ + (∑ u, Z u) ≤ (∑ u, C u) + _
  unfold gain at ht
  linarith only [ht]

theorem level (hk : 0 < k) (hR : 0 < R) (hp : 0 < p) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Level (B hk R) p (prices k R p δ) δ := by
  refine ⟨prices0 hk hR hδ h1 _,total hk _ _ _,?_⟩
  intro s d hd X I hr
  obtain ⟨v,j,rfl⟩ := available hR s
  obtain ⟨hx,hi,hj,hs⟩ := bounds v j hr
  exact combine hδ v j hr (integral hk hp hδ h1 hx hi hj hs hd)

theorem full (hk : 0 < k) (hR : 0 < R) (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Full (B hk R) (prices k R (2 * k) δ) δ := by
  refine introduce (prices0 hk hR hδ h1 _) (total hk _ _ _) h1 ?_
  intro s d X I hr
  obtain ⟨v,j,rfl⟩ := available hR s
  obtain ⟨hx,hi,hj,hs⟩ := bounds v j hr
  exact combine hδ v j hr (real hk hδ h1 hx (hr.i0 _) (hr.i0 _) hi hj hs)

end TopKVoting.StairSufficient
