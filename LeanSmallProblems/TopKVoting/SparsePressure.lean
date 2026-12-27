module

public import LeanSmallProblems.TopKVoting.SparseMargin
public import LeanSmallProblems.TopKVoting.SparseWitness

/-! # Packing duality for locally signed reserves

On selected voters the reserve can be negative. On all other voters
it lies in the interval from zero to the original weight. The same
dual formula charges the capped load elsewhere and enforces a hard
unit constraint on the selected voters.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparsePressure

variable {A V : Type} [Fintype A] [Fintype V]
variable (S : A → Finset V) (w : V → ℝ) (h : ℝ) (F : Finset V) (m : ℝ)

def Permitted (v : V → ℝ) := ∀ i, 0 ≤ v i ∧ (i ∉ F → v i ≤ w i)
def Enough (v : V → ℝ) := ∀ a, (∑ i ∈ S a, w i) - h ≤ ∑ i ∈ S a, v i
def Lower := ∀ v, Permitted w F v → Enough S w h v → m ≤ ∑ i, v i

open scoped Classical in
def load (S : A → Finset V) (g : A → ℝ) (i : V) :=
  ∑ a, if i ∈ S a then g a else 0

def revenue (g : A → ℝ) := (∑ i, w i * min (load S g i) 1) - h * ∑ a, g a

def Certificate (g : A → ℝ) :=
  (∀ a, 0 ≤ g a) ∧ (∀ i ∈ F, load S g i ≤ 1) ∧ m ≤ revenue S w h g

def transaction (v : V → ℝ) : SparseOffers.Offer A :=
  (fun a => (∑ i ∈ S a, v i) - ((∑ i ∈ S a, w i)-h), (∑ i, v i)-m)

def market := (transaction S w h m) '' {v | Permitted w F v}

omit [Fintype A] in
theorem convex : Convex ℝ (market S w h F m) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb hab
  refine ⟨fun i => a*u i + b*v i,?_,?_⟩
  · intro i
    refine ⟨add_nonneg (mul_nonneg ha (hu i).1) (mul_nonneg hb (hv i).1),fun hi => ?_⟩
    have he : a * w i + b * w i = w i := by rw [← add_mul,hab,one_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((hu i).2 hi) ha)
      (mul_le_mul_of_nonneg_left ((hv i).2 hi) hb)).trans_eq he
  apply Prod.ext
  · ext j
    simp only [transaction,Pi.add_apply,Pi.smul_apply,Prod.fst_add,Prod.smul_fst,smul_eq_mul,
      sum_add_distrib,← mul_sum]
    linarith only [congrArg (fun t => t * ((∑ i ∈ S j, w i) - h)) hab]
  simp only [transaction,Prod.snd_add,Prod.smul_snd,smul_eq_mul,sum_add_distrib,← mul_sum]
  linarith only [congrArg (fun t => t * m) hab]

omit [Fintype A] in
theorem positive (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) :
    ∃ z ∈ market S w h F m, ∀ a, 0 < z.1 a := by
  refine ⟨_,⟨w,fun i => ⟨hw i,fun _ => le_rfl⟩,rfl⟩,fun a => ?_⟩
  simpa [transaction] using hh

theorem transpose (g : A → ℝ) (v : V → ℝ) :
    (∑ a, g a * ∑ i ∈ S a, v i) = ∑ i, v i * load S g i := by
  classical
  have he (a) : ∑ i ∈ S a, v i = ∑ i, if i ∈ S a then v i else 0 := by
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [he,load,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by
    split <;> simp [mul_comm]

def Gains (g : A → ℝ) :=
  ∀ v, Permitted w F v → m + (∑ i, v i * (load S g i - 1)) ≤
    (∑ i, w i * load S g i) - h * ∑ a, g a

theorem price_iff (g : A → ℝ) :
    SparseOffers.Priced (market S w h F m) g ↔ (∀ a, 0 ≤ g a) ∧ Gains S w h F m g := by
  have he (v) : SparseOffers.dot g (transaction S w h m v).1 ≤ (transaction S w h m v).2 ↔
      m + (∑ i, v i * (load S g i - 1)) ≤ (∑ i, w i * load S g i) - h * ∑ a, g a := by
    simp only [SparseOffers.dot,transaction,mul_sub,mul_one,sum_sub_distrib,← sum_mul,transpose]
    constructor <;> intro hp <;> linarith only [hp]
  exact ⟨fun h₁ => ⟨h₁.1,fun v hv => (he v).mp (h₁.2 _ ⟨v,hv,rfl⟩)⟩,
    fun h₁ => ⟨h₁.1,by rintro _ ⟨v,hv,rfl⟩; exact (he v).mpr (h₁.2 v hv)⟩⟩

variable {S w h F m}

lemma unit {g : A → ℝ} (hw : ∀ i, 0 ≤ w i) (hp : Gains S w h F m g) :
    ∀ i ∈ F, load S g i ≤ 1 := by
  classical
  intro i hi
  by_contra! hn
  let B := (∑ j, w j * load S g j) - h * ∑ a, g a
  obtain ⟨t,h₁,h₂⟩ := (exists_gt (max 0 ((B-m)/(load S g i - 1)))).imp fun _ h => max_lt_iff.mp h
  let v (j : V) := if i = j then t else 0
  have hv : Permitted w F v := by
    intro j
    by_cases he : i = j
    · subst j
      simp [v,hi,h₁.le]
    simp [v,he,hw j]
  have hc := hp v hv
  have he : (∑ j, v j * (load S g j-1)) = t * (load S g i - 1) := by
    simp [v,ite_mul]
  rw [he] at hc
  have ht := (div_lt_iff₀ (sub_pos.mpr hn)).mp h₂
  unfold B at ht
  linarith only [hc,ht]

lemma gain_iff (hw : ∀ i, 0 ≤ w i) (g : A → ℝ) :
    Gains S w h F m g ↔ (∀ i ∈ F, load S g i ≤ 1) ∧ m ≤ revenue S w h g := by
  constructor
  · intro hp
    let v (i : V) := if 1 ≤ load S g i then w i else 0
    have hv : Permitted w F v := fun i => by unfold v; split <;> simp [hw i]
    have he (i : V) : w i * load S g i - v i * (load S g i - 1) =
        w i * min (load S g i) 1 := by
      by_cases hi : 1 ≤ load S g i
      · simp [v,hi]; ring
      simp [v,hi,min_eq_left (le_of_not_ge hi)]
    have he' := sum_congr (s₁:=univ) rfl fun i _ => he i
    rw [sum_sub_distrib] at he'
    refine ⟨unit hw hp,?_⟩
    unfold revenue
    linarith only [hp v hv,he']
  rintro ⟨hu,hp⟩ v hv
  have he (i) : w i * min (load S g i) 1 ≤ w i * load S g i - v i * (load S g i - 1) := by
    rcases le_or_gt (load S g i) 1 with hi|hi
    · rw [min_eq_left hi]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (hv i).1 (sub_nonpos.mpr hi)]
    have hb := (hv i).2 (fun hf => hi.not_ge (hu i hf))
    rw [min_eq_right hi.le]
    linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hi.le)]
  have he' := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_sub_distrib] at he'
  unfold revenue at hp
  linarith only [hp,he']

theorem exact (hw : ∀ i, 0 ≤ w i) (hh : 0 < h) :
    Lower S w h F m ↔ ∃ g, Certificate S w h F m g := by
  have he := SparseMargin.exact (convex S w h F m) (positive S w h F m hw hh)
  have hl : Lower S w h F m ↔
      (∀ z ∈ market S w h F m, (∀ a, 0 ≤ z.1 a) → 0 ≤ z.2) := by
    constructor
    · rintro hp _ ⟨v,hv,rfl⟩ hz
      exact sub_nonneg.mpr (hp v hv fun a => sub_nonneg.mp (hz a))
    exact fun hp v hv ht => sub_nonneg.mp (hp _ ⟨v,hv,rfl⟩ fun a => sub_nonneg.mpr (ht a))
  rw [hl,he]
  simp_rw [price_iff,gain_iff hw]
  rfl

end TopKVoting.SparsePressure
