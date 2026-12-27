module

public import LeanSmallProblems.TopKVoting.SparsePricing

/-! # Exact replacement for local energy bounds

An arbitrary reallocation among voters is equivalent to the inequality
for *all* fractional covers of the same reports. The packing has one
capacity per name, with the same voter masses used at every name.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseRedistribute
open SparseBlock SparseCone SparseStation SparseEquilibrium

variable (B : Block) (d m : ℝ)

def Covers (u : B.A → ℝ) : Prop :=
  (∀ a, 0 ≤ u a) ∧ ∀ i, 1 ≤ listedSum i u
where
  listedSum (i : B.V) (u : B.A → ℝ) := ∑ a, if 0 < B.key i a then u a else 0

def Pack (r : B.V → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ ∑ i, r i = m ∧
    ∀ a, (∑ i, if 0 < B.key i a then r i else 0) ≤ d

def payment (u : B.A → ℝ) (i : B.V) : ℝ :=
  m * (∑ a, if 0 < B.key i a then u a else 0) - d * ∑ a, u a

lemma convexCone :
    Convex ℝ (payment B d m '' {u : B.A → ℝ | ∀ a, 0 ≤ u a}) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ a b ha hb _
  refine ⟨a • u + b • v,fun j => add_nonneg (mul_nonneg ha (hu j))
    (mul_nonneg hb (hv j)),?_⟩
  ext i
  simp only [payment,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> ring

variable {B d m}

lemma necessary (hd : 0 ≤ d) (hp : 0 < m) (h : ∀ u, Covers B u → m ≤ d * ∑ a, u a)
    (he : Nonempty B.V) : ∃ r, Pack B d m r := by
  let K := payment B d m '' {u : B.A → ℝ | ∀ a, 0 ≤ u a}
  have h0 : 0 ∈ K := ⟨0,fun _ => le_rfl,by ext; simp [payment]⟩
  have hn : ∀ x ∈ K, ¬ ∀ i, 0 < x i := by
    rintro _ ⟨u,hu,rfl⟩ hx
    let f (i : B.V) := ∑ a, if 0 < B.key i a then u a else 0
    obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
    have hi' : d * (∑ a, u a) < m * f i := sub_pos.mp (hx i)
    have hf : 0 < f i := pos_of_mul_pos_right
      ((mul_nonneg hd (sum_nonneg (s := univ) fun a _ => hu a)).trans_lt hi') hp.le
    have hv : Covers B (fun a => u a / f i) := by
      refine ⟨fun a => div_nonneg (hu a) hf.le,fun j => ?_⟩
      have hx := (one_le_div hf).mpr (hi j (mem_univ _))
      simpa only [Covers.listedSum,f,sum_div,ite_div,zero_div] using hx
    have hh := h _ hv
    rw [← sum_div,← mul_div_assoc,le_div_iff₀ hf] at hh
    exact hi'.not_ge hh
  obtain ⟨p,hp0,hp1,hs⟩ := SparseMultiplier.separate K (convexCone B d m) h0 hn
  refine ⟨fun i => p i * m,fun i => mul_nonneg (hp0 i) hp.le,
    by rw [← sum_mul,hp1,one_mul],fun a => ?_⟩
  classical
  let u : B.A → ℝ := fun b => if b = a then 1 else 0
  have hu : ∀ b, 0 ≤ u b := fun b => by unfold u; split <;> norm_num
  have hh := hs _ ⟨u,hu,rfl⟩
  have heq (i : B.V) : p i * payment B d m u i =
      (if 0 < B.key i a then p i * m else 0) - p i * d := by
    have he' : (∑ b, if 0 < B.key i b then u b else 0) =
        if 0 < B.key i a then (1:ℝ) else 0 := by
      rw [sum_eq_single_of_mem a (mem_univ _) (fun b _ hb => by simp [u,hb])]
      simp [u]
    rw [payment,he',show (∑ b, u b) = 1 by simp [u]]
    split <;> ring
  simp only [heq,sum_sub_distrib,← sum_mul,hp1,one_mul] at hh
  exact sub_nonpos.mp hh

lemma Pack.upper {u : B.A → ℝ} {r : B.V → ℝ} (hr : Pack B d m r) (hu : Covers B u) :
    m ≤ d * ∑ a, u a := by
  calc
    m = ∑ i, r i := hr.2.1.symm
    _ ≤ ∑ i, r i * ∑ a, if 0 < B.key i a then u a else 0 :=
      sum_le_sum fun i _ => le_mul_of_one_le_right (hr.1 i) (hu.2 i)
    _ = ∑ a, (∑ i, if 0 < B.key i a then r i else 0) * u a := by
      simp only [mul_sum,sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      split <;> simp
    _ ≤ d * ∑ a, u a := by
      rw [mul_sum]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hr.2.2 a) (hu.1 a)

theorem alternative (hd : 0 ≤ d) (hm : 0 ≤ m) :
    (∀ u, Covers B u → m ≤ d * ∑ a, u a) ↔ ∃ r, Pack B d m r := by
  refine ⟨fun h => ?_,fun ⟨_,hr⟩ _ hu => hr.upper hu⟩
  rcases hm.eq_or_lt with he|hp
  · subst m
    exact ⟨0,fun _ => le_rfl,by simp,by simp [hd]⟩
  apply necessary hd hp h
  by_contra hv
  have hu : Covers B 0 := ⟨fun _ => le_rfl,fun i => (hv ⟨i⟩).elim⟩
  simpa using hp.not_ge (by simpa using h 0 hu)

def replace (B : Block) {u : B.A → ℝ} (hu : Covers B u) : Block :=
  { B with u := u, u0 := hu.1, cover := hu.2 }

theorem criterion {c : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (∀ B : Block, c * B.W ≤ B.E + B.b + d * B.T) ↔
    ∀ (B : Block) (z : Sheet B) (g : B.A → ℝ), Certificate B c z g →
      ∃ r, Pack B d (E B z) r := by
  constructor
  · intro h P z g hg
    refine (alternative hd (SparseTruncate.E0 hg.feasible)).mp (fun u hu => ?_)
    let Q := fromSheet hg.feasible
    have hv : Covers Q u := ⟨hu.1,hu.2⟩
    have hh := h (replace Q hv)
    change c * W P z ≤ Q.E + b P z + d * ∑ a, u a at hh
    have he : Q.E = E P z := from_energy hg.feasible
    linarith only [hh,he,balance hg.stationary]
  intro h
  apply (SparseStation.uniform_iff hc d).mpr
  intro P z hz
  obtain ⟨g,hg⟩ := certified_iff.mp hz
  obtain ⟨r,hr⟩ := h P z g hg
  exact hr.upper (u := P.u) ⟨P.u0,P.cover⟩

theorem target : SparseCover.Uniform (5/12) ↔
    ∀ (B : Block) (z : Sheet B) (g : B.A → ℝ), Certificate B (7/2) z g →
      ∃ r, Pack B (15/4) (E B z) r := by
  rw [← criterion (by norm_num : (0:ℝ) ≤ 7/2) (by norm_num : (0:ℝ) ≤ 15/4),
    SparseTangent.target_iff]
  constructor <;> intro h P <;> linarith only [h P]

end TopKVoting.SparseRedistribute
