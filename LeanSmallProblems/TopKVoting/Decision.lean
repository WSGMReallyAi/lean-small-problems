module

public import LeanSmallProblems.TopKVoting.Arbitrary

/-! # Policies, adversarial scenarios, and simultaneous moment constraints -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Decision
open Ballots

variable {A S : Type} {n : ℕ}

def simplex (B : Type) [Fintype B] : Set (B → ℝ) :=
  {p | (∀ b, 0 ≤ p b) ∧ ∑ b, p b = 1}

lemma compact_simplex (B : Type) [Fintype B] : IsCompact (simplex B) := by
  have hc : IsClosed (simplex B) := by
    change IsClosed ({p : B → ℝ | ∀ b, 0 ≤ p b} ∩ {p | ∑ b, p b = 1})
    apply IsClosed.inter
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_le continuous_const (continuous_apply b)
    · exact isClosed_eq (by fun_prop) continuous_const
  apply (isCompact_Icc (a := (0 : B → ℝ)) (b := 1)).of_isClosed_subset hc
  intro p hp
  exact ⟨hp.1, fun b => (single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ b)).trans_eq hp.2⟩

lemma convex_simplex (B : Type) [Fintype B] : Convex ℝ (simplex B) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),?_⟩
  simp [Pi.smul_apply,sum_add_distrib,← mul_sum,hx',hy',hab]

/-- A single policy works on all scenarios iff the same is true on every
finite test set, provided the policy space is compact and the tests closed. -/
theorem compact_policy [TopologicalSpace A] {P : Set A} (hp : IsCompact P)
    (g : S → A → ℝ) (hg : ∀ s, IsClosed {p | g s p ≤ 0}) :
    (∃ p ∈ P, ∀ s, g s p ≤ 0) ↔ ∀ t : Finset S, ∃ p ∈ P, ∀ s ∈ t, g s p ≤ 0 := by
  constructor
  · rintro ⟨p,hp,h⟩ t
    exact ⟨p,hp,fun s _ => h s⟩
  · intro h
    simpa only [Set.Nonempty,Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq,
      and_assoc,exists_prop] using
      hp.inter_iInter_nonempty (fun s => {p | g s p ≤ 0}) hg (fun t => by
        obtain ⟨p,hp,hp'⟩ := h t
        exact ⟨p,hp,Set.mem_iInter₂.mpr hp'⟩)

/-- Strong alternative with at most n adverse scenarios for n pure
policies. The set of all possible scenarios need not be finite. -/
theorem obstruction (g : S → Fin n → ℝ) :
    (¬ ∃ p, Blocker g p) ↔
      ∃ t : Finset S, t.card ≤ n ∧ ∃ y : S → ℝ, (∀ s ∈ t, 0 ≤ y s) ∧
        ∀ a, 0 < ∑ s ∈ t, y s * g s a := by
  classical
  constructor
  · intro h
    have bad : ¬ ∃ p ∈ simplex (Fin n), ∀ s, ∑ a, p a * g s a ≤ 0 :=
      fun ⟨p,hp,he⟩ => h ⟨p,hp.1,hp.2,he⟩
    rw [compact_policy (compact_simplex _)
      (fun s p => ∑ a, p a * g s a) (fun _ => isClosed_le (by fun_prop) continuous_const)] at bad
    push Not at bad
    obtain ⟨u,hu⟩ := bad
    have no : ¬ ∃ p, Blocker (fun s : u => g s) p := by
      rintro ⟨p,hp,he,hg⟩
      obtain ⟨s,hs,h⟩ := hu p ⟨hp,he⟩
      exact h.not_ge (hg ⟨s,hs⟩)
    obtain ⟨x,hx,hpos⟩ := Ballots.mix _ no
    let z (s : S) := if h : s ∈ u then x ⟨s,h⟩ else 0
    obtain ⟨t,_,ht,y,hy,eq⟩ := Ballots.compress g u z
      (fun i hi => by simpa [z,hi] using hx ⟨i,hi⟩)
    refine ⟨t,ht,y,hy,fun a => ?_⟩
    rw [eq,← sum_attach]
    simpa [z] using hpos a
  · rintro ⟨t,_,y,hy,hg⟩ ⟨p,hp,he,hs⟩
    obtain ⟨a,ha⟩ : ∃ a, 0 < p a := by
      by_contra! h
      linarith [sum_nonpos (s := univ) fun i _ => h i]
    have hh : 0 < ∑ i, p i * ∑ s ∈ t, y s * g s i :=
      sum_pos' (fun i _ => mul_nonneg (hp i) (hg i).le) ⟨a,mem_univ _,mul_pos ha (hg a)⟩
    simp_rw [mul_sum] at hh
    rw [sum_comm] at hh
    apply hh.not_ge
    apply sum_nonpos
    intro s hs'
    have h := mul_nonpos_of_nonneg_of_nonpos (hy s hs') (hs s)
    rw [mul_sum] at h
    exact le_trans (sum_le_sum fun i _ => le_of_eq (mul_left_comm _ _ _)) h

lemma coordinates {I : Type} [Fintype I] [DecidableEq I]
    (f : (I → ℝ) →ₗ[ℝ] ℝ) (x : I → ℝ) :
    ∑ i, f (Pi.single i 1) * x i = f x := by
  conv_rhs => rw [← univ_sum_single x, map_sum]
  apply sum_congr rfl
  intro i _
  have es : Pi.single i (x i) = x i • (Pi.single i 1 : I → ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [es,map_smul,smul_eq_mul,mul_comm]

/-- An exact support-function test for a single shared distribution.
Every legal ballot can encode all its statistics in one vector. -/
theorem moment_image {I B : Type} [Fintype I] [Fintype B] [Nonempty B] (v : B → I → ℝ)
    (x : I → ℝ) :
    (∃ p ∈ simplex B, ∀ i, ∑ b, p b * v b i = x i) ↔
      ∀ c : I → ℝ, ∃ b, ∑ i, c i * x i ≤ ∑ i, c i * v b i := by
  classical
  constructor
  · rintro ⟨p,hp,hp'⟩ c
    obtain ⟨b,_,hb⟩ := exists_max_image univ (fun b => ∑ i, c i * v b i) univ_nonempty
    refine ⟨b,?_⟩
    simp_rw [← hp',mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ j, p j * ∑ i, c i * v j i := by
        simp_rw [mul_sum]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ ≤ ∑ j, p j * ∑ i, c i * v b i :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj) (hp.1 j)
      _ = _ := by rw [← sum_mul,hp.2,one_mul]
  · intro h
    let F : (B → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun p i => ∑ b, p b * v b i
        map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
        map_smul' := by intros; ext; simp [mul_sum,mul_assoc] }
    have hx : x ∈ F '' simplex B := by
      by_contra hn
      obtain ⟨f,t,hf,ht⟩ := geometric_hahn_banach_closed_point
        ((convex_simplex B).linear_image F)
        (((compact_simplex B).image F.continuous_of_finiteDimensional).isClosed) hn
      obtain ⟨b,hb⟩ := h (fun i => f (Pi.single i 1))
      have mem : v b ∈ F '' simplex B := by
        refine ⟨Pi.single b 1,⟨fun j => ?_,?_⟩,?_⟩
        · simp [Pi.single_apply]; split <;> norm_num
        · simp [Pi.single_apply]
        · ext; simp [F,Pi.single_apply]
      change t < f.toLinearMap x at ht
      rw [← coordinates f.toLinearMap] at ht
      have he := hf _ mem
      change f.toLinearMap (v b) < t at he
      rw [← coordinates f.toLinearMap] at he
      exact ht.not_ge (hb.trans he.le)
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨p,hp,fun _ => rfl⟩

/-- The allowed set of reports may restrict lengths or entire orders. -/
abbrev Ballot (n : ℕ) := Σ k : Fin (n+1), Fin k.val ↪ Fin n

abbrev Stat (n : ℕ) := Fin n ⊕ ((Fin n × Fin n) ⊕ (Fin n × Fin n))

open Classical in
def feature (b : Ballot n) : Stat n → ℝ
  | .inl a => if ∃ j, b.2 j = a then 1 else 0
  | .inr (.inl (a,c)) => if Paper.Above b.2 a c then 1 else 0
  | .inr (.inr (a,c)) => if (¬ ∃ j, b.2 j = a) ∧ (¬ ∃ j, b.2 j = c) then 1 else 0

theorem joint_domain (B : Finset (Ballot n)) (hb : B.Nonempty) (x : Stat n → ℝ) :
    (∃ p ∈ simplex B, ∀ i, ∑ b : B, p b * feature b.val i = x i) ↔
      ∀ c : Stat n → ℝ, ∃ b : B, ∑ i, c i * x i ≤ ∑ i, c i * feature b.val i := by
  have : Nonempty B := Finset.Nonempty.to_subtype hb
  exact moment_image (fun b : B => feature b.val) x

/-- A strategy commits to an entire contingent plan before the world is known.
Actions can be candidates or committees, and plans can have any horizon. -/
theorem plans {O : Type} (plan : Fin n → S → O)
    (cost : S → O → ℝ) (opt : S → ℝ) (D : ℝ) :
    (¬ ∃ p ∈ simplex (Fin n), ∀ s, ∑ i, p i * cost s (plan i s) ≤ D * opt s) ↔
    ∃ t : Finset S, t.card ≤ n ∧ ∃ y : S → ℝ, (∀ s ∈ t, 0 ≤ y s) ∧
      ∀ i, 0 < ∑ s ∈ t, y s * (cost s (plan i s) - D * opt s) := by
  rw [← obstruction (fun s i => cost s (plan i s) - D * opt s)]
  apply not_congr
  constructor
  · rintro ⟨p,hp,h⟩
    refine ⟨p,hp.1,hp.2,fun s => ?_⟩
    simpa only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul,sub_nonpos] using h s
  · rintro ⟨p,hp,he,h⟩
    refine ⟨p,⟨hp,he⟩,fun s => ?_⟩
    simpa only [mul_sub,sum_sub_distrib,← sum_mul,he,one_mul,sub_nonpos] using h s

end TopKVoting.Decision
