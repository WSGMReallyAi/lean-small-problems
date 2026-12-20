module

public import LeanSmallProblems.TopKVoting.Joint

/-! # Realizing finitely many strict tests with one finite electorate

The coefficients of the tests can be arbitrary reals. Their signs alone
are preserved in the last (integer rounding) step. -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Ballots
open Paper

variable {m k n : ℕ} {B : Type} (v : B → Fin m → ℝ)

/-- A dual obstruction, normalized to be a probability distribution on tests. -/
def Blocker (p : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ b, ∑ i, p i * v b i ≤ 0

/-- A separating functional obstructs real mixtures whenever the positive
orthant misses the cone of the ballot scores. -/
theorem mix [Fintype B] (h : ¬ ∃ p, Blocker v p) :
    ∃ a : B → ℝ, (∀ b, 0 ≤ a b) ∧ ∀ i, 0 < ∑ b, a b * v b i := by
  classical
  by_contra hf
  let A : Set (Fin m → ℝ) := {x | ∀ i, 0 < x i}
  let K : Set (Fin m → ℝ) :=
    {x | ∃ a : B → ℝ, (∀ b, 0 ≤ a b) ∧ ∀ i, x i = ∑ b, a b * v b i}
  have ha : Convex ℝ A := by
    intro x hx y hy a b h₁ h₂ hab i
    change 0 < a * x i + b * y i
    rcases h₁.eq_or_lt with rfl|hp
    · simpa [show b = 1 by linarith] using hy i
    exact add_pos_of_pos_of_nonneg (mul_pos hp (hx i)) (mul_nonneg h₂ (hy i).le)
  have ho : IsOpen A := by
    rw [show A = ⋂ i, {x : Fin m → ℝ | 0 < x i} by ext; simp [A]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have hc : Convex ℝ K := by
    rintro x ⟨u,hu,hx⟩ y ⟨z,hz,hy⟩ a b h₁ h₂ _
    refine ⟨fun c => a * u c + b * z c,fun c => add_nonneg
      (mul_nonneg h₁ (hu c)) (mul_nonneg h₂ (hz c)),fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy, mul_sum]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    ring
  have hd : Disjoint A K := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨a,ha',he⟩
    exact hf ⟨a,ha',fun i => (hx i).trans_eq (he i)⟩
  obtain ⟨f,u,hu,hk⟩ := geometric_hahn_banach_open ha ho hc hd
  have h0 : u ≤ 0 := by
    simpa using hk 0 ⟨fun _ => 0,by simp,by simp⟩
  have h1 : f 1 < 0 := (hu 1 (fun _ => zero_lt_one)).trans_le h0
  have h' : 0 ≤ u := by
    by_contra! hn
    have hh := hu ((u / f 1) • 1) (fun i => by
      simpa using div_pos_of_neg_of_neg hn h1)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h1.ne] at hh
    exact lt_irrefl _ hh
  let p := fun i : Fin m => f (Pi.single i 1) / f 1
  have he (x : Fin m → ℝ) : ∑ i, p i * x i = f x / f 1 := by
    change _ = f.toLinearMap x / f 1
    rw [← Joint.linear_eval f.toLinearMap x,Finset.sum_div]
    apply sum_congr rfl
    intro i _
    change f (Pi.single i 1) / f 1 * x i = f (Pi.single i 1) * x i / f 1
    ring
  apply h
  refine ⟨p,fun i => ?_,?_,fun b => ?_⟩
  · by_contra! hn
    have hh := hu (Pi.single i 1 + (-p i) • (1 : Fin m → ℝ)) (fun j => by
      simp only [Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,Pi.single_apply]
      split <;> linarith)
    rw [map_add,map_smul,smul_eq_mul,neg_mul,show p i * f 1 = f (Pi.single i 1)
      from div_mul_cancel₀ _ h1.ne,add_neg_cancel] at hh
    exact h0.not_gt hh
  · simpa [div_self h1.ne] using he 1
  rw [he]
  have hb : v b ∈ K := by
    refine ⟨fun c => if b = c then 1 else 0,fun c => by dsimp; split <;> norm_num,fun i => ?_⟩
    simp
  exact div_nonpos_of_nonneg_of_nonpos (h'.trans (hk _ hb)) h1.le

/-- Eliminate a dependent ballot while keeping the entire vector of totals. -/
theorem compress (s : Finset B) (a : B → ℝ) (ha : ∀ b ∈ s, 0 ≤ a b) :
    ∃ t ⊆ s, t.card ≤ m ∧ ∃ y : B → ℝ, (∀ b ∈ t, 0 ≤ y b) ∧
      ∀ i, ∑ b ∈ t, y b * v b i = ∑ b ∈ s, a b * v b i := by
  classical
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases h : s.card ≤ m
    · exact ⟨s,Subset.refl _,h,a,ha,fun _ => rfl⟩
    have dep : ¬ LinearIndependent ℝ (fun b : s => v b) := by
      intro hl
      exact h (by simpa [Module.finrank_pi] using hl.fintype_card_le_finrank)
    obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp dep
    let z : B → ℝ := fun b => if h : b ∈ s then g ⟨b,h⟩ / g j else 0
    have hz (i) : ∑ b ∈ s, z b * v b i = 0 := by
      rw [← sum_attach, attach_eq_univ]
      have hh := congrFun hg i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hh
      simp only [z,dite_eq_left (Subtype.property _),Subtype.coe_eta,div_mul_eq_mul_div,
        ← sum_div,hh,zero_div]
    let p := s.filter fun b => 0 < z b
    have hp : p.Nonempty := ⟨j,mem_filter.mpr ⟨j.property,by simp [z,j.property,hj]⟩⟩
    obtain ⟨b,hb,hmin⟩ := exists_min_image p (fun c => a c / z c) hp
    obtain ⟨hbs,hbz⟩ := mem_filter.mp hb
    let y (c) := a c - a b / z b * z c
    have hy (c) (hc : c ∈ s.erase b) : 0 ≤ y c := by
      have hc' := (mem_erase.mp hc).2
      apply sub_nonneg.mpr
      rcases le_or_gt (z c) 0 with he|he
      · exact (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (ha b hbs) hbz.le) he).trans
          (ha c hc')
      exact (le_div_iff₀ he).mp (hmin c (mem_filter.mpr ⟨hc',he⟩))
    obtain ⟨t,ht,htm,r,hr,he⟩ := ih _ (erase_ssubset hbs) y hy
    refine ⟨t,ht.trans (erase_subset _ _),htm,r,hr,fun i => (he i).trans ?_⟩
    rw [sum_erase_eq_sub hbs,show y b = 0 by simp [y,hbz.ne'],zero_mul,sub_zero]
    simp only [y,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,hz,mul_zero,sub_zero]

/-- A common scale, followed by rounding down, preserves all strict signs. -/
theorem integerize {I : Type} [Finite I] [Nonempty I] (f : B → I → ℝ)
    (s : Finset B) (a : B → ℝ) (ha : ∀ b ∈ s, 0 ≤ a b)
    (hp : ∀ i, 0 < ∑ b ∈ s, a b * f b i) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N → ∀ i, 0 < ∑ b ∈ s, (⌊(N : ℝ) * a b⌋₊ : ℝ) * f b i := by
  let _ := Fintype.ofFinite I
  let cost (i : I) := ∑ b ∈ s, |f b i|
  let gain (i : I) := ∑ b ∈ s, a b * f b i
  obtain ⟨j,_,hmax⟩ := exists_max_image univ (fun i => cost i / gain i) univ_nonempty
  obtain ⟨M,hM⟩ := exists_nat_gt (cost j / gain j)
  refine ⟨M,fun N hn i => ?_⟩
  have hN := hM.trans_le (show (M : ℝ) ≤ N by exact_mod_cast hn)
  have hi : cost i < N * gain i :=
    (div_lt_iff₀ (hp i)).mp ((hmax i (mem_univ i)).trans_lt hN)
  have hb (b) (h : b ∈ s) :
      (N : ℝ) * (a b * f b i) - |f b i| ≤ (⌊(N : ℝ) * a b⌋₊ : ℝ) * f b i := by
    have lo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (ha b h))
    have up := Nat.lt_floor_add_one ((N : ℝ) * a b)
    rcases le_total 0 (f b i) with h'|h'
    · rw [abs_of_nonneg h']
      linarith only [mul_le_mul_of_nonneg_right up.le h']
    rw [abs_of_nonpos h']
    linarith only [mul_le_mul_of_nonpos_right lo h',h']
  apply lt_of_lt_of_le _ (sum_le_sum hb)
  rw [sum_sub_distrib,← mul_sum]
  exact sub_pos.mpr hi

abbrev Report (k n : ℕ) := Fin k ↪ Fin n

def Uses (σ : Profile k n) (m : ℕ) : Prop :=
  ∃ s : Finset (Report k n), s.card ≤ m ∧ ∀ i, σ.report i ∈ s

variable {v} {g : Report k n → Fin m → ℝ}

def Pass (σ : Profile k n) (g : Report k n → Fin m → ℝ) : Prop :=
  ∀ i, 0 < ∑ j, g (σ.report j) i

/-- Realize integer counts by an actual nonempty electorate. -/
theorem realize [NeZero m] (s : Finset (Report k n)) (hs : s.card ≤ m)
    (a : Report k n → ℕ) (ha : ∀ i, 0 < ∑ b ∈ s, (a b : ℝ) * g b i) :
    ∃ σ : Profile k n, Uses σ m ∧ Pass σ g := by
  classical
  let V := Σ b : s, Fin (a b)
  have h (i) : 0 < ∑ j : V, g j.1 i := by
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← attach_eq_univ, sum_attach s (fun b => (a b : ℝ) * g b i)]
    exact ha i
  have : Nonempty V := by
    by_contra! he
    have hh := h 0
    simp at hh
  let σ : Profile k n := {voters := V, report := fun j => j.1}
  exact ⟨σ,⟨s,hs,fun i => i.1.property⟩,h⟩

theorem build [NeZero m] (h : ¬ ∃ p, Blocker g p) :
    ∃ σ : Profile k n, Uses σ m ∧ Pass σ g := by
  classical
  obtain ⟨a,ha,hp⟩ := mix g h
  obtain ⟨s,_,hs,y,hy,he⟩ := compress g univ a (fun b _ => ha b)
  obtain ⟨N,hN⟩ := integerize g s y hy (fun i => (hp i).trans_eq (he i).symm)
  exact realize s hs (fun b => ⌊(N : ℝ) * y b⌋₊) (hN N le_rfl)

theorem sound {σ : Profile k n} (h : Pass σ g) : ¬ ∃ p, Blocker g p := by
  rintro ⟨p,hp,hs,hb⟩
  obtain ⟨j,hj⟩ : ∃ j, 0 < p j := by
    by_contra! h'
    have ht := sum_nonpos (s := univ) (fun i _ => h' i)
    linarith
  have he : 0 < ∑ i, p i * ∑ j, g (σ.report j) i :=
    sum_pos' (fun i _ => mul_nonneg (hp i) (h i).le) ⟨j,mem_univ j,mul_pos hj (h j)⟩
  simp_rw [mul_sum] at he
  rw [sum_comm] at he
  exact he.not_ge (sum_nonpos fun j _ => hb (σ.report j))

/-- Strict feasibility for an arbitrary finite menu of tests on a shared profile. -/
theorem alternative [NeZero m] :
    (∃ σ : Profile k n, Pass σ g) ↔ ¬ ∃ p, Blocker g p := by
  refine ⟨fun ⟨_,h⟩ => sound h,fun h => ?_⟩
  obtain ⟨σ,_,hp⟩ := build h
  exact ⟨σ,hp⟩

end TopKVoting.Ballots
