module

public import LeanSmallProblems.TopKVoting.Subset

/-!
# Prices on a subset of the candidates

When at most m-1 names can be omitted, the first reported member of any
m-set bounds all scores whose winners and a zero per row are in that set.
With exactly m-1 omissions the bound describes the full strict joint
feasibility region if radii outside the set may be chosen freely.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Price
open Paper Biased Ballots Simultaneous TwoOmissions

variable {n m k t : ℕ} {s : Fin m ↪ Fin n} {w : Fin t → Fin m}
  {y : Fin t → Fin m → ℝ} {x : Fin t → Fin n → ℝ} {l : Fin t → ℝ}

/-- Score bounds indexed by the first reported member of the subset. -/
def first (w : Fin t → Fin m) (y : Fin t → Fin m → ℝ) (l : Fin t → ℝ)
    (a : Fin m) (i : Fin t) : ℝ :=
  (if w i = a then 0 else y i (w i)) - l i * y i a

lemma lead (s : Fin m ↪ Fin n) (h : n < k + m) (b : Report k n) :
    ∃ a, ∀ j, a = j ∨ Above b (s a) (s j) := by
  let U := univ.filter fun i => b i ∈ univ.map s
  have hn : U.Nonempty := by
    by_contra he
    have sub : univ.map b ⊆ (univ.map s)ᶜ := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_compl.mpr fun hm => he ⟨i,mem_filter.mpr ⟨hi,hm⟩⟩
    have hc := card_le_card sub
    simp [card_compl] at hc
    have := Fintype.card_le_of_injective s s.injective
    simp at this
    omega
  obtain ⟨i,hi,hmin⟩ := exists_min_image U id hn
  obtain ⟨a,ha,ea⟩ := mem_map.mp (mem_filter.mp hi).2
  refine ⟨a,fun j => ?_⟩
  by_cases he : a = j
  · exact Or.inl he
  refine Or.inr ⟨i,ea.symm,?_⟩
  by_cases hx : ∃ r, b r = s j
  · obtain ⟨r,er⟩ := hx
    have hr : r ∈ U := mem_filter.mpr ⟨mem_univ _,mem_map.mpr ⟨j,mem_univ _,er.symm⟩⟩
    exact Or.inl ⟨r,er,lt_of_le_of_ne (hmin r hr)
      (fun e => he (s.injective (ea.trans ((congrArg b e).trans er))))⟩
  · exact Or.inr hx

variable [NeZero n]

lemma bound (h : n < k + m) (hl : ∀ i, 0 ≤ l i)
    (hz : ∀ i, ∃ j, y i j = 0) (he : ∀ i j, x i (s j) = y i j) (b : Report k n) :
    ∃ a, ∀ i, scores (s ∘ w) x l b i ≤ first w y l a i := by
  obtain ⟨a,ha⟩ := lead s h b
  refine ⟨a,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hz i
  have hd : y i a ≤ inversion b (x i) := by
    rcases ha j with rfl|hab
    · rw [hj]; exact le_max_left _ _
    · simpa [he,hj] using inversion_ge (x := x i) hab
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left hd (hl i))
  change suffix b (x i) (s (w i)) ≤ _
  split
  next e =>
    rw [e,← hj,← he]
    exact suffix_le ((ha j).imp_left (congrArg s))
  next => rw [← he]; exact suffix_le (.inl rfl)

theorem lift (h : n < k + m) (hl : ∀ i, 0 ≤ l i)
    (hz : ∀ i, ∃ j, y i j = 0) (he : ∀ i j, x i (s j) = y i j)
    {p : Fin t → ℝ} (hp : Blocker (first w y l) p) :
    Blocker (scores (k := k) (s ∘ w) x l) p := by
  refine ⟨hp.1,hp.2.1,fun b => ?_⟩
  obtain ⟨a,ha⟩ := bound h hl hz he (w := w) b
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hp.1 i)).trans (hp.2.2 a)

omit [NeZero n] in
lemma isolate (s : Fin m ↪ Fin n) (h : n + 1 = k + m) (a : Fin m) :
    ∃ b : Report k n, ∀ i j, b i = s j → a = j := by
  let U := insert (s a) (univ.map s)ᶜ
  have hn : s a ∉ (univ.map s)ᶜ := notMem_compl.mpr (mem_map.mpr ⟨a,mem_univ _,rfl⟩)
  have hc : Fintype.card U = k := by
    rw [Fintype.card_coe,show U = _ from rfl,card_insert_of_notMem hn,card_compl,
      card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
    have := Fintype.card_le_of_injective s s.injective
    simp at this
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U)),fun i j he => ?_⟩
  have hj : s j ∈ U := he ▸ (e i).property
  rcases mem_insert.mp hj with h'|h'
  · exact s.injective h'.symm
  · exact (mem_compl.mp h' (mem_map.mpr ⟨j,mem_univ _,rfl⟩)).elim

/-- The isolating ballots give the reverse inequality. It needs only
nonnegativity, even if the given submatrix has a row without a zero. -/
lemma attain (s : Fin m ↪ Fin n) (h : n + 1 = k + m) (hl : ∀ i, 0 ≤ l i)
    (hy : ∀ i j, 0 ≤ y i j) (a : Fin m) :
    ∃ b : Report k n, ∀ i, first w y l a i ≤ scores (s ∘ w) (pad s y) l b i := by
  classical
  obtain ⟨b,hb⟩ := isolate s h a
  refine ⟨b,fun i => ?_⟩
  have small (r : Fin k) : pad s y i (b r) ≤ y i a := by
    by_cases he : ∃ j, s j = b r
    · obtain ⟨j,hj⟩ := he
      rw [← hj,pad_eq,hb r j hj.symm]
    · unfold pad Function.extend
      rw [dite_eq_right he]
      exact hy i a
  have hd : inversion b (pad s y i) ≤ y i a := by
    apply max_le (hy i a)
    apply sup'_le
    rintro ⟨u,v⟩ _
    simp only
    split
    next hu =>
      obtain ⟨r,rfl,_⟩ := hu
      exact (sub_le_self _ (pad_nn s hy i v)).trans (small r)
    next => exact hy i a
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left hd (hl i))
  apply le_inf'
  intro z hz
  split
  next => exact pad_nn s hy i z
  next he =>
    rcases (mem_filter.mp hz).2 with hz'|⟨r,hr,_⟩
    · rw [← hz',Function.comp_apply,pad_eq]
    · exact (he (hb r (w i) hr).symm).elim

theorem pad_iff (s : Fin m ↪ Fin n) (h : n + 1 = k + m) (hl : ∀ i, 0 ≤ l i)
    (hy : ∀ i j, 0 ≤ y i j) (hz : ∀ i, ∃ j, y i j = 0) (p : Fin t → ℝ) :
    Blocker (scores (k := k) (s ∘ w) (pad s y) l) p ↔ Blocker (first w y l) p := by
  refine ⟨fun hp => ⟨hp.1,hp.2.1,fun a => ?_⟩,lift (by omega) hl hz (pad_eq s y)⟩
  obtain ⟨b,hb⟩ := attain (w := w) s h hl hy a
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp.1 i)).trans (hp.2.2 b)

/-- Exact joint feasibility for any number of tests with free outside radii. -/
theorem possible [NeZero t] (s : Fin m ↪ Fin n) (h : n + 1 = k + m)
    (hl : ∀ i, 0 ≤ l i) (hy : ∀ i j, 0 ≤ y i j) (hz : ∀ i, ∃ j, y i j = 0) :
    (∃ x : Fin t → Fin n → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ i j, x i (s j) = y i j) ∧
      ∃ σ : Profile k n, All σ (s ∘ w) x l) ↔ ¬ ∃ p, Blocker (first w y l) p := by
  constructor
  · rintro ⟨x,hx,he,hσ⟩ ⟨p,hp⟩
    exact (Simultaneous.possible hl hx).mp hσ ⟨p,lift (by omega) hl hz he hp⟩
  · intro hf
    refine ⟨pad s y,pad_nn s hy,pad_eq s y,(Simultaneous.possible hl (pad_nn s hy)).mpr ?_⟩
    rintro ⟨p,hp⟩
    exact hf ⟨p,(pad_iff s h hl hy hz p).mp hp⟩

omit [NeZero n] in
/-- Extend the test weights by zero. No interference from the other attacks. -/
theorem extend {B : Type} (s : Fin m ↪ Fin n) {g : B → Fin n → ℝ} {p : Fin m → ℝ}
    (hp : Blocker (fun b => g b ∘ s) p) :
    Blocker g (Function.extend s p (fun _ => 0)) := by
  classical
  let q := Function.extend s p (fun _ => 0)
  have aux (f : Fin n → ℝ) : ∑ i, q i * f i = ∑ j, p j * f (s j) := by
    have e (i) (hi : i ∉ univ.map s) : q i = 0 := by
      have h : ¬ ∃ j, s j = i := fun ⟨j,hj⟩ => hi (mem_map.mpr ⟨j,mem_univ _,hj⟩)
      unfold q Function.extend
      rw [dite_eq_right h]
    rw [← sum_subset (subset_univ (univ.map s)) (f := fun i => q i * f i)
      (fun i _ hi => by rw [e i hi,zero_mul]),sum_map]
    exact sum_congr rfl fun i _ => by rw [show q (s i) = p i from s.injective.extend_apply _ _ _]
  refine ⟨fun i => ?_,?_,fun b => (aux (g b)).trans_le (hp.2.2 b)⟩
  · unfold Function.extend
    split
    · exact hp.1 _
    · exact le_rfl
  · simpa only [mul_one,hp.2.1] using aux (fun _ => 1)

/-- For a set of arbitrary size, inverse diagonal prices work when every
column has enough normalized radius. At most m-1 names may be missing. -/
theorem columns [NeZero m] {L : ℝ} (s : Fin m ↪ Fin n) (hk : n < k + m) (hl : 0 ≤ L)
    {x : Fin n → Fin n → ℝ} (hd : ∀ i, 0 < x (s i) (s i))
    (hz : ∀ i, ∃ j, x (s i) (s j) = 0)
    (hc : ∀ a, (m : ℝ) - 1 ≤ L * ∑ i, x (s i) (s a) / x (s i) (s i)) :
    Blocker (scores (k := k) id x (fun _ => L))
      (Function.extend s (fun i => (x (s i) (s i))⁻¹ / ∑ j, (x (s j) (s j))⁻¹)
        (fun _ => 0)) := by
  classical
  let y := fun i j => x (s i) (s j)
  let p := fun i => (x (s i) (s i))⁻¹
  have pos (i) : 0 < p i := inv_pos.mpr (hd i)
  have ps := sum_pos (s := univ) (fun i _ => pos i) univ_nonempty
  apply extend
  apply lift (k := k) (s := s) (y := y) (w := id) (x := x ∘ s) hk
    (fun _ => hl) hz (fun _ _ => rfl)
  refine ⟨fun i => div_nonneg (pos i).le ps.le,?_,fun a => ?_⟩
  · exact (sum_div _ _ _).symm.trans (div_self ps.ne')
  · have key (i) : p i * first id y (fun _ => L) a i =
        (1 - (if i = a then 1 else 0)) - L * (x (s i) (s a) / x (s i) (s i)) := by
      unfold first p y
      simp only [id_eq,mul_sub,div_eq_mul_inv]
      by_cases e : i = a
      · subst i; simp; ring
      · rw [ite_eq_right e,ite_eq_right e,inv_mul_cancel₀ (hd i).ne']
        ring
    change ∑ i, p i / (∑ j, p j) * first id y (fun _ => L) a i ≤ 0
    simp_rw [div_mul_eq_mul_div,← sum_div,key]
    apply div_nonpos_of_nonpos_of_nonneg _ ps.le
    rw [sum_sub_distrib,sum_sub_distrib,← mul_sum]
    simpa using sub_nonpos.mpr (hc a)

namespace Triple

variable {L u v z : ℝ}

def rows (u v z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1,u,0],![0,1,v],![z,0,1]]

def game (L u v z : ℝ) := first id (rows u v z) (fun _ => L)

def raw (L a b : ℝ) := (1 + L) * (1 + L - L * a) + L ^ 2 * a * b

def weights (L u v z : ℝ) : Fin 3 → ℝ := ![raw L z v,raw L u z,raw L v u]

def mix (L u v z : ℝ) : Fin 3 → ℝ := ![raw L u v,raw L v z,raw L z u]

def gap (L u v z : ℝ) := L ^ 3 - 3 * L - 2 +
    L * (1 + L) * (u + v + z) - L ^ 2 * (u * v + v * z + z * u) + L ^ 3 * u * v * z

lemma positive (hl : 0 ≤ L) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    0 < raw L a b := by
  have hp : 0 < 1 + L - L * a := by nlinarith [ha.2]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hp)
    (mul_nonneg (mul_nonneg (sq_nonneg _) ha.1) hb.1)

lemma left (L u v z : ℝ) (a : Fin 3) :
    ∑ i, weights L u v z i * game L u v z a i = -gap L u v z := by
  fin_cases a <;> simp [Fin.sum_univ_succ,weights,game,first,rows,raw,gap] <;> ring

lemma right (L u v z : ℝ) (i : Fin 3) :
    ∑ a, mix L u v z a * game L u v z a i = -gap L u v z := by
  fin_cases i <;> simp [Fin.sum_univ_succ,mix,game,first,rows,raw,gap] <;> ring

theorem price (hl : 0 ≤ L) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) (hg : 0 ≤ gap L u v z) :
    Blocker (game L u v z) (fun i => weights L u v z i / ∑ j, weights L u v z j) := by
  have pos (i) : 0 < weights L u v z i := by
    fin_cases i
    · exact positive hl hz hv
    · exact positive hl hu hz
    · exact positive hl hv hu
  have ps := sum_pos (s := univ) (fun i _ => pos i) univ_nonempty
  refine ⟨fun i => div_nonneg (pos i).le ps.le,?_,fun a => ?_⟩
  · rw [← sum_div,div_self ps.ne']
  · simp_rw [div_mul_eq_mul_div,← sum_div,left]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg) ps.le

theorem criterion (hl : 0 ≤ L) (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∃ p, Blocker (game L u v z) p) ↔ 0 ≤ gap L u v z := by
  refine ⟨?_,fun hg => ⟨_,price hl hu hv hz hg⟩⟩
  rintro ⟨p,hp⟩
  have pos (i) : 0 < mix L u v z i := by
    fin_cases i
    · exact positive hl hu hv
    · exact positive hl hv hz
    · exact positive hl hz hu
  have h := sum_nonpos (s := univ) fun a _ =>
    mul_nonpos_of_nonneg_of_nonpos (pos a).le (hp.2.2 a)
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  simp_rw [mul_left_comm (mix L u v z _) (p _),← mul_sum,right,← sum_mul,hp.2.1,one_mul] at h
  exact neg_nonpos.mp h

lemma polar_boundary (L : ℝ) : gap L 0 1 1 = L ^ 3 + L ^ 2 - L - 2 := by
  unfold gap
  ring

lemma legal_rows (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    (∀ i j, 0 ≤ rows u v z i j) ∧ (∀ i, ∃ j, rows u v z i j = 0) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [rows,hu,hv,hz]
  · intro i
    fin_cases i
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

/-- The sign test is exact if the other entries are free, for every n.
Only the three displayed winners are attacked. -/
theorem local_iff (s : Fin 3 ↪ Fin n) (hk : k + 2 = n) (hl : 0 ≤ L)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∃ x : Fin 3 → Fin n → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ i j, x i (s j) = rows u v z i j) ∧
      ∃ σ : Profile k n, All σ s x (fun _ => L)) ↔ gap L u v z < 0 := by
  obtain ⟨h₁,h₂⟩ := legal_rows hu.1 hv.1 hz.1
  exact (possible (k := k) (w := id) s (by omega) (fun _ => hl) h₁ h₂).trans
    ((not_congr (criterion hl hu hv hz)).trans not_le)

/-- Closed-form prices for the full matrix. All other rows and columns
may be chosen arbitrarily. -/
theorem full (s : Fin 3 ↪ Fin n) (hk : n ≤ k + 2) (hl : 0 ≤ L)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    {x : Fin n → Fin n → ℝ} (he : ∀ i j, x (s i) (s j) = rows u v z i j)
    (hg : 0 ≤ gap L u v z) :
    Blocker (scores (k := k) id x (fun _ => L))
      (Function.extend s (fun i => weights L u v z i / ∑ j, weights L u v z j) (fun _ => 0)) := by
  apply extend
  exact lift (x := x ∘ s) (w := id) (s := s) (k := k) (by omega)
    (fun _ => hl) (legal_rows hu.1 hv.1 hz.1).2 he (price hl hu hv hz hg)

end Triple
end TopKVoting.Price
