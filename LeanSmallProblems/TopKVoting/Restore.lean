module

public import LeanSmallProblems.TopKVoting.Fold

/-! # Exact reconstruction when the entire suffix table is given -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Fold
open Paper Biased TwoOmissions Cycles Linear

variable {k n : ℕ} {σ : Profile k n} {u x y l : Fin n → ℝ} {d : σ.voters → ℝ}
  {z : σ.voters → Fin n → ℝ}

/-- A strict jump, including a leaf (an omitted name). -/
def locked (σ : Profile k n) (z : σ.voters → Fin n → ℝ) (i : σ.voters) (a : Fin n) :=
  ∀ b, Above (σ.report i) a b → z i a < z i b

open Classical in
def limitAt (σ : Profile k n) (d : σ.voters → ℝ) (z : σ.voters → Fin n → ℝ)
    (i : σ.voters) (a : Fin n) :=
  if locked σ z i a then z i a else z i a + d i

def restore (σ : Profile k n) (u : Fin n → ℝ) (d : σ.voters → ℝ)
    (z : σ.voters → Fin n → ℝ) (a : Fin n) :=
  min (u a) (univ.inf' univ_nonempty fun i => limitAt σ d z i a)

lemma pin (σ : Profile k n) (x : Fin n → ℝ) (i : σ.voters) (w : Fin n) :
    ∃ a, tailAt σ i w a ∧ locked σ (gains σ x) i a ∧ gains σ x i a ≤ gains σ x i w := by
  classical
  let S := univ.filter fun a => tailAt σ i w a ∧ gains σ x i a ≤ gains σ x i w
  have ne : S.Nonempty := ⟨w,mem_filter.mpr ⟨mem_univ _,Or.inl rfl,le_rfl⟩⟩
  obtain ⟨a,ha,hm⟩ := exists_max_image S (rank σ.report i) ne
  obtain ⟨h,e⟩ := (mem_filter.mp ha).2
  refine ⟨a,h,?_,e⟩
  intro b hb
  by_contra! hn
  apply ((lt_rank i).mpr hb).not_ge
  apply hm
  refine mem_filter.mpr ⟨mem_univ _,Or.inr ?_,hn.trans e⟩
  rcases h with h|h
  · rwa [h]
  exact (lt_rank i).mp (((lt_rank i).mpr h).trans ((lt_rank i).mpr hb))

lemma locked_value {i : σ.voters} {a : Fin n} (h : locked σ (gains σ x) i a) :
    x a = gains σ x i a := by
  obtain ⟨b,hb,e⟩ := least σ x i a
  rcases hb with eq|hb
  · exact (congrArg x eq).trans e.symm
  exact False.elim ((h b hb).not_ge ((suffix_le (x := x) (w := b) (Or.inl rfl)).trans_eq e.symm))

variable [NeZero n]

lemma upper_bound (hx : x ≤ u) (σ : Profile k n) :
    x ≤ restore σ u (drops σ x) (gains σ x) := by
  classical
  intro a
  unfold restore
  refine le_min (hx a) ?_
  apply le_inf'
  intro i _
  unfold limitAt
  split
  next h => exact (locked_value h).le
  exact sub_le_iff_le_add'.mp (suffix_gap _)

omit [NeZero n] in
lemma point_cap (σ : Profile k n) (u : Fin n → ℝ) (d : σ.voters → ℝ)
    (z : σ.voters → Fin n → ℝ) (i : σ.voters) (a : Fin n) :
    restore σ u d z a ≤ limitAt σ d z i a :=
  (min_le_right _ _).trans (inf'_le _ (mem_univ i))

omit [NeZero n] in
lemma gains_eq (hlo : ∀ i a, gains σ x i a ≤ y a)
    (hhi : y ≤ restore σ u d (gains σ x)) : gains σ y = gains σ x := by
  classical
  funext i w
  obtain ⟨a,ha,h,e⟩ := pin σ x i w
  refine le_antisymm ((suffix_le ha).trans ((hhi a).trans
    ((point_cap _ _ _ _ i a).trans ?_))) ?_
  · simpa [limitAt,h] using e
  unfold gains suffix
  apply le_inf'
  intro b hb
  apply le_trans _ (hlo i b)
  rcases (mem_filter.mp hb).2 with he|he
  · rw [he]; exact le_rfl
  exact Flow.suffix_mono i he

/-- Every drop must bind at some coordinate. The coordinate can depend on the ballot. -/
def Hits (σ : Profile k n) (d : σ.voters → ℝ) (z : σ.voters → Fin n → ℝ)
    (x : Fin n → ℝ) := ∀ i, ∃ a, x a = z i a + d i

lemma touches (σ : Profile k n) (x : Fin n → ℝ) : Hits σ (drops σ x) (gains σ x) x := by
  intro i
  obtain ⟨a,b,h,e⟩ := attain σ x i
  have he : gains σ x i a ≤ x b := suffix_le h
  have hg : x a - gains σ x i a ≤ drops σ x i := suffix_gap _
  exact ⟨a,by linarith⟩

lemma restore_exact (hx : x ≤ u) (σ : Profile k n) :
    let y := restore σ u (drops σ x) (gains σ x)
    y ≤ u ∧ drops σ y = drops σ x ∧ gains σ y = gains σ x := by
  classical
  intro y
  have hxy : x ≤ y := upper_bound hx σ
  have he : gains σ y = gains σ x :=
    gains_eq (fun i a => (suffix_le (Or.inl rfl)).trans (hxy a)) (u := u) (d := drops σ x) le_rfl
  have h (i a) : y a ≤ gains σ x i a + drops σ x i := by
    apply le_trans (point_cap σ u (drops σ x) (gains σ x) i a)
    unfold limitAt
    split
    · exact le_add_of_nonneg_right (drops_nonneg σ x i)
    exact le_rfl
  refine ⟨fun a => min_le_left _ _,le_antisymm ?_ ?_,he⟩
  · intro i
    apply (drop_iff (drops_nonneg σ x) i).mpr
    intro a b hab
    have hb : gains σ x i a ≤ y b := (suffix_le (Or.inr hab)).trans (hxy b)
    linarith [h i a]
  intro i
  obtain ⟨a,ha⟩ := touches σ x i
  have hg : y a - gains σ y i a ≤ drops σ y i := suffix_gap _
  rw [he] at hg
  linarith [hxy a]

/-- One explicit test with no search for names or paths, even for inconsistent input. -/
theorem full_iff :
    (∃ x, l ≤ x ∧ x ≤ u ∧ drops σ x = d ∧ gains σ x = z) ↔
    let y := restore σ u d z
    l ≤ y ∧ drops σ y = d ∧ gains σ y = z := by
  constructor
  · rintro ⟨x,hl,hu,rfl,rfl⟩
    exact ⟨hl.trans (upper_bound hu σ),(restore_exact hu σ).2⟩
  exact fun h => ⟨_,h.1,fun a => min_le_left _ _,h.2⟩

/-- The entire fibre consists of a box with one hitting condition per ballot. -/
theorem fibre (hx : x ≤ u) :
    (y ≤ u ∧ drops σ y = drops σ x ∧ gains σ y = gains σ x) ↔
    (∀ i a, gains σ x i a ≤ y a) ∧ y ≤ restore σ u (drops σ x) (gains σ x) ∧
      Hits σ (drops σ x) (gains σ x) y := by
  constructor
  · rintro ⟨hy,hd,hz⟩
    rw [← hd,← hz]
    exact ⟨fun _ _ => suffix_le (Or.inl rfl),upper_bound hy σ,touches σ y⟩
  rintro ⟨hl,hu,hit⟩
  have he := gains_eq hl hu
  have hh := restore_exact hx σ
  refine ⟨hu.trans hh.1,le_antisymm ?_ ?_,he⟩
  · intro i
    obtain ⟨a,ha⟩ := touches σ y i
    rw [he] at ha
    have hg : restore σ u (drops σ x) (gains σ x) a -
        gains σ (restore σ u (drops σ x) (gains σ x)) i a ≤
        drops σ (restore σ u (drops σ x) (gains σ x)) i := suffix_gap _
    rw [hh.2.2,hh.2.1] at hg
    linarith [hu a]
  intro i
  obtain ⟨a,ha⟩ := hit i
  have hg : y a - gains σ y i a ≤ drops σ y i := suffix_gap _
  rw [he] at hg
  linarith

end TopKVoting.Fold
