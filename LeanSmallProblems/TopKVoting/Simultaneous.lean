module

public import LeanSmallProblems.TopKVoting.Image
public import LeanSmallProblems.TopKVoting.Many

/-! # One electorate for all biased attacks -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Simultaneous
open Paper Biased Ballots

variable {k n m : ℕ} [NeZero n] {σ : Profile k n} {L : ℝ}

def scores (w : Fin m → Fin n) (x : Fin m → Fin n → ℝ) (l : Fin m → ℝ)
    (b : Report k n) (j : Fin m) := suffix b (x j) (w j) - l j * inversion b (x j)

def All (σ : Profile k n) (w : Fin m → Fin n) (x : Fin m → Fin n → ℝ)
    (l : Fin m → ℝ) : Prop :=
  ∀ j, ENNReal.ofReal (1 + 2 * l j) < value σ (x j) (w j)

variable {w : Fin m → Fin n} {x : Fin m → Fin n → ℝ} {l : Fin m → ℝ}

lemma pass_iff (hl : ∀ j, 0 ≤ l j) (hx : ∀ j a, 0 ≤ x j a) :
    Pass σ (scores w x l) ↔ All σ w x l := by
  apply forall_congr'
  intro j
  rw [← not_le (a := value σ (x j) (w j)),Joint.test (hl j) (hx j),not_le]
  unfold Joint.margin TwoOmissions.share
  rw [lt_div_iff₀ (by positivity),zero_mul]
  rfl

/-- The exact joint range of strict tests with prescribed attacks. -/
theorem possible [NeZero m] (hl : ∀ j, 0 ≤ l j) (hx : ∀ j a, 0 ≤ x j a) :
    (∃ σ : Profile k n, All σ w x l) ↔
    ¬ ∃ p, Blocker (scores (k := k) w x l) p := by
  simp_rw [← pass_iff hl hx]
  exact alternative

theorem sparse [NeZero m] (hl : ∀ j, 0 ≤ l j) (hx : ∀ j a, 0 ≤ x j a)
    (h : ¬ ∃ p, Blocker (scores (k := k) w x l) p) :
    ∃ σ : Profile k n, Uses σ m ∧ All σ w x l := by
  obtain ⟨τ,hu,hp⟩ := build h
  exact ⟨τ,hu,(pass_iff hl hx).mp hp⟩

/-- Positive margins survive on every sufficiently fine common integer grid. -/
lemma grid (σ : Profile k n) (w : Fin n) {x : Fin n → ℝ} (hl : 0 ≤ L)
    (hx : ∀ i, 0 ≤ x i) (h : ENNReal.ofReal (1 + 2 * L) < value σ x w) :
    ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
      ENNReal.ofReal (1 + 2 * L) < value σ (fun i => (⌊(N : ℝ) * x i⌋₊ : ℝ)) w := by
  classical
  let I := ∀ i, Joint.Move (σ.report i) w
  obtain ⟨u,_⟩ := Joint.active (σ := σ) (L := L) (w := w) x
  have : Nonempty I := ⟨u⟩
  have hp : 0 < Joint.margin σ L w x := by
    exact lt_of_not_ge (mt (Joint.test hl hx).mpr h.not_ge)
  have hg (b : I) : 0 < ∑ i, x i * Joint.row σ L w b i := by
    simp_rw [mul_comm (x _)]
    exact hp.trans_le ((Joint.row_price hl b).2 x)
  obtain ⟨M,hM⟩ := integerize (fun i (b : I) => Joint.row σ L w b i) univ x
    (fun i _ => hx i) hg
  refine ⟨M,fun N hN => ?_⟩
  let y (i) : ℝ := ⌊(N : ℝ) * x i⌋₊
  obtain ⟨b,hb⟩ := Joint.active (σ := σ) (L := L) (w := w) y
  apply lt_of_not_ge
  intro he
  have hm := (Joint.test (σ := σ) (w := w) hl (show ∀ i, 0 ≤ y i from
    fun _ => Nat.cast_nonneg _)).mp he
  rw [hb] at hm
  simp_rw [mul_comm (Joint.row σ L w b _)] at hm
  exact (hM N hN b).not_ge hm

/-- All tests use a single scale, retaining shared coordinates and exactly
the same zero sets, even between different tests. -/
theorem integers [NeZero m] (hl : ∀ j, 0 ≤ l j) (hx : ∀ j a, 0 ≤ x j a)
    (h : All σ w x l) :
    ∃ N : ℕ, let y := fun j a => ⌊(N : ℝ) * x j a⌋₊
             (∀ j a, y j a = 0 ↔ x j a = 0) ∧
             All σ w (fun j a => (y j a : ℝ)) l := by
  choose M hM using fun j => grid σ (w j) (hl j) (hx j) (h j)
  let c (p : Fin m × Fin n) := max (M p.1 : ℝ) (1 / x p.1 p.2)
  obtain ⟨p,_,hp⟩ := exists_max_image univ c univ_nonempty
  obtain ⟨N,hN⟩ := exists_nat_gt (c p)
  have hb (j a) : max (M j : ℝ) (1 / x j a) < N := (hp (j,a) (mem_univ _)).trans_lt hN
  refine ⟨N,fun j a => ?_,fun j => hM j N ?_⟩
  · by_cases he : x j a = 0
    · simp [he]
    have hg := (div_lt_iff₀ ((hx j a).lt_of_ne (Ne.symm he))).mp (max_lt_iff.mp (hb j a)).2
    exact iff_of_false (Nat.floor_pos.mpr hg.le).ne' he
  exact_mod_cast (max_lt_iff.mp (hb j 0)).1.le

/-- A single integer radius row is assigned to each possible winner. -/
def legal (y : Fin n → Fin n → ℕ) := ∀ i, ∃ a, y i a = 0

def table (k : ℕ) (L : ℝ) (y : Fin n → Fin n → ℕ) : Report k n → Fin n → ℝ :=
  scores id (fun j a => (y j a : ℝ)) (fun _ => L)

/-- Finite minima allow the strict quantifier to pass through the infimum. -/
lemma beats {D : ENNReal} {f : Fin n → ENNReal} :
    D < ⨅ i, f i ↔ ∀ i, D < f i := by
  refine ⟨fun h i => h.trans_le (iInf_le _ _),fun h => ?_⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  exact (h i).trans_le (le_iInf fun j => hi j (mem_univ _))

/-- A real witness against every winner has a common integer replacement,
and an electorate with at most n distinct ballots. -/
theorem reduce {x : Fin n → Fin n → ℝ} (hl : 0 ≤ L)
    (h : All σ id x (fun _ => L)) (hx : ∀ j a, 0 ≤ x j a) :
    ∃ y : Fin n → Fin n → ℕ, (∀ j a, y j a = 0 ↔ x j a = 0) ∧
      (¬ ∃ p, Blocker (table k L y) p) ∧
      ∃ τ : Profile k n, Uses τ n ∧ All τ id (fun j a => (y j a : ℝ)) (fun _ => L) := by
  obtain ⟨N,hz,hy⟩ := integers (fun _ => hl) hx h
  let y := fun j a => ⌊(N : ℝ) * x j a⌋₊
  have hn : ∀ j a, 0 ≤ (y j a : ℝ) := fun _ _ => Nat.cast_nonneg _
  have hp : ¬ ∃ p, Blocker (table k L y) p :=
    sound ((pass_iff (fun _ => hl) hn).mpr hy)
  exact ⟨y,hz,hp,sparse (fun _ => hl) hn hp⟩

theorem strict (k : ℕ) (hl : 0 ≤ L) :
    ENNReal.ofReal (1 + 2 * L) < Biased.W k n ↔
      ∃ y : Fin n → Fin n → ℕ, legal y ∧ ¬ ∃ p, Blocker (table k L y) p := by
  unfold Biased.W
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨τ,hτ⟩
    rw [beats] at hτ
    simp only [Biased.worst,lt_iSup_iff] at hτ
    choose a ha hz ht using hτ
    obtain ⟨y,hy,hp,_⟩ := reduce (σ := τ) hl ht ha
    exact ⟨y,fun j => (hz j).imp fun i hi => (hy j i).mpr hi,hp⟩
  rintro ⟨y,hy,hp⟩
  obtain ⟨τ,_,hτ⟩ := sparse (w := id) (l := fun _ => L) (k := k)
    (fun _ => hl) (x := fun j a => (y j a : ℝ)) (fun _ _ => Nat.cast_nonneg _) hp
  refine ⟨τ,beats.mpr fun j => ?_⟩
  simp only [Biased.worst,lt_iSup_iff]
  exact ⟨fun a => (y j a : ℝ),fun _ => Nat.cast_nonneg _,
    (hy j).imp fun i hi => by simp [hi],hτ j⟩

/-- The same strict alternative with at least r zero coordinates per row. -/
theorem many (k r : ℕ) (hl : 0 ≤ L) :
    ENNReal.ofReal (1 + 2 * L) < Many.W k n r ↔
      ∃ y : Fin n → Fin n → ℕ, (∀ j, ∃ Z : Finset (Fin n), r ≤ Z.card ∧
        ∀ a ∈ Z, y j a = 0) ∧ ¬ ∃ p, Blocker (table k L y) p := by
  unfold Many.W
  rw [lt_iSup_iff]
  constructor
  · rintro ⟨τ,hτ⟩
    rw [beats] at hτ
    simp only [lt_iSup_iff] at hτ
    choose Z hc a ha hz ht using hτ
    obtain ⟨y,hy,hp,_⟩ := reduce (σ := τ) hl ht ha
    exact ⟨y,fun j => ⟨Z j,hc j,fun b hb => (hy j b).mpr (hz j b hb)⟩,hp⟩
  rintro ⟨y,hy,hp⟩
  obtain ⟨τ,_,hτ⟩ := sparse (w := id) (l := fun _ => L) (k := k)
    (fun _ => hl) (x := fun j a => (y j a : ℝ)) (fun _ _ => Nat.cast_nonneg _) hp
  refine ⟨τ,beats.mpr fun j => ?_⟩
  simp only [lt_iSup_iff]
  obtain ⟨Z,hc,hz⟩ := hy j
  exact ⟨Z,hc,fun a => (y j a : ℝ),fun _ => Nat.cast_nonneg _,
    fun a ha => by simp [hz a ha],hτ j⟩

/-- A fixed-(k,n) dual criterion for the two-omission equality.
The distribution may depend on the entire integer matrix. -/
theorem two_omissions (hn : 7 ≤ n) (hk : k + 2 = n)
    (lo : 1.205 ≤ L) (hi : L ≤ 1.206) (he : L ^ 3 + L ^ 2 - L = 2) :
    Biased.W k n = Biased.polarW k n ↔
      ∀ y : Fin n → Fin n → ℕ, legal y → ∃ p, Blocker (table k L y) p := by
  have h : Biased.polarW k n ≤ Biased.W k n :=
    (TwoOmissions.polar_le_binary (by omega)).trans
      ((TwoOmissions.binary_le_mixed (r := 0)).trans TwoOmissions.mixed_le_biased)
  rw [le_antisymm_iff, and_iff_left h, TwoOmissions.exact_polar hn hk lo hi he,
    ← not_lt,strict k (by linarith)]
  push Not
  rfl

end TopKVoting.Simultaneous
