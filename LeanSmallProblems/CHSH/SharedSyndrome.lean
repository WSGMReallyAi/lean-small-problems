module
public import LeanSmallProblems.CHSH.SharedFace

/-! # Recovering the law of a hidden word from binary questions

Perfect copies force a deterministic word on each positive seed. A batch of
strict tests is then forced by a single expected maximum. The tests can
overlap. Local interpolation on their positive regions reads the word law.
-/

@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Syndrome
open Finset

variable {A W I : Type*} [Fintype A] [Fintype W] [Fintype I]
  {p : A → ℝ} {D : A → W} {q : W → ℝ}

/-- Product responses with perfect agreement cannot privately randomize. -/
theorem mirror {a b : A → ℝ} (hp : ∀ l, 0 ≤ p l)
    (ha : ∀ l, a l ∈ Set.Icc (0 : ℝ) 1) (hb : ∀ l, b l ∈ Set.Icc (0 : ℝ) 1)
    (e : ∑ l, p l * (a l * (1 - b l) + (1 - a l) * b l) = 0)
    (l : A) (hl : 0 < p l) :
    (a l = 0 ∧ b l = 0) ∨ (a l = 1 ∧ b l = 1) := by
  have x i := mul_nonneg (ha i).1 (sub_nonneg.mpr (hb i).2)
  have y i := mul_nonneg (sub_nonneg.mpr (ha i).2) (hb i).1
  have z := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hp i)
    (add_nonneg (x i) (y i)))).mp e l (mem_univ _)
  have eq := (mul_eq_zero.mp z).resolve_left hl.ne'
  have hx : a l * (1 - b l) = 0 := by linarith [x l, y l]
  have hy : (1 - a l) * b l = 0 := by linarith [x l, y l]
  rcases mul_eq_zero.mp hx with h|h
  · left
    exact ⟨h, by simpa [h] using hy⟩
  · right
    have t : b l = 1 := by linarith
    rw [t, mul_one] at hy
    exact ⟨by linarith, t⟩

def hit (s : ℝ) : ℝ := if 0 < s then 1 else 0

def Matches (p : A → ℝ) (D : A → W) (q : W → ℝ) (g : W → ℝ) : Prop :=
  ∑ l, p l * g (D l) = ∑ w, q w * g w

def Seen (p : A → ℝ) (D : A → W) (q : W → ℝ) (a : A → ℝ) (s g : W → ℝ) : Prop :=
  ∑ l, p l * (a l * g (D l)) = ∑ w, q w * (hit (s w) * g w)

def envelope (s : I → W → ℝ) (w : W) := ∑ i, hit (s i w) * s i w

lemma optimize {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (ht : t ≠ 0) :
    x * t ≤ hit t * t ∧ (x * t = hit t * t → x = hit t) := by
  refine ⟨?_, fun h => mul_right_cancel₀ ht h⟩
  unfold hit
  split
  · exact mul_le_mul_of_nonneg_right hx.2 (by positivity)
  · exact mul_le_mul_of_nonpos_right hx.1 (by linarith)

/-- A single moment certifies an entire batch, even on overlapping sets. -/
theorem force {a : I → A → ℝ} {s : I → W → ℝ}
    (hp : ∀ l, 0 ≤ p l) (ha : ∀ i l, a i l ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i w, s i w ≠ 0)
    (obs : ∀ i, Seen p D q (a i) (s i) (s i))
    (h : Matches p D q (envelope s)) (i : I) (l : A) (hl : 0 < p l) :
    a i l = hit (s i (D l)) := by
  have le (j : I) (k : A) (_ : k ∈ univ) :
      p k * (a j k * s j (D k)) ≤ p k * (hit (s j (D k)) * s j (D k)) :=
    mul_le_mul_of_nonneg_left (optimize (ha j k) (hs j _)).1 (hp k)
  unfold Matches envelope at h
  simp only [mul_sum] at h
  rw [sum_comm, sum_comm (s := (univ : Finset W))] at h
  unfold Seen at obs
  simp_rw [← obs] at h
  have ei := (sum_eq_sum_iff_of_le (fun j _ => sum_le_sum (le j))).mp h.symm i (mem_univ _)
  have el := (sum_eq_sum_iff_of_le (le i)).mp ei l (mem_univ _)
  exact (optimize (ha i l) (hs i _)).2 (mul_left_cancel₀ hl.ne' el)

lemma read {a : A → ℝ} {s g : W → ℝ} (hp : ∀ l, 0 ≤ p l)
    (h : ∀ l, 0 < p l → a l = hit (s (D l))) (obs : Seen p D q a s g) :
    Matches p D q (fun w => hit (s w) * g w) := by
  refine Eq.trans (sum_congr rfl fun l _ => ?_) obs
  rcases (hp l).eq_or_lt with e|e
  · simp [← e]
  · rw [h l e]

/-- Each word has an interpolating observable on just one positive region. -/
theorem recover [DecidableEq W] {a : I → A → ℝ} {s : I → W → ℝ}
    (hp : ∀ l, 0 ≤ p l) (ha : ∀ i l, a i l ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i w, s i w ≠ 0)
    (obs : ∀ i, Seen p D q (a i) (s i) (s i))
    (h : Matches p D q (envelope s))
    (localize : ∀ w : W, 0 < q w → ∃ i g, Seen p D q (a i) (s i) g ∧
      ∀ u, hit (s i u) * g u = if w = u then 1 else 0) (w : W) (hw : 0 < q w) :
    ∑ l, (if w = D l then p l else 0) = q w := by
  obtain ⟨i, g, hg, e⟩ := localize w hw
  have r := read hp (force hp ha hs obs h i) hg
  unfold Matches at r
  simpa only [e, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] using r

theorem support [DecidableEq W]
    (h : ∀ w, 0 < q w → ∑ l, (if w = D l then p l else 0) = q w) :
    (univ.filter (fun w => 0 < q w)).card ≤ Fintype.card A := by
  suffices univ.filter (fun w => 0 < q w) ⊆ univ.image D from
    (card_le_card this).trans card_image_le
  intro w hw
  by_contra hm
  have z : ∀ l, w ≠ D l := fun l e => hm (mem_image.mpr ⟨l, mem_univ _, e.symm⟩)
  have e : 0 = q w := by simpa [z] using h w (mem_filter.mp hw).2
  exact (mem_filter.mp hw).2.ne e

/-- Thresholds for a count with known second moment. -/
def level (k i : ℕ) : ℝ := 2 * (k : ℝ) - 2 * (i : ℝ) - 1

lemma level_hit (k i : ℕ) : hit (level k i) = if i < k then 1 else 0 := by
  unfold hit level
  split_ifs with h t t
  · rfl
  · have : (k : ℝ) ≤ i := by exact_mod_cast le_of_not_gt t
    linarith
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast t
    linarith
  · rfl

lemma level_strict (k i : ℕ) : level k i ≠ 0 := by
  unfold level
  rcases lt_or_ge i k with h|h
  · have : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · have : (k : ℝ) ≤ i := by exact_mod_cast h
    linarith

theorem square {k n : ℕ} (h : k ≤ n) :
    ∑ i : Fin n, hit (level k i.val) * level k i.val = (k : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => hit (level k i) * level k i)]
  calc
    _ = ∑ i ∈ range k, level k i := by
      rw [← sum_filter_of_ne (s := range n) (p := fun i => i < k)
        (f := fun i => hit (level k i) * level k i) (by
          intro i _ hi
          by_contra t
          simp [level_hit, t] at hi)]
      have e : (range n).filter (fun i => i < k) = range k := by
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [e]
      exact sum_congr rfl fun i hi => by simp [level_hit, mem_range.mp hi]
    _ = _ := by
      unfold level
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_range, ← mul_sum]
      have h2 : 2 * ∑ i ∈ range k, (i : ℝ) = (k : ℝ) * ((k : ℝ)-1) := by
        clear h
        induction k with
        | zero => simp
        | succ k ih => rw [sum_range_succ, Nat.cast_succ, mul_add, ih]; ring
      rw [h2]
      simp only [nsmul_eq_mul]
      ring

theorem thresholds {n : ℕ} {S : W → ℕ} {a : Fin n → A → ℝ}
    (hp : ∀ l, 0 ≤ p l) (ha : ∀ i l, a i l ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ w, S w ≤ n)
    (obs : ∀ i, Seen p D q (a i) (fun w => level (S w) i.val) (fun w => level (S w) i.val))
    (h : Matches p D q (fun w => (S w : ℝ) ^ 2))
    (i : Fin n) (l : A) (hl : 0 < p l) :
    a i l = if i.val < S (D l) then 1 else 0 := by
  let s := fun (j : Fin n) (w : W) => level (S w) j.val
  have e : envelope s = (fun w => (S w : ℝ) ^ 2) := funext fun w => square (hs w)
  rw [← e] at h
  exact (force hp ha (s := s) (fun _ _ => level_strict _ _) obs h i l hl).trans (level_hit _ _)

/-- Crossed addresses. Two incompatible positive answers for one seed would
require another response to output two different addresses with certainty. -/
theorem unique_answer {J : Type*} [Fintype J] {x : J → A → ℝ}
    (hp : p ∈ Cover.Weights A) (hx : ∀ i l, x i l ∈ Set.Icc (0 : ℝ) 1)
    (disj : ∀ l, 0 < p l → ∀ i j, 0 < x i l → 0 < x j l → i = j)
    (obs : ∑ i, ∑ l, p l * x i l = 1)
    (l : A) (hl : 0 < p l) : ∃! i, 0 < x i l := by
  have le (k : A) (_ : k ∈ univ) : ∑ i, p k * x i k ≤ p k := by
    rw [← mul_sum]
    rcases (hp.1 k).eq_or_lt with e|e
    · simp [← e]
    by_cases t : ∃ i, 0 < x i k
    · obtain ⟨i, hi⟩ := t
      rw [sum_eq_single i]
      · exact mul_le_of_le_one_right e.le (hx i k).2
      · intro j _ ne
        exact le_antisymm (le_of_not_gt (fun hj => ne (disj k e j i hj hi))) (hx j k).1
      · simp
    push Not at t
    exact (mul_nonpos_of_nonneg_of_nonpos e.le (sum_nonpos fun i _ => t i)).trans e.le
  rw [sum_comm] at obs
  have el := (sum_eq_sum_iff_of_le le).mp (obs.trans hp.2.symm) l (mem_univ _)
  by_cases t : ∃ i, 0 < x i l
  · obtain ⟨i, hi⟩ := t
    exact ⟨i, hi, fun j hj => disj l hl j i hj hi⟩
  push Not at t
  exact False.elim (hl.not_ge (el ▸ sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos hl.le (t i)))

lemma point_mass {J : Type*} [Fintype J] [DecidableEq J] {x : J → A → ℝ}
    (hp : p ∈ Cover.Weights A) (hx : ∀ i l, x i l ∈ Set.Icc (0 : ℝ) 1)
    (disj : ∀ l, 0 < p l → ∀ i j, 0 < x i l → 0 < x j l → i = j)
    (obs : ∑ i, ∑ l, p l * x i l = 1)
    (l : A) (hl : 0 < p l) : ∃ i, ∀ j, x j l = if j = i then 1 else 0 := by
  have pick (k : A) (hk : 0 < p k) := (unique_answer hp hx disj obs k hk).exists
  have vanish (k : A) (hk : 0 < p k) (i : J) (hi : 0 < x i k)
      (j : J) (ne : j ≠ i) : x j k = 0 :=
    le_antisymm (le_of_not_gt (fun hj => ne (disj k hk j i hj hi))) (hx j k).1
  have row (k : A) (hk : 0 < p k) (i : J) (hi : 0 < x i k) :
      ∑ j, p k * x j k = p k * x i k := by
    rw [sum_eq_single i]
    · intro j _ ne
      rw [vanish k hk i hi j ne, mul_zero]
    · simp
  have le (k : A) (_ : k ∈ univ) : ∑ j, p k * x j k ≤ p k := by
    rcases (hp.1 k).eq_or_lt with e|e
    · simp [← e]
    obtain ⟨i, hi⟩ := pick k e
    rw [row k e i hi]
    exact mul_le_of_le_one_right e.le (hx i k).2
  rw [sum_comm] at obs
  have el := (sum_eq_sum_iff_of_le le).mp (obs.trans hp.2.symm) l (mem_univ _)
  obtain ⟨i, hi⟩ := pick l hl
  rw [row l hl i hi] at el
  refine ⟨i, fun j => ?_⟩
  split
  · subst j
    exact mul_left_cancel₀ hl.ne' (el.trans (mul_one _).symm)
  · exact vanish l hl i hi j ‹_›

/-- The observer sees each address bit with zero mismatch on a hit. -/
theorem separate {J K : Type*} {code : J → K → ℝ} {x : J → A → ℝ} {bits : K → A → ℝ}
    (inj : Function.Injective code) (hp : ∀ l, 0 ≤ p l)
    (hx : ∀ i l, 0 ≤ x i l)
    (zero : ∀ i k, ∑ l, p l * (x i l * |bits k l - code i k|) = 0)
    (l : A) (hl : 0 < p l) (i j : J) (hi : 0 < x i l) (hj : 0 < x j l) : i = j := by
  have pin (r : J) (hr : 0 < x r l) (k : K) : bits k l = code r k := by
    have e := (sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (hp t)
      (mul_nonneg (hx r t) (abs_nonneg (bits k t - code r k))))).mp
        (zero r k) l (mem_univ _)
    exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp e).resolve_left hl.ne')).resolve_left hr.ne'))
  exact inj (funext fun k => (pin i hi k).symm.trans (pin j hj k))

theorem crossed {J K : Type*} [Fintype J] [Fintype K] [Nonempty J] [Nonempty K]
    {x : J → A → ℝ} {y : K → A → ℝ}
    (hp : p ∈ Cover.Weights A)
    (hx : ∀ i l, x i l ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ j l, y j l ∈ Set.Icc (0 : ℝ) 1)
    (dx : ∀ l, 0 < p l → ∀ i j, 0 < x i l → 0 < x j l → i = j)
    (dy : ∀ l, 0 < p l → ∀ i j, 0 < y i l → 0 < y j l → i = j)
    (ox : ∑ i, ∑ l, p l * x i l = 1) (oy : ∑ j, ∑ l, p l * y j l = 1) :
    (univ.filter (fun w : J × K => 0 < ∑ l, p l * (x w.1 l * y w.2 l))).card ≤
      Fintype.card A := by
  classical
  have tag (l : A) : ∃ w : J × K, 0 < p l → ∀ z : J × K,
      x z.1 l * y z.2 l = if z = w then 1 else 0 := by
    by_cases h : 0 < p l
    · obtain ⟨i, hi⟩ := point_mass hp hx dx ox l h
      obtain ⟨j, hj⟩ := point_mass hp hy dy oy l h
      refine ⟨(i, j), fun _ z => ?_⟩
      simp only [hi, hj, Prod.ext_iff]
      by_cases h₁ : z.1 = i <;> by_cases h₂ : z.2 = j <;> simp [h₁, h₂]
    · exact ⟨Classical.arbitrary _, fun e => (h e).elim⟩
  choose d hd using tag
  refine support (p := p) (D := d) (q := fun w => ∑ l, p l * (x w.1 l * y w.2 l)) ?_
  intro w _
  refine sum_congr rfl fun l _ => ?_
  rcases (hp.1 l).eq_or_lt with e|e
  · simp [← e]
  · rw [hd l e w]
    simp [mul_ite]

end CHSH.Quantum.Shared.Syndrome
