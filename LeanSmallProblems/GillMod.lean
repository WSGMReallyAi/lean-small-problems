module

public import LeanSmallProblems.GillBound
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.GCD.BigOperators

/-! A finite upper bound for two runs via a random choice of modulus. -/

@[expose] public section
noncomputable section
namespace Gill.Modular
open Finset List
variable {A Q : Type} {q m K L t : ℕ} {a b : A}

section
variable [Fintype Q] (init : Fin q → Q) (hq : 0 < (q : ℝ))
    (step : Q → A → Q) (ok : Q → Prop)
open scoped Classical in
private def machine (hq : 0 < (q : ℝ)) (init : Fin q → Q)
    (step : Q → A → Q) (ok : Q → Prop) : PFA A (Fintype.card Q) where
  start i := (∑ j, if Fintype.equivFin Q (init j) = i then (1 : ℝ) else 0) / q
  nonneg i := div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) hq.le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    simp [hq.ne']
  P a i j := if Fintype.equivFin Q (step ((Fintype.equivFin Q).symm i) a) = j then 1 else 0
  pos a i j := by split <;> norm_num
  row a i := by simp
  accept i := if ok ((Fintype.equivFin Q).symm i) then 1 else 0
  binary i := by split <;> simp

open scoped Classical in
private def hits (init : Fin q → Q) (step : Q → A → Q) (ok : Q → Prop) (w : List A) :=
  univ.filter fun i => ok (w.foldl step (init i))

omit [Fintype Q] in
private theorem hit (w : List A) (i : Fin q) :
    i ∈ hits init step ok w ↔ ok (w.foldl step (init i)) := by
  classical
  unfold hits
  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨mem_univ _, h⟩⟩

open scoped Classical in
private theorem probability (w : List A) :
    (machine hq init step ok).score w =
      ((hits init step ok w).card : ℝ) / q := by
  classical
  unfold hits
  let M := machine hq init step ok
  have back (v : List A) (x : Q) : M.back v (Fintype.equivFin Q x) =
      if ok (v.foldl step x) then 1 else 0 := by
    induction v generalizing x with
    | nil => simp [PFA.back, M, machine]; split <;> simp_all
    | cons d v ih =>
      rw [PFA.back]
      change (∑ j, (if Fintype.equivFin Q (step ((Fintype.equivFin Q).symm
        (Fintype.equivFin Q x)) d) = j then (1 : ℝ) else 0) * M.back v j) = _
      simp only [Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, sum_ite_eq,
        mem_univ, ↓reduceIte, ih, foldl_cons]
      split <;> simp_all
  rw [PFA.score, PFA.run_eq]
  change (∑ i, ((∑ j, if Fintype.equivFin Q (init j) = i then (1 : ℝ) else 0) / q)
    * M.back w i) = _
  simp only [div_mul_eq_mul_div, sum_mul, ite_mul, one_mul, zero_mul]
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte, back, sum_boole]
end

private abbrev State (K : ℕ) := Option (Option (Fin K))

section
variable [DecidableEq A] (a b : A) (m p : ℕ) (hp : 0 < p) (hk : p ≤ K)
private def res (hp : 0 < p) (hk : p ≤ K) (j : ℕ) : State K :=
  some (some ⟨j % p, (Nat.mod_lt _ hp).trans_le hk⟩)

private def move (a b : A) (m p : ℕ) (hp : 0 < p) (hk : p ≤ K) :
    State K → A → State K
  | none, _ => none
  | some none, d => if d = b then some none else none
  | some (some i), d =>
    if d = a then res p hp hk (i.val + 1)
    else if d = b ∧ i.val = m % p then some none else none

local notation "D" => move a b m p hp hk

private theorem dead (w : List A) : w.foldl D none = none := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem second (w : List A) :
    w.foldl D (some none) = some none ↔ w = replicate w.length b := by
  induction w with
  | nil => simp
  | cons d w ih =>
    rw [foldl_cons, move, length_cons, replicate_succ]
    split
    · simp only [cons.injEq, true_and, *]
    · simp [dead, *]

private theorem accepts (ab : a ≠ b) (w : List A) (j : ℕ) :
    w.foldl D (res p hp hk j) = some none ↔
      ∃ r s, w = replicate r a ++ replicate (s+1) b ∧ (j+r) % p = m % p := by
  induction w generalizing j with
  | nil => simp [res, replicate_succ]
  | cons d w ih =>
    have eq : D (res p hp hk j) d =
        if d = a then res p hp hk (j+1)
        else if d = b ∧ j % p = m % p then some none else none := by
      simp [res, move, Nat.mod_add_mod]
    rw [foldl_cons, eq]
    constructor
    · split
      · rename_i h
        intro acc
        obtain ⟨r, s, he, hr⟩ := (ih _).mp acc
        refine ⟨r+1, s, by simp [h, he, replicate_succ], ?_⟩
        rwa [show j+(r+1) = j+1+r by omega]
      · split
        · rintro acc
          rename_i h
          refine ⟨0, w.length, ?_, by simpa using h.2⟩
          rw [replicate_succ]
          simpa [h.1] using (second a b m p hp hk w).mp acc
        · simp [dead]
    · rintro ⟨r, s, he, hr⟩
      cases r with
      | zero =>
        simp only [replicate_zero, nil_append, replicate_succ, cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp [ab.symm, second, show j % p = m % p by simpa using hr]
      | succ r =>
        rw [replicate_succ, cons_append, cons.injEq] at he
        rw [ite_eq_left he.1, ih]
        exact ⟨r, s, he.2, by rwa [show j+1+r = j+(r+1) by omega]⟩
end

private theorem modulus_count (p : Fin q → ℕ) (cop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (lo : ∀ i, L ≤ p i) (hl : 0 < L) (hm : m < L ^ t)
    (s : Finset (Fin q)) (d : ℕ) (hd : 0 < d) (le : d ≤ m)
    (dvd : ∀ i ∈ s, p i ∣ d) : s.card < t := by
  have prod : (∏ i ∈ s, p i) ∣ d := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi]
      have hcop : Nat.Coprime (p i) (∏ j ∈ s, p j) :=
        Nat.coprime_prod_right_iff.mpr fun j hj =>
          cop (fun eq => hi (eq.symm ▸ hj))
      exact hcop.mul_dvd_of_dvd_of_dvd (dvd i (by simp)) (ih fun j hj => dvd j (by simp [hj]))
  by_contra! bad
  apply (Nat.not_le.mpr hm)
  calc
    L ^ t ≤ L^s.card := Nat.pow_le_pow_right hl bad
    _ = ∏ _i ∈ s, L := (prod_const _).symm
    _ ≤ ∏ i ∈ s, p i := prod_le_prod fun i _ => lo i
    _ ≤ d := Nat.le_of_dvd hd prod
    _ ≤ m := le

/-- A residue test. Any rival escaping the strict gap must be well formed
and its boundary must be farther than B from the target. -/
def LocalTest (k : ℕ) (a b : A) (m B : ℕ) (δ : ℝ) :=
  ∃ M : PFA A k, M.score (replicate m a ++ replicate m b) = 1 ∧
    ∀ w : List A, w.length = m + m → w ≠ replicate m a ++ replicate m b →
      M.score w < 1 - δ ∨
        ∃ r s, w = replicate r a ++ replicate s b ∧ (m + B < r ∨ r + B < m)

theorem local_test {B : ℕ} (radius : 0 < B) (ab : a ≠ b) (p : Fin q → ℕ)
    (cop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (lo : ∀ i, L ≤ p i) (hi : ∀ i, p i ≤ K) (hl : 0 < L)
    (pos : 0 < m) (hm : B < L ^ t) (hq : 0 < q)
    {δ : ℝ} (gap : (t : ℝ) ≤ (1 - δ) * q) :
    LocalTest (q * (K + 2)) a b m B δ := by
  classical
  have hp (i) := hl.trans_le (lo i)
  let init := fun i => (i, res (p i) (hp i) (hi i) 0)
  let step := fun (x : Fin q × State K) (c : A) =>
    (x.1, move a b m (p x.1) (hp x.1) (hi x.1) x.2 c)
  let ok := fun x : Fin q × State K => x.2 = some none
  let S := hits init step ok
  have spec (w : List A) (i : Fin q) : i ∈ S w ↔
      ∃ r s, w = replicate r a ++ replicate (s+1) b ∧ r % p i = m % p i := by
    have eq (v : List A) (z : State K) : v.foldl step (i,z) =
        (i, v.foldl (move a b m (p i) (hp i) (hi i)) z) := by
      induction v generalizing z with
      | nil => rfl
      | cons _ _ ih => exact ih _
    unfold S
    rw [hit]
    simp only [init, eq, ok, accepts a b m _ _ _ ab, zero_add]
  let target := replicate m a ++ replicate m b
  have full : S target = univ := eq_univ_of_forall fun i =>
    (spec target i).mpr ⟨m, m-1, by rw [Nat.sub_add_cancel pos], rfl⟩
  have size : Fintype.card (Fin q × State K) = q * (K + 2) := by simp [State, Nat.add_assoc]
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← size]
  refine ⟨machine qp init step ok, ?_, ?_⟩
  · rw [probability]
    change ((S target).card : ℝ) / q = 1
    rw [full, card_univ, Fintype.card_fin, div_self qp.ne']
  intro w hw hn
  by_cases far : ∃ r s, w = replicate r a ++ replicate s b ∧ (m + B < r ∨ r + B < m)
  · exact .inr far
  left
  have small : (S w).card < t := by
    by_cases ne : (S w).Nonempty
    · obtain ⟨r, s, he, _⟩ := (spec w _).mp ne.choose_spec
      have hr : r ≠ m := by
        intro e
        rw [he] at hw
        simp only [length_append, length_replicate] at hw
        exact hn (by rwa [e, show s+1 = m by omega] at he)
      have eq (i) (h : i ∈ S w) : r ≡ m [MOD p i] := by
        obtain ⟨u, v, he', hu⟩ := (spec w i).mp h
        have cnt := congrArg (count a) (he.symm.trans he')
        have cnt : r = u := by simpa [count_replicate, ab.symm] using cnt
        rwa [cnt]
      have loB : r ≤ m + B := le_of_not_gt fun h => far ⟨r,s+1,he,.inl h⟩
      have hiB : m ≤ r + B := le_of_not_gt fun h => far ⟨r,s+1,he,.inr h⟩
      rcases lt_or_gt_of_ne hr with h | h
      · exact modulus_count p cop lo hl hm _ (m-r) (by omega) (by omega)
          fun i hi => (Nat.modEq_iff_dvd' h.le).mp (eq i hi)
      · exact modulus_count p cop lo hl hm _ (r-m) (by omega) (by omega)
          fun i hi => (Nat.modEq_iff_dvd' h.le).mp (eq i hi).symm
    · rw [not_nonempty_iff_eq_empty.mp ne, card_empty]
      by_contra! bad
      rw [show t = 0 by omega, pow_zero] at hm
      omega
  rw [probability]
  change ((S w).card : ℝ) / q < 1 - δ
  rw [div_lt_iff₀ qp]
  exact lt_of_lt_of_le (by exact_mod_cast small) gap

theorem LocalTest.can {k : ℕ} {δ : ℝ} (h : LocalTest k a b m m δ) :
    Can k (replicate m a ++ replicate m b) δ := by
  obtain ⟨M, full, test⟩ := h
  refine ⟨M, fun w hw hn => ?_⟩
  rw [full]
  simp only [length_append, length_replicate] at hw
  rcases test w hw hn with h | ⟨r,s,rfl,far⟩
  · exact h
  · simp only [length_append, length_replicate] at hw
    omega

/-- Pick one of q coprime moduli uniformly. Count the initial a's until
the first b, then accept exactly the all-b continuations of a correct residue. -/
theorem upper (ab : a ≠ b) (p : Fin q → ℕ)
    (cop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (lo : ∀ i, L ≤ p i) (hi : ∀ i, p i ≤ K) (hl : 0 < L)
    (pos : 0 < m) (hm : m < L ^ t) (hq : 0 < q)
    {δ : ℝ} (gap : (t : ℝ) ≤ (1 - δ) * q) :
    Can (q * (K + 2)) (replicate m a ++ replicate m b) δ := by
  exact (local_test pos ab p cop lo hi hl pos hm hq gap).can

end Gill.Modular
