module
public import LeanSmallProblems.HomPolynomials.Regular
import Mathlib.Tactic.Linarith

/-! # Reading both markers without a spare colour

This module works on the decoded digits of aggregate tables. The passage
from graph colourings to the weighted extension counts is in hom-residual.md.
-/
@[expose] public section
namespace HomMarked
open Finset
variable {Q : Type*} [DecidableEq Q]

structure Record (Q : Type*) where
  L : ℤ
  R : ℤ
  E : ℤ
  l : Q → ℤ
  r : Q → ℤ
  a : Q → ℤ
  b : Q → ℤ
  A : Q → Q → ℤ

structure Fill (Q : Type*) where
  s : Q → ℤ
  t : Q → ℤ
  x : Q
  y : Q

def point (x i : Q) : ℤ := if x = i then 1 else 0

def flag (m : ℤ) (s : Q → ℤ) (x i : Q) := m * point x i - s i

def band (v : Q → ℤ) (l : ℤ) (x i : Q) := v i - l * point x i

def center (a : Record Q) (f : Fill Q) (i j : Q) :=
  a.A i j - a.a i * point f.y j - point f.x i * a.b j +
    a.E * point f.x i * point f.y j

abbrev Digits (Q : Type*) :=
  (Q → ℤ) × (Q → ℤ) × (Q → Q → ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)

def code (m : ℤ) (a : Record Q) (f : Fill Q) : Digits Q :=
  (f.s,f.t,fun i j =>
    let u := flag m f.s f.x i
    let w := flag m f.t f.y j
    (u*w,a.L*(u*w),a.R*(u*w),a.E*(u*w),band a.l a.L f.x i*w,
      band a.a a.E f.x i*w,u*band a.r a.R f.y j,u*band a.b a.E f.y j,center a f i j))

theorem marker {m n : ℤ} (lo : 0 < m - n) (hi : m - n < n) (x y o : Q)
    (h : (m * point x o - n) * (m * point y o - n) = (m - n) ^ 2) :
    x = o ∧ y = o := by
  unfold point at h
  split_ifs at h <;> simp only [mul_one,mul_zero] at h
  · exact ⟨by assumption,by assumption⟩
  all_goals exfalso; nlinarith

theorem decode {a b : Record Q} {f g : Fill Q} {m n : ℤ} (lo : 0 < m - n)
    (hi : m - n < n) (o : Q) (s : f.s o = n) (t : f.t o = n) (x : f.x = o) (y : f.y = o)
    (eq : code m a f = code m b g) : a = b ∧ f = g := by
  simp only [code,Prod.mk.injEq] at eq
  obtain ⟨ss,tt,h⟩ := eq
  have cell (i j : Q) := congrFun (congrFun h i) j
  simp only [Prod.mk.injEq,← ss,← tt] at cell
  have mk := (cell o o).1
  simp only [flag,s,t,x,y,point,ite_true,mul_one] at mk
  have hg := marker lo hi g.x g.y o (by unfold point; rw [← mk,pow_two])
  have fg : f = g := by
    cases f; cases g; simp_all only
  subst g
  have u : flag m f.s f.x o ≠ 0 := by simpa [flag,s,x,point] using lo.ne'
  have w : flag m f.t f.y o ≠ 0 := by simpa [flag,t,y,point] using lo.ne'
  have z := mul_ne_zero u w
  have hl := mul_right_cancel₀ z (cell o o).2.1
  have hr := mul_right_cancel₀ z (cell o o).2.2.1
  have he := mul_right_cancel₀ z (cell o o).2.2.2.1
  have l : a.l = b.l := by
    funext i
    simpa only [band,hl,sub_left_inj] using mul_right_cancel₀ w (cell i o).2.2.2.2.1
  have r : a.r = b.r := by
    funext j
    simpa only [band,hr,sub_left_inj] using mul_left_cancel₀ u (cell o j).2.2.2.2.2.2.1
  have da : a.a = b.a := by
    funext i
    simpa only [band,he,sub_left_inj] using mul_right_cancel₀ w (cell i o).2.2.2.2.2.1
  have db : a.b = b.b := by
    funext j
    simpa only [band,he,sub_left_inj] using mul_left_cancel₀ u (cell o j).2.2.2.2.2.2.2.1
  have d : a.A = b.A := by
    funext i j
    simpa only [center,he,da,db,add_left_inj,sub_left_inj] using (cell i j).2.2.2.2.2.2.2.2
  cases a; cases b
  simp_all only [and_self]

/-- Pushing the weighted records through all possible fillings. Multiplicities
can include the multinomial factors of the two sets of dummy vertices. -/
theorem kernel {K : Type*} [Field K] [DecidableEq (Digits Q)]
    (S : Finset (Record Q)) (T : Finset (Fill Q)) (c : Record Q → K)
    (d : Record Q → Fill Q → K) (m n : ℤ) (lo : 0 < m - n) (hi : m - n < n)
    (o : Q) (good : ∀ a ∈ S, ∃ f ∈ T, f.s o = n ∧ f.t o = n ∧
      f.x = o ∧ f.y = o ∧ d a f ≠ 0) :
    (∀ b : Digits Q, ∑ a ∈ S, ∑ f ∈ T,
      (if code m a f = b then c a * d a f else 0) = 0) ↔ ∀ a ∈ S, c a = 0 := by
  classical
  constructor
  · intro h a ha
    obtain ⟨f,hf,s,t,x,y,hf'⟩ := good a ha
    specialize h (code m a f)
    rw [sum_eq_single_of_mem a ha] at h
    · rw [sum_eq_single_of_mem f hf] at h
      · simpa [hf'] using h
      · intro g _ ne
        exact ite_eq_right fun e => ne (decode lo hi o s t x y e.symm).2.symm
    · intro b _ ne
      exact sum_eq_zero fun g _ => ite_eq_right fun e => ne (decode lo hi o s t x y e.symm).1.symm
  · intro h b
    exact sum_eq_zero fun a ha => sum_eq_zero fun f _ => by simp [h a ha]

def pack (k : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + k * pack k xs

theorem unpack {k : ℤ} (s t : List ℤ) (len : s.length = t.length)
    (a : ∀ x ∈ s, 2 * |x| < k) (b : ∀ y ∈ t, 2 * |y| < k)
    (eq : pack k s = pack k t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all
  | cons x xs ih =>
    cases t with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.forall_mem_cons] at a b
      rw [pack,pack] at eq
      have lo := a.1
      have hi := b.1
      have := le_abs_self x
      have := neg_le_abs x
      have := le_abs_self y
      have := neg_le_abs y
      have h : pack k xs = pack k ys := by
        rcases lt_trichotomy (pack k xs) (pack k ys) with hl|he|hg
        · have := mul_le_mul_of_nonneg_left (show pack k xs + 1 ≤ pack k ys by omega)
            (show 0 ≤ k by omega)
          rw [mul_add,mul_one] at this
          omega
        · exact he
        · have := mul_le_mul_of_nonneg_left (show pack k ys + 1 ≤ pack k xs by omega)
            (show 0 ≤ k by omega)
          rw [mul_add,mul_one] at this
          omega
      rw [h] at eq
      rw [ih ys len a.2 b.2 h,add_right_cancel eq]

variable [Fintype Q]

def fits (V : ℤ) (l : Q → ℤ) (x : Q) (s : Q → ℤ) : Prop :=
  (∑ i, s i) = 2 * V + 3 ∧ ∀ i, l i + point x i ≤ s i

theorem fill {V : ℤ} (l : Q → ℤ) (pos : ∀ i, 0 ≤ l i) (h : ∑ i, l i ≤ V)
    (o j : Q) (ne : o ≠ j) : ∃ s, fits V l o s ∧ s o = V + 2 := by
  let a := V + 2 - l o
  let b := V + 1 - (∑ i, l i) + l o
  have ha : 1 ≤ a := by
    have := (single_le_sum (s := univ) (f := l) (fun i _ => pos i) (mem_univ o)).trans h
    unfold a
    omega
  have hb : 0 ≤ b := by unfold b; have := pos o; omega
  refine ⟨fun i => l i + (if i = o then a else 0) + (if i = j then b else 0),⟨?_,?_⟩,?_⟩
  · simp [sum_add_distrib,a,b]
    ring
  · intro i
    unfold point
    by_cases e : i = o
    · subst i
      simp [ne,ha]
    · simp [e,Ne.symm e]
      split <;> omega
  · simp [a,ne]

/-- The two-colour threshold suffices, with arbitrary nonzero counts on feasible fillings. -/
theorem sameOrder [Nontrivial Q] {K : Type*} [Field K] [DecidableEq (Digits Q)]
    (S : Finset (Record Q)) (T : Finset (Fill Q)) (c : Record Q → K)
    (d : Record Q → Fill Q → K) (V : ℤ) (hv : 0 ≤ V)
    (cap : ∀ a ∈ S, (∀ i, 0 ≤ a.l i) ∧ (∑ i, a.l i) ≤ V ∧
        (∀ i, 0 ≤ a.r i) ∧ (∑ i, a.r i) ≤ V)
    (count : ∀ a ∈ S, ∀ f : Fill Q, fits V a.l f.x f.s → fits V a.r f.y f.t →
      f ∈ T ∧ d a f ≠ 0) :
    (∀ b : Digits Q, ∑ a ∈ S, ∑ f ∈ T,
      (if code (2 * V + 3) a f = b then c a * d a f else 0) = 0) ↔ ∀ a ∈ S, c a = 0 := by
  obtain ⟨o,j,ne⟩ := exists_pair_ne Q
  apply kernel S T c d _ (V + 2) (by omega) (by omega) o
  intro a ha
  obtain ⟨lp,ls,rp,rs⟩ := cap a ha
  obtain ⟨s,hS,hs⟩ := fill a.l lp ls o j ne
  obtain ⟨t,hT,ht⟩ := fill a.r rp rs o j ne
  obtain ⟨mem,nz⟩ := count a ha ⟨s,t,o,o⟩ hS hT
  exact ⟨_,mem,hs,ht,rfl,rfl,nz⟩

end HomMarked
