module

public import LeanSmallProblems.Erdos677.CrossSymbol

/-!
# 距离 p 的配对所给的可逆变换

每个坐标只需一个对合。三次读取的乘积给出整个符号表上的对合。
-/

@[expose] public section
namespace Erdos677.SignTurn
open Finset
variable {k p i j h : ℕ} {X Y : ℕ → ℕ → ℤ}

def mate (k p i : ℕ) := if i+p ≤ k then i+p else if p < i then i-p else i

lemma inside (hi : i ∈ Ioc 0 k) (p : ℕ) : mate k p i ∈ Ioc 0 k := by
  simp only [mem_Ioc, mate] at *
  split_ifs <;> omega

lemma twice (hp : k ≤ 2 * p) (hi : i ∈ Ioc 0 k) : mate k p (mate k p i) = i := by
  have := mem_Ioc.mp hi
  unfold mate
  split_ifs <;> omega

lemma hit (hp : k ≤ 2 * p) (_hi : i ∈ Ioc 0 k) (hh : h ∈ CrossSymbol.rest k i) :
    ((i : ℤ) - h).natAbs = p ↔ h = mate k p i := by
  simp only [CrossSymbol.rest, mem_erase, mem_Ioc, mate] at *
  split_ifs <;> omega

def Signs (k : ℕ) (X : ℕ → ℕ → ℤ) :=
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, X i j ^ 2 = 1

def Same (k : ℕ) (X Y : ℕ → ℕ → ℤ) :=
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k, X i j = Y i j

def turn (k p : ℕ) (X : ℕ → ℕ → ℤ) (i j : ℕ) :=
  X i j * X (mate k p i) j * X i (mate k p j)

lemma preserves (p : ℕ) (hx : Signs k X) : Signs k (turn k p X) := by
  intro i hi j hj
  rw [turn, mul_pow, mul_pow, hx i hi j hj, hx _ (inside hi p) j hj, hx i hi _ (inside hj p),
    one_mul, one_mul]

lemma squash {a b c d : ℤ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hc : c ^ 2 = 1) (hd : d ^ 2 = 1) :
    a*b*c * (b*a*d) * (c*d*a) = a := by
  calc
    _ = a * a^2 * b^2 * c^2 * d^2 := by ring
    _ = _ := by rw [ha, hb, hc, hd]; simp

theorem inverse (hp : k ≤ 2 * p) (hx : Signs k X) : Same k (turn k p (turn k p X)) X := by
  intro i hi j hj
  simp only [turn, twice hp hi, twice hp hj]
  exact squash (hx i hi j hj) (hx _ (inside hi p) j hj) (hx i hi _ (inside hj p))
    (hx _ (inside hi p) _ (inside hj p))

lemma congr_turn (p : ℕ) (he : Same k X Y) : Same k (turn k p X) (turn k p Y) := by
  intro i hi j hj
  rw [turn, turn, he i hi j hj, he _ (inside hi p) j hj, he i hi _ (inside hj p)]

theorem recover (hp : k ≤ 2 * p) (hx : Signs k X) (he : Same k (turn k p X) Y) :
    Same k X (turn k p Y) :=
  fun i hi j hj => (inverse hp hx i hi j hj).symm.trans (congr_turn p he i hi j hj)

def rows (k : ℕ) (X : ℕ → ℕ → ℤ) (i : ℕ) := ∏ j ∈ Ioc 0 k, X i j
def cols (k : ℕ) (X : ℕ → ℕ → ℤ) (j : ℕ) := ∏ i ∈ Ioc 0 k, X i j

lemma permute (hp : k ≤ 2 * p) (f : ℕ → ℤ) :
    (∏ i ∈ Ioc 0 k, f (mate k p i)) = ∏ i ∈ Ioc 0 k, f i :=
  prod_bij' (fun i _ => mate k p i) (fun i _ => mate k p i)
    (fun _ hi => inside hi _) (fun _ hi => inside hi _) (fun _ hi => twice hp hi)
    (fun _ hi => twice hp hi) (fun _ _ => rfl)

lemma row_turn (hp : k ≤ 2 * p) (hx : Signs k X) (hi : i ∈ Ioc 0 k) :
    rows k (turn k p X) i = rows k X (mate k p i) := by
  simp only [rows, turn, prod_mul_distrib, permute hp (X i)]
  rw [mul_right_comm, ← sq, ← prod_pow, prod_eq_one (hx i hi), one_mul]

lemma col_turn (hp : k ≤ 2 * p) (hx : Signs k X) (hj : j ∈ Ioc 0 k) :
    cols k (turn k p X) j = cols k X (mate k p j) := by
  simp only [cols, turn, prod_mul_distrib]
  rw [permute hp (fun i => X i j), ← sq, ← prod_pow, prod_eq_one (fun i hi => hx i hi j hj),
    one_mul]

def Margins (k : ℕ) (X : ℕ → ℕ → ℤ) (r c : ℕ → ℤ) :=
  (∀ i ∈ Ioc 0 k, rows k X i = r i) ∧ (∀ j ∈ Ioc 0 k, cols k X j = c j)

theorem feasible (hp : k ≤ 2 * p) (hy : Signs k Y) (r c : ℕ → ℤ) :
    (∃ X, Signs k X ∧ Same k (turn k p X) Y ∧ Margins k X r c) ↔
      Margins k Y (r ∘ mate k p) (c ∘ mate k p) := by
  constructor
  · rintro ⟨X, hx, he, hr, hc⟩
    constructor
    · intro i hi
      exact (prod_congr rfl (fun j hj => (he i hi j hj).symm)).trans
        ((row_turn hp hx hi).trans (hr _ (inside hi p)))
    intro j hj
    exact (prod_congr rfl (fun i hi => (he i hi j hj).symm)).trans
      ((col_turn hp hx hj).trans (hc _ (inside hj p)))
  rintro ⟨hr, hc⟩
  refine ⟨turn k p Y, preserves p hy, inverse hp hy, ?_, ?_⟩
  · intro i hi
    rw [row_turn hp hy hi, hr _ (inside hi p), Function.comp_apply, twice hp hi]
  intro j hj
  rw [col_turn hp hy hj, hc _ (inside hj p), Function.comp_apply, twice hp hj]

end Erdos677.SignTurn
