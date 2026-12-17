module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.FinCases

/-!
# 重标号乘法表中的四格图案

Manny Villegas, *Five-cell patterns in relabelled ring multiplication tables*,
arXiv:2612.25891v1，定理 1 的 p = 2 情形。
-/

@[expose] public section
namespace RingPatterns

abbrev R := ZMod 4
abbrev S := ZMod 2 × ZMod 2

/-- 用 n 个下标枚举填过的格子。各轴的标签集就是相应函数的像。
自然数仅作标签，任意有限图案均可如此编号。 -/
structure Pattern (n : ℕ) where
  row : Fin n → ℕ
  col : Fin n → ℕ
  sym : Fin n → ℕ
  distinct : ∀ i j, row i = row j → col i = col j → i = j

variable {n : ℕ} {A B : Type}

/-- 相同的相等关系恰好给出已用标签上的单射：把 f i 映到 g i，
正向保证良定义，反向保证单射。 -/
def Same (f : Fin n → A) (g : Fin n → B) : Prop :=
  ∀ i j, f i = f j ↔ g i = g j

/-- 与论文的单射表述等价。分别用于行、列、符号即可。 -/
theorem same_iff_injection (f : Fin n → A) (g : Fin n → B) :
    Same f g ↔ ∃ e : Set.range f → B, Function.Injective e ∧
      ∀ i, e ⟨f i, i, rfl⟩ = g i := by
  constructor
  · intro h
    choose idx hi using fun x : Set.range f => x.property
    refine ⟨fun x => g (idx x), ?_, ?_⟩
    · intro x y he
      exact Subtype.ext ((hi x).symm.trans (((h _ _).mpr he).trans (hi y)))
    · intro i
      exact (h _ i).mp (hi ⟨f i, i, rfl⟩)
  · rintro ⟨e, he, hg⟩ i j
    rw [← hg i, ← hg j, he.eq_iff]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- 三个轴分别重标号。符号的像由相应乘积给出。 -/
def Occurs (T : Type) [Mul T] (p : Pattern n) : Prop :=
  ∃ r c : Fin n → T, Same p.row r ∧ Same p.col c ∧ Same p.sym (fun i => r i * c i)

def sizes (T U : Type) [Mul T] [Mul U] : Set ℕ :=
  {k | ∃ p : Pattern k, Occurs T p ∧ ¬ Occurs U p}

def checkerboard : Pattern 4 :=
  ⟨![0,0,1,1], ![0,1,0,1], ![0,1,1,0], by decide +kernel⟩

def rainbow : Pattern 4 :=
  ⟨![0,0,1,1], ![0,1,0,1], ![0,1,2,3], by decide +kernel⟩

theorem checkerboard_R : Occurs R checkerboard := by
  refine ⟨![1,1,3,3], ![1,3,1,3], ?_⟩
  unfold Same
  decide +kernel

theorem rainbow_S : Occurs S rainbow := by
  refine ⟨![(1,1),(1,1),(0,1),(0,1)], ![(1,1),(1,0),(1,1),(1,0)], ?_⟩
  unfold Same
  decide +kernel

-- 只需排除任意两个行值和两个列值所给出的乘积关系。
private theorem impossible_S : ∀ a b c d : S,
    a*c = b*d → a*d = b*c → a*c = a*d := by decide +kernel

set_option synthInstance.maxSize 4096 in
private theorem impossible_R : ∀ a b c d : R,
    a*c ≠ a*d → a*c ≠ b*c → a*c ≠ b*d → a*d ≠ b*c → a*d ≠ b*d → b*c = b*d := by
  decide +kernel

theorem not_checkerboard_S : ¬ Occurs S checkerboard := by
  rintro ⟨r,c,hr,hc,hs⟩
  have r01 := (hr 0 1).mp rfl
  have r23 := (hr 2 3).mp rfl
  have c02 := (hc 0 2).mp rfl
  have c13 := (hc 1 3).mp rfl
  have diag := (hs 0 3).mp rfl
  have off := (hs 1 2).mp rfl
  dsimp only at diag off
  rw [← r23, ← c13] at diag
  rw [← r01, ← c02] at off
  exact (show checkerboard.sym 0 ≠ checkerboard.sym 1 by decide)
    ((hs 0 1).mpr (by dsimp only; rw [← r01]; exact impossible_S _ _ _ _ diag off))

theorem not_rainbow_R : ¬ Occurs R rainbow := by
  rintro ⟨r,c,hr,hc,hs⟩
  have inj : Function.Injective (fun i => r i * c i) := by
    have h : ∀ i j, rainbow.sym i = rainbow.sym j → i = j := by decide +kernel
    exact fun {i j} e => h i j ((hs i j).mpr e)
  have ne (i j : Fin 4) (h : i ≠ j) : r i * c i ≠ r j * c j := inj.ne h
  have r01 := (hr 0 1).mp rfl
  have r23 := (hr 2 3).mp rfl
  have c02 := (hc 0 2).mp rfl
  have c13 := (hc 1 3).mp rfl
  apply ne 2 3 (by decide)
  rw [← r23, ← c02, ← c13]
  apply impossible_R (r 0) (r 2) (c 0) (c 1)
  · simpa only [← r01] using ne 0 1 (by decide)
  · simpa only [← c02] using ne 0 2 (by decide)
  · simpa only [← r23, ← c13] using ne 0 3 (by decide)
  · simpa only [← r01, ← c02] using ne 1 2 (by decide)
  · simpa only [← r01, ← r23, ← c13] using ne 1 3 (by decide)

/- 三格下界。允许把同一个格子重复列出，因而也覆盖一格和两格。
每个轴只有五种相等关系，按首次出现的顺序编号。 -/
private def word : Fin 5 → Fin 3 → Fin 3 :=
  ![![0,0,0], ![0,0,1], ![0,1,0], ![0,1,1], ![0,1,2]]

private theorem normalize (f : Fin 3 → ℕ) : ∃ x, Same f (word x) := by
  by_cases h : f 0 = f 1
  · by_cases g : f 0 = f 2
    · use 0
      intro i j
      fin_cases i <;> fin_cases j <;> simp [word, ← h, ← g]
    · use 1
      intro i j
      fin_cases i <;> fin_cases j <;> simp [word, ← h, g, Ne.symm g]
  · by_cases g : f 0 = f 2
    · use 2
      intro i j
      fin_cases i <;> fin_cases j <;> simp [word, ← g, h, Ne.symm h]
    · by_cases e : f 1 = f 2
      · use 3
        intro i j
        fin_cases i <;> fin_cases j <;> simp [word, ← e, h, Ne.symm h]
      · use 4
        intro i j
        fin_cases i <;> fin_cases j <;> simp [word, h, g, e, Ne.symm h, Ne.symm g, Ne.symm e]

private def Consistent (x y z : Fin 5) : Prop :=
  ∀ i j, word x i = word x j → word y i = word y j → word z i = word z j

private def Fits (T : Type) [Mul T] : Prop :=
  ∀ x y z, Consistent x y z → ∃ r c : Fin 3 → T,
    Same (word x) r ∧ Same (word y) c ∧ Same (word z) (fun i => r i * c i)

-- 每对三元组给出行、列标签 0,1,2 的候选像。只需找到一个匹配的候选。
private abbrev Assign (T : Type) := (Fin 3 → T) × (Fin 3 → T)

private def Covers [Mul A] (L : Fin n → Assign A) : Prop :=
  ∀ x y z : Fin 5, Consistent x y z → ∃ k : Fin n,
    Same (word x) ((L k).1 ∘ word x) ∧ Same (word y) ((L k).2 ∘ word y) ∧
    Same (word z) (fun i => (L k).1 (word x i) * (L k).2 (word y i))

private theorem covers_fits [Mul A] {L : Fin n → Assign A} (h : Covers L) : Fits A := by
  intro x y z hxyz
  obtain ⟨k, hk⟩ := h x y z hxyz
  exact ⟨(L k).1 ∘ word x, (L k).2 ∘ word y, hk⟩

private def choicesR : Fin 9 → Assign R :=
  ![(![0,1,2], ![0,1,2]), (![1,2,0], ![2,1,0]), (![2,0,1], ![1,2,0]),
    (![2,0,1], ![2,0,1]), (![1,2,0], ![1,2,3]), (![2,0,1], ![0,1,2]),
    (![0,1,2], ![2,1,0]), (![0,1,2], ![0,1,3]), (![0,1,2], ![1,0,2])]

private def choicesS : Fin 7 → Assign S :=
  let a : S := (0,1)
  let b : S := (1,0)
  ![(![0,a,b], ![0,a,b]), (![a,b,0], ![b,a,0]), (![a,0,b], ![a,b,0]),
    (![1,a,0], ![a,1,0]), (![a,b,0], ![a,1,0]), (![a,b,1], ![1,b,a]),
    (![0,a,b], ![0,b,a])]

private theorem fits_R : Fits R := by
  apply covers_fits (L := choicesR)
  unfold Covers Consistent Same
  decide +kernel

private theorem fits_S : Fits S := by
  apply covers_fits (L := choicesS)
  unfold Covers Consistent Same
  decide +kernel

private theorem small [Mul A] (h : Fits A) (p : Pattern n) (hn : n ≤ 3) :
    Occurs A p := by
  by_cases hn0 : n = 0
  · subst n
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  -- 补足到三个下标，再沿原来的下标限制回来。
  let inc : Fin n → Fin 3 := Fin.castLE hn
  let pad : Fin 3 → Fin n := fun i => if hi : i.val < n then ⟨i.val, hi⟩ else ⟨0, by omega⟩
  have back (i : Fin n) : pad (inc i) = i := by simp [pad, inc]
  obtain ⟨x, hx⟩ := normalize (p.row ∘ pad)
  obtain ⟨y, hy⟩ := normalize (p.col ∘ pad)
  obtain ⟨z, hz⟩ := normalize (p.sym ∘ pad)
  have hc : Consistent x y z := by
    intro i j hr hc
    have e := p.distinct (pad i) (pad j) ((hx i j).mpr hr) ((hy i j).mpr hc)
    exact (hz i j).mp (congrArg p.sym e)
  obtain ⟨r, c, hr, hc', hs⟩ := h x y z hc
  refine ⟨r ∘ inc, c ∘ inc, ?_, ?_, ?_⟩
  · intro i j
    simpa only [Function.comp_apply, back] using
      (hx (inc i) (inc j)).trans (hr (inc i) (inc j))
  · intro i j
    simpa only [Function.comp_apply, back] using
      (hy (inc i) (inc j)).trans (hc' (inc i) (inc j))
  · intro i j
    simpa only [Function.comp_apply, back] using
      (hz (inc i) (inc j)).trans (hs (inc i) (inc j))

/-- 至多三格的图案在两个环中都有实现。 -/
theorem at_most_three (p : Pattern n) (hn : n ≤ 3) : Occurs R p ∧ Occurs S p :=
  ⟨small fits_R p hn, small fits_S p hn⟩

/-- 定理 1（p = 2）：两个方向的最小区分格数都是 4。 -/
theorem theorem_1_p_two : IsLeast (sizes R S) 4 ∧ IsLeast (sizes S R) 4 := by
  refine ⟨⟨⟨checkerboard, checkerboard_R, not_checkerboard_S⟩, ?_⟩,
    ⟨⟨rainbow, rainbow_S, not_rainbow_R⟩, ?_⟩⟩
  · rintro k ⟨p, _, h⟩
    by_contra hlt
    exact h (at_most_three p (by omega)).2
  · rintro k ⟨p, _, h⟩
    by_contra hlt
    exact h (at_most_three p (by omega)).1

end RingPatterns
