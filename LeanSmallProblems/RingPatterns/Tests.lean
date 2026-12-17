module

public import LeanSmallProblems.RingPatterns
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Villegas §2 和 §4 的五个例外图案。用存在四个不同元素表示基数至少四，
因而不要求环有限。 -/
@[expose] public section
namespace RingPatterns

def testA : Pattern 5 :=
  ⟨![0,0,0,1,1], ![0,1,2,0,1], ![0,0,1,0,1], by decide +kernel⟩

def testB₁ : Pattern 5 :=
  ⟨![0,0,0,1,1], ![0,1,2,0,1], ![0,1,0,0,1], by decide +kernel⟩

def testB₂ : Pattern 5 :=
  ⟨![0,0,0,1,2], ![0,1,2,0,1], ![0,1,0,0,1], by decide +kernel⟩

def testU : Pattern 5 :=
  ⟨![0,0,0,0,0], ![0,1,2,3,4], ![0,0,0,0,1], by decide +kernel⟩

def testV : Pattern 5 :=
  ⟨![0,0,0,0,0], ![0,1,2,3,4], ![0,0,1,2,3], by decide +kernel⟩

variable {T : Type} [CommRing T]

def ZD (a : T) : Prop := ∃ h : T, h ≠ 0 ∧ a * h = 0
def SquareZero (T : Type) [CommRing T] : Prop := ∃ a : T, a ≠ 0 ∧ a * a = 0
def ZProduct (T : Type) [CommRing T] : Prop :=
  ∃ a c : T, ZD a ∧ ZD c ∧ a * c ≠ 0

theorem squareZero_iff : SquareZero T ↔ ∃ a : T, a ≠ 0 ∧ IsNilpotent a := by
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨a, ha, 2, by rw [pow_two, e]⟩
  · rintro ⟨a, ha, n, hn⟩
    classical
    have ex : ∃ i : ℕ, a^(i+1) = 0 := ⟨n, by rw [pow_succ, hn, zero_mul]⟩
    let k := Nat.find ex
    have hk : a^(k+1) = 0 := Nat.find_spec ex
    have h : a^k ≠ 0 := by
      intro e
      cases he : k with
      | zero => rw [he, pow_zero] at e; exact ha (by rw [← mul_one a, e, mul_zero])
      | succ m =>
        have : k ≤ m := Nat.find_min' ex (by rwa [he] at e)
        omega
    refine ⟨a^k, h, ?_⟩
    have : k ≠ 0 := by intro e; simp [e, ha] at hk
    rw [← pow_add, show k+k = k+1+(k-1) by omega, pow_add, hk, zero_mul]

private theorem zd_of_repeat {a b c : T} (h : b ≠ c) (e : a * b = a * c) : ZD a :=
  ⟨b-c, sub_ne_zero.mpr h, by rw [mul_sub, e, sub_self]⟩

theorem lemma2_A : Occurs T testA ↔ SquareZero T := by
  constructor
  · rintro ⟨r,c,hr,hc,hs⟩
    have e₁ : r 0 * c 0 = r 0 * c 1 := by
      rw [show r 0 * c 1 = r 1 * c 1 by rw [(hr 0 1).mp rfl]]
      exact (hs 0 1).mp rfl
    have e₂ : r 0 * c 0 = r 3 * c 0 := by
      conv => rhs; rw [(hc 0 3).mp rfl]
      exact (hs 0 3).mp rfl
    have e₃ : r 0 * c 2 = r 3 * c 1 := by
      conv => lhs; rw [(hr 0 2).mp rfl]
      conv => rhs; rw [(hr 3 4).mp rfl, (hc 1 4).mp rfl]
      exact (hs 2 4).mp rfl
    have ne : r 0 * c 2 ≠ r 0 * c 0 := by
      conv => lhs; rw [(hr 0 2).mp rfl]
      exact mt (hs 2 0).mpr (by decide)
    refine ⟨_, sub_ne_zero.mpr ne, ?_⟩
    calc
      _ = (r 0 * c 2 - r 0 * c 0) * (r 3 * c 1 - r 3 * c 0) := by rw [← e₃, ← e₂]
      _ = (c 2 - c 0) * r 3 * (r 0 * c 1 - r 0 * c 0) := by ring
      _ = 0 := by rw [e₁, sub_self, mul_zero]
  · rintro ⟨t, ht, ht2⟩
    have h1 : t ≠ 1 := by intro e; exact ht (by simpa [e] using ht2)
    have : Nontrivial T := ⟨t, 0, ht⟩
    refine ⟨![t,t,t,1,1], ![0,t,1,0,t], ?_, ?_, ?_⟩ <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [testA, ht, ht2, h1, Ne.symm ht, Ne.symm h1]

private theorem B_necessary (p : Pattern 5)
    (hrow : p.row 0 = p.row 1 ∧ p.row 0 = p.row 2 ∧
      p.row 0 ≠ p.row 3 ∧ p.row 0 ≠ p.row 4)
    (hcol : p.col 0 ≠ p.col 2 ∧ p.col 0 = p.col 3 ∧ p.col 1 = p.col 4)
    (hval : p.sym 0 ≠ p.sym 1 ∧ p.sym 0 = p.sym 2 ∧
      p.sym 0 = p.sym 3 ∧ p.sym 1 = p.sym 4) (h : Occurs T p) : ZProduct T := by
  obtain ⟨r,c,hr,hc,hs⟩ := h
  obtain ⟨u,v,w,q⟩ := hrow
  obtain ⟨a,b,d⟩ := hcol
  obtain ⟨i,j,k,l⟩ := hval
  have ha : ZD (r 0) := zd_of_repeat (mt (hc 0 2).mpr a) (by
    simpa only [← (hr 0 2).mp v] using (hs 0 2).mp j)
  by_cases e : r 0 * c 0 = 0
  · refine ⟨r 0, c 1, ha, zd_of_repeat (mt (hr 0 4).mpr q) ?_, ?_⟩
    · rw [mul_comm, mul_comm _ (r 4)]
      simpa only [← (hr 0 1).mp u, ← (hc 1 4).mp d] using (hs 1 4).mp l
    · intro he
      apply i
      apply (hs 0 1).mpr
      simp only [← (hr 0 1).mp u, e, he]
  · refine ⟨r 0, c 0, ha, zd_of_repeat (mt (hr 0 3).mpr w) ?_, e⟩
    rw [mul_comm, mul_comm _ (r 3)]
    simpa only [← (hc 0 3).mp b] using (hs 0 3).mp k

private theorem B_data (h : ZProduct T) :
    ∃ a b c f : T, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ f ≠ 0 ∧ a ≠ f ∧ b ≠ c ∧
      a*b = 0 ∧ f*c = a*c ∧ a*c ≠ 0 := by
  obtain ⟨a,c,⟨b,hb,ab⟩,⟨w,hw,cw⟩,ac⟩ := h
  have e : (a+w)*c = a*c := by rw [add_mul, mul_comm w, cw, add_zero]
  exact ⟨a,b,c,a+w,left_ne_zero_of_mul ac,hb,right_ne_zero_of_mul ac,
    left_ne_zero_of_mul (e ▸ ac : (a+w)*c ≠ 0), by simp [hw], by rintro rfl; contradiction,
    ab,e,ac⟩

theorem lemma2_B₁ : Occurs T testB₁ ↔ ZProduct T := by
  refine ⟨B_necessary _ (by decide) (by decide) (by decide), fun h => ?_⟩
  obtain ⟨a,b,c,f,ha,hb,hc,hf,af,bc,ab,fc,ac⟩ := B_data h
  refine ⟨![a,a,a,f,f], ![0,c,b,0,c], ?_, ?_, ?_⟩ <;>
    intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [testB₁, hb, hc, af, bc, ab, fc, ac, Ne.symm hb, Ne.symm hc, Ne.symm af,
      Ne.symm bc, Ne.symm ac]

theorem lemma2_B₂ : Occurs T testB₂ ↔ ZProduct T := by
  refine ⟨B_necessary _ (by decide) (by decide) (by decide), fun h => ?_⟩
  obtain ⟨a,b,c,f,ha,hb,hc,hf,af,bc,ab,fc,ac⟩ := B_data h
  refine ⟨![a,a,a,0,f], ![0,c,b,0,c], ?_, ?_, ?_⟩ <;>
    intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [testB₂, ha, hb, hc, hf, af, bc, ab, fc, ac, Ne.symm ha, Ne.symm hf,
      Ne.symm hb, Ne.symm hc, Ne.symm af, Ne.symm bc, Ne.symm ac]


/-- 四个值 0, x, y, z 两两不同。 -/
def Four (x y z : T) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

def LargeAnn (T : Type) [CommRing T] : Prop :=
  ∃ a x y z : T, a ≠ 0 ∧ Four x y z ∧ a*x = 0 ∧ a*y = 0 ∧ a*z = 0

def LargeImage (T : Type) [CommRing T] : Prop :=
  ∃ a x y z : T, ZD a ∧ Four (a*x) (a*y) (a*z)

private theorem translate {a b c d : T} (ba : b ≠ a) (ca : c ≠ a) (da : d ≠ a)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : Four (b-a) (c-a) (d-a) :=
  ⟨sub_ne_zero.mpr ba, sub_ne_zero.mpr ca, sub_ne_zero.mpr da,
    fun e => bc (by simpa using e), fun e => bd (by simpa using e),
    fun e => cd (by simpa using e)⟩

private theorem star {p : Pattern 5} (h : Occurs T p)
    (hr : ∀ i, p.row 0 = p.row i) (hc : ∀ i j, p.col i = p.col j → i = j) :
    ∃ (a : T) (c : Fin 5 → T), Function.Injective c ∧ Same p.sym (fun i => a * c i) := by
  obtain ⟨r,c,u,v,w⟩ := h
  have e : r = fun _ => r 0 := funext fun i => ((u 0 i).mp (hr i)).symm
  rw [e] at w
  exact ⟨r 0,c,fun i j h => hc i j ((v i j).mpr h), w⟩

theorem criterion_U : Occurs T testU ↔ LargeAnn T := by
  constructor
  · intro h
    obtain ⟨a,c,inj,s⟩ := star h (by decide) (by decide)
    have ha : a ≠ 0 := by
      rintro rfl
      exact (show testU.sym 0 ≠ testU.sym 4 by decide) ((s 0 4).mpr (by simp))
    refine ⟨a,c 1-c 0,c 2-c 0,c 3-c 0,ha,translate ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
    all_goals first | exact inj.ne (by decide) | rw [mul_sub, sub_eq_zero]; exact (s _ _).mp rfl
  · rintro ⟨a,x,y,z,ha,⟨hx,hy,hz,xy,xz,yz⟩,ax,ay,az⟩
    have : Nontrivial T := ⟨a,0,ha⟩
    have aux (t : T) (e : a*t = 0) : t ≠ 1 := fun h => ha (by simpa [h] using e)
    have x1 := aux x ax
    have y1 := aux y ay
    have z1 := aux z az
    refine ⟨fun _ => a, ![0,x,y,z,1], ?_, ?_, ?_⟩ <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [testU, ax, ay, az] <;> grind

theorem criterion_V : Occurs T testV ↔ LargeImage T := by
  constructor
  · intro h
    obtain ⟨a,c,inj,s⟩ := star h (by decide) (by decide)
    have diff (i j : Fin 5) (h : testV.sym i ≠ testV.sym j) :
        a * c i ≠ a * c j := mt (s i j).mpr h
    refine ⟨a,c 2-c 0,c 3-c 0,c 4-c 0,
      zd_of_repeat (inj.ne (show (0 : Fin 5) ≠ 1 by decide)) ((s 0 1).mp rfl), ?_⟩
    simp only [mul_sub]
    apply translate <;> apply diff <;> decide
  · rintro ⟨a,x,y,z,⟨b,hb,ab⟩,⟨hx,hy,hz,xy,xz,yz⟩⟩
    refine ⟨fun _ => a, ![0,b,x,y,z], ?_, ?_, ?_⟩ <;>
      intro i j <;> fin_cases i <;> fin_cases j <;>
      simp [testV, ab] <;> grind [mul_zero]

end RingPatterns
