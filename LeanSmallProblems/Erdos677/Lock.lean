module

public import LeanSmallProblems.Erdos677.Gate

/-!
# 任意仿射整除条件的联合周期、最小起点与有限高度

每个条件保留系数与模数的公因子。所有周期取最小公倍数，
不要求条件互素，也不要求从完整的格子矩阵出发。
-/

@[expose] public section
namespace Erdos677.Height
open Finset

structure Test where
  a : ℤ
  b : ℤ
  q : ℕ
  pos : 0 < q

namespace Test

def accepts (t : Test) (m : ℕ) : Prop := (t.q : ℤ) ∣ t.a * m + t.b
def cycle (t : Test) := t.q / t.q.gcd t.a.natAbs

theorem positive (t : Test) : 0 < t.cycle :=
  Nat.div_pos (Nat.gcd_le_left _ t.pos) (Nat.gcd_pos_of_pos_left _ t.pos)

theorem congruent {t : Test} {m x : ℕ} (hm : t.accepts m) :
    t.accepts x ↔ x ≡ m [MOD t.cycle] := by
  unfold accepts at *
  constructor
  · intro hx
    have he : t.a * (x : ℤ) ≡ t.a * m [ZMOD (t.q : ℤ)] :=
      Int.ModEq.add_right_cancel' t.b (Int.modEq_iff_dvd.mpr (dvd_sub hm hx))
    have hh := Int.ModEq.cancel_left_div_gcd (by exact_mod_cast t.pos : (0 : ℤ) < t.q) he
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast,← Int.natCast_ediv,Int.natCast_modEq_iff] at hh
    exact hh
  intro hx
  have hd : t.q.gcd t.a.natAbs * t.cycle = t.q :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hh : (t.q : ℤ) ∣ t.a * ((m : ℤ) - x) := by
    have := mul_dvd_mul (Int.natCast_dvd.mpr (Nat.gcd_dvd_right t.q t.a.natAbs)) hx.dvd
    rwa [← Nat.cast_mul,hd] at this
  rw [mul_sub] at hh
  exact (dvd_sub_right hm).mp (by simpa only [add_sub_add_right_eq_sub] using hh)

end Test

variable {ι : Type*} {s : Finset ι} {T : ι → Test} {m x : ℕ}

def joint (s : Finset ι) (T : ι → Test) (m : ℕ) := ∀ i ∈ s, (T i).accepts m
def step (s : Finset ι) (T : ι → Test) := s.lcm fun i ↦ (T i).cycle

theorem step_pos (s : Finset ι) (T : ι → Test) : 0 < step s T :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ ↦ (T i).positive.ne')

theorem joint_iff (h : joint s T m) : joint s T x ↔ x ≡ m [MOD step s T] := by
  constructor
  · intro hx
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    exact lcm_dvd fun i hi ↦ Int.natCast_dvd.mp ((Test.congruent (h i hi)).mp (hx i hi)).dvd
  · exact fun hx i hi ↦ (Test.congruent (h i hi)).mpr
      (hx.of_dvd (dvd_lcm (f := fun j ↦ (T j).cycle) hi))

/-- 以任一已知解为代表，取不低于 lo 的第一个解。 -/
def firstAt (lo r q : ℕ) := lo + (r % q + (q - lo % q)) % q

theorem first_spec (lo r : ℕ) {q : ℕ} (hq : 0 < q) :
    lo ≤ firstAt lo r q ∧ firstAt lo r q < lo + q ∧ firstAt lo r q ≡ r [MOD q] := by
  refine ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Nat.mod_lt _ hq) _,?_⟩
  change (lo + (r % q + (q - lo % q)) % q) % q = r % q
  rw [Nat.add_mod_mod,← Nat.mod_add_mod lo q,show lo % q + (r % q + (q - lo % q)) =
    q + r % q by have := Nat.mod_lt lo hq; omega,Nat.add_mod_left,Nat.mod_mod]

theorem minimum (lo : ℕ) (h : joint s T m) :
    let H := firstAt lo m (step s T)
    lo ≤ H ∧ joint s T H ∧ ∀ x, lo ≤ x → joint s T x →
      H ≤ x ∧ (x = H ∨ H + step s T ≤ x) := by
  obtain ⟨ha,hb,hc⟩ := first_spec lo m (step_pos s T)
  intro H
  refine ⟨ha,(joint_iff h).mpr hc,fun x hx he ↦ ?_⟩
  have hd : H ≡ x [MOD step s T] := hc.trans ((joint_iff h).mp he).symm
  have hl : H ≤ x := hd.le_of_lt_add (hb.trans_le (Nat.add_le_add_right hx _))
  refine ⟨hl,?_⟩
  by_cases ht : x < H + step s T
  · exact Or.inl (Nat.le_antisymm (hd.symm.le_of_lt_add ht) hl)
  · exact Or.inr (le_of_not_gt ht)

/-- 限高小于第二个候选时，非周期、任意多的附加约束只需在首项上验证。 -/
theorem bounded {lo hi : ℕ} (h : joint s T m) (P : ℕ → Prop)
    (ht : hi < firstAt lo m (step s T) + step s T) :
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ joint s T x ∧ P x) ↔
      firstAt lo m (step s T) ≤ hi ∧ P (firstAt lo m (step s T)) := by
  obtain ⟨ha,hb,hc⟩ := minimum lo h
  constructor
  · rintro ⟨x,hx,hu,hj,hp⟩
    have hh := ((hc x hx hj).2).resolve_right (not_le.mpr (hu.trans_lt ht))
    exact hh ▸ (show x ≤ hi ∧ P x from ⟨hu,hp⟩)
  · exact fun hh ↦ ⟨_,ha,hh.1,hb,hh.2⟩

end Erdos677.Height
