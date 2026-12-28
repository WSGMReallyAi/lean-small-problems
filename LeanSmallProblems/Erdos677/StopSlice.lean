module

public import LeanSmallProblems.Erdos677.EscapeTerminal
public import LeanSmallProblems.Erdos677.SymbolWitness
public import LeanSmallProblems.Erdos677.CutGrid
public import LeanSmallProblems.Erdos677.Anchor

/-!
# 间距有界时，行列同余何时成为完整判定

保留实际区间和实际格子。没有预设周期系数中必须出现特定素数。
有限判定同时对所有起点和长度成立，并不保证判定的结果为空。
-/

@[expose] public section
namespace Erdos677.StopSlice
open Finset Period EscapeTerminal SymbolMargins RoughGrid CrossMatrix CrossRecover

variable {m n k i d D q Q : ℕ}

def Check (m n k q : ℕ) : Prop :=
  2 ≤ k ∧ n + k ≤ m ∧ lcmInterval m k ∣ cap (m - n) ∧ lcmInterval n k ∣ cap (m - n) ∧
  coef n m k < coef m n k ∧
  coef n m k * smallProd m k = coef m n k * smallProd n k ∧
  (∀ i ∈ Ioc 0 k, R m k i ≡ (∏ j ∈ Ioc 0 k, Z m n k i j) [MOD q]) ∧
  (∀ j ∈ Ioc 0 k, R n k j ≡ (∏ i ∈ Ioc 0 k, Z m n k i j) [MOD q]) ∧
  ∀ i ∈ Ioc 0 k, ∀ j ∈ Ioc 0 k,
    lhs k (D₀ m n k) (Z m n k) i j = rhs m n k i j (Z m n k i j)

theorem real (hk : 2 ≤ k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (q : ℕ) : Check m n k q := by
  have hd := universal (by omega) hm he
  refine ⟨hk, hm, hd, he ▸ hd, strict (by omega) hm he, SymbolBarrier.small_balance hk he,
    fun i hi => ?_, fun j hj => ?_, fun _ hi _ hj => identity hk (by omega) he hi hj⟩
  · rw [R, row he hi]
  · rw [R, col he hj]

theorem weaken (hd : q ∣ Q) (h : Check m n k Q) : Check m n k q := by
  obtain ⟨ha,hb,hc,he,hf,hg,hr,hs,ht⟩ := h
  exact ⟨ha,hb,hc,he,hf,hg,fun i hi => (hr i hi).of_dvd hd,
    fun j hj => (hs j hj).of_dvd hd,ht⟩

lemma below (hd : d ≤ D) (hm : lcmInterval m k ∣ cap d) (hi : i ∈ Ioc 0 k) :
    m + i ≤ cap D := by
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
  exact Nat.le_of_dvd (Nat.lcmUpto_pos _) ((dvd_lcmInterval (by omega) (by omega)).trans
    (hm.trans (Nat.lcmUpto_dvd_lcmUpto (by omega))))

lemma margin_dvd (m n : ℕ) (hi : i ∈ Ioc 0 k) :
    (∏ j ∈ Ioc 0 k, Z m n k i j) ∣ m + i := by
  refine dvd_trans (b := ∏ j ∈ Ioc 0 k, Packets.packet m n k (i,j))
    (prod_dvd_prod_of_dvd _ _ fun j hj => divide k (packetPlus m n hi hj)) ?_
  exact (dvd_mul_left _ _).trans (CutGrid.factor hi m n).symm.dvd

lemma exchange (m n k i j : ℕ) : Z m n k i j = Z n m k j i := by
  simp only [Z, Packets.packet, Packets.cell, Nat.gcd_comm (m+i) (n+j)]

lemma lift_row (hi : i ∈ Ioc 0 k) (hl : m + i < q)
    (he : R m k i ≡ (∏ j ∈ Ioc 0 k, Z m n k i j) [MOD q]) :
    R m k i = ∏ j ∈ Ioc 0 k, Z m n k i j := by
  have hp : 0 < m+i := by have := mem_Ioc.mp hi; omega
  exact he.eq_of_lt_of_lt ((Nat.le_of_dvd hp (divide k hp)).trans_lt hl)
    ((Nat.le_of_dvd hp (margin_dvd m n hi)).trans_lt hl)

/-- 可在全部行列共有的精度上同时提升。 -/
theorem decisive (hd : m - n ≤ D) (hq : cap D < q) :
    Check m n k q ↔ 2 ≤ k ∧ n + k ≤ m ∧ lcmInterval m k = lcmInterval n k := by
  refine ⟨?_,fun ⟨hk,hm,he⟩ => real hk hm he q⟩
  rintro ⟨hk,hm,h₁,h₂,_,hs,hr,hc,_⟩
  refine ⟨hk,hm,(SymbolBarrier.criterion hk).mpr ⟨hs,?_⟩⟩
  have ha := prod_congr (s₁ := Ioc 0 k) rfl (fun i hi =>
    lift_row hi ((below hd h₁ hi).trans_lt hq) (hr i hi))
  have hb := prod_congr (s₁ := Ioc 0 k) rfl (fun j hj =>
    lift_row (n := m) hj ((below hd h₂ hj).trans_lt hq)
      (by simpa only [exchange m n] using hc j hj))
  unfold total
  rw [ha, hb, prod_comm]
  exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => exchange ..

/-- 有界间距上的完整有限集合，用正长度 k 的判定器，不要求 k ≥ 2。 -/
def casesUpTo (D : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Ioc 0 D).biUnion fun k =>
    ((Height.solve k (cap D) (fun _ _ => True)).filter fun z => z.1 - z.2 ≤ D).image
      (fun z => (k,z))

theorem mem_cases :
    (k,m,n) ∈ casesUpTo D ↔ 0 < k ∧ n + k ≤ m ∧ m - n ≤ D ∧
      lcmInterval m k = lcmInterval n k := by
  simp only [casesUpTo, mem_biUnion, mem_Ioc, mem_image, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨ha,_⟩, z, ⟨hz,hg⟩, rfl, rfl⟩
    obtain ⟨_,hm,he,_⟩ := (Height.solve_iff ha).mp hz
    exact ⟨ha,hm,hg,he⟩
  rintro ⟨hk,hm,hd,he⟩
  have hu := below hd (universal hk hm he) (i := 1) (mem_Ioc.mpr (by omega))
  exact ⟨k, ⟨hk,by omega⟩, (m,n),
    ⟨(Height.solve_iff hk).mpr ⟨by omega,hm,he,trivial⟩,hd⟩, rfl, rfl⟩

theorem statement : StatementFC ↔ ∀ D, casesUpTo D = ∅ := by
  constructor
  · intro h D
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨k,m,n⟩ hx
    obtain ⟨hk,hm,_,he⟩ := mem_cases.mp hx
    exact h m n k hk hm he
  intro h m n k hk hm he
  have hx := (mem_cases (D := m-n)).mpr ⟨hk,hm,le_rfl,he⟩
  rw [h] at hx
  exact notMem_empty _ hx

end Erdos677.StopSlice
