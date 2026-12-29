module

public import LeanSmallProblems.Erdos677.SyncBalance
public import LeanSmallProblems.Erdos677.SyncTotal
public import LeanSmallProblems.Erdos677.RationalHeight
public import LeanSmallProblems.Erdos677.StepSharp

/-!
# 给定实际起点后，整除数据与一个总积等式的全部解

只指定删后的两份标签能被实际项整除，同时要求总积比相符。
在末项界内，强迫每一项精确恢复，删因子则独立取遍显式的因子集合。
-/

@[expose] public section
namespace Erdos677.SyncFiber
open Finset SyncClear SyncPair SyncTotal

def test (n x d : ℕ) (Z t : ℕ → ℕ) :=
  (∀ i ∈ range (n + 1), 0 < Z i) ∧ (∀ i < n, Z i < Z (i + 1)) ∧
  legal (range (n + 1)) Z t d ∧ reads (range (n + 1)) Z t (row x) d ∧
  side (range (n + 1)) d (row x) Z = side (range (n + 1)) d Z (row x)

def equal (n d : ℕ) (Z t : ℕ → ℕ) :=
  SyncBalance.value (range (n + 1)) Z t =
    SyncBalance.value (range (n + 1)) (fun i => Z i + d) t

variable {n x y d : ℕ} {Z t : ℕ → ℕ}

lemma threshold (hv : 0 < x) (hb : x + d ≤ 4 * x) : d * d < 4 * mass x d := by
  unfold mass
  nlinarith [Nat.mul_le_mul_right d (show d ≤ 3 * x by omega),Nat.mul_pos hv hv]

lemma actual (hxy : x + (n + 1) ≤ y) (hb : OrderLoss.budget x y (n + 1)) :
    (y - x) * (y - x) < 4 * mass (x + 1 + n) (y - x) := by
  apply threshold (by omega)
  have := RationalHeight.ratio (Nat.succ_pos n) hxy hb
  omega

theorem classify (hx : 0 < x) (hd : 0 < d) (hb : d * d < 4 * mass (x + n) d) :
    test n x d Z t ↔ (∀ i ≤ n, Z i = x + i) ∧
      ∀ i ∈ range (n + 1), t i ∣ largest (range (n + 1)) (row x) d i := by
  constructor
  · rintro ⟨hz,ho,hl,hr,h⟩
    have he := (rigid hx hd hz (separate hz hl hr) ho hb).mp h
    refine ⟨he,maximum_iff.mp ?_⟩
    have ha (i) (hi : i ∈ range (n + 1)) : row x i = Z i :=
      (he i (Nat.le_of_lt_succ (mem_range.mp hi))).symm
    exact ⟨fun i hi => by rw [ha i hi]; exact hl.1 i hi,
      fun i hi j hj hij => by rw [ha j hj]; exact hl.2 i hi j hj hij⟩
  · rintro ⟨he,hf⟩
    have ha (i) (hi : i ∈ range (n + 1)) : Z i = row x i :=
      he i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hg := maximum_iff.mpr hf
    have hl : legal (range (n + 1)) Z t d :=
      ⟨fun i hi => by rw [ha i hi]; exact hg.1 i hi,
        fun i hi j hj hij => by rw [ha j hj]; exact hg.2 i hi j hj hij⟩
    refine ⟨fun i hi => by rw [ha i hi]; exact Nat.add_pos_left hx i,?_,hl,?_,?_⟩
    · intro i hi
      rw [he i hi.le,he (i + 1) hi]
      omega
    · intro i hi
      rw [ha i hi]
      have hu := hg.1 i hi
      have hv := hu.trans (Nat.gcd_dvd_left _ _)
      exact ⟨Nat.div_dvd_of_dvd hv,
        Nat.div_dvd_of_dvd (dvd_add hv (hu.trans (Nat.gcd_dvd_right _ _)))⟩
    · exact prod_congr rfl fun i hi => by rw [ha i hi]

lemma copy (hx : 0 < x) (hd : 0 < d) (hb : d * d < 4 * mass (x + n) d) :
    test n x d (row x) (largest (range (n + 1)) (row x) d) :=
  (classify hx hd hb).mpr ⟨fun _ _ => rfl,fun _ _ => dvd_rfl⟩

lemma compare (hd : 0 < d) (h : test n (x + 1) d Z t) (he : ∀ i ≤ n, Z i = x + 1 + i) :
    equal n d Z t ↔ lcmInterval (x + d) (n + 1) = lcmInterval x (n + 1) := by
  have ha (i) (hi : i ∈ range (n + 1)) := he i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hb (i) (hi : i ∈ range (n + 1)) : Z i + d = x + d + 1 + i := by rw [ha i hi]; omega
  rw [equal,SyncBalance.balance hd h.1 h.2.2.1,lcm_congr rfl ha,lcm_congr rfl hb,
    StepSharp.reindex,StepSharp.reindex,eq_comm]

theorem criterion (hxy : x + (n + 1) ≤ y) :
    lcmInterval y (n + 1) = lcmInterval x (n + 1) ↔
      OrderLoss.budget x y (n + 1) ∧
        ∃ Z t, test n (x + 1) (y - x) Z t ∧ equal n (y - x) Z t := by
  have hd : 0 < y - x := by omega
  have hx := Nat.succ_pos x
  have he : x + (y - x) = y := by omega
  constructor
  · intro h
    have hb := OrderLoss.necessary (Nat.succ_pos n) h
    have ht := copy hx hd (actual hxy hb)
    exact ⟨hb,_,_,ht,(compare hd ht (fun _ _ => rfl)).mpr (by rw [he,h])⟩
  · rintro ⟨hb,Z,t,ht,h⟩
    have hf := ((classify hx hd (actual hxy hb)).mp ht).1
    have := (compare hd ht hf).mp h
    rwa [he] at this

end Erdos677.SyncFiber
