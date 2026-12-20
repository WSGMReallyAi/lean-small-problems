module

public import LeanSmallProblems.Erdos677.Height

/-!
# 由指定的互素矩阵恢复起点

格集的每个偏移函数给出一个标准代表元。全表高度约束下，
即使两个起点都未知，也只需检验一对代表元。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets Signal
open scoped Nat

structure Plan (k : ℕ) where
  u : ℕ × ℕ → ℕ
  pos : ∀ z ∈ grid k, 0 < u z
  pair : (↑(grid k) : Set (ℕ × ℕ)).Pairwise (fun i j ↦ (u i).Coprime (u j))

namespace Plan
variable {k : ℕ} (U : Plan k)

def W := ∏ z ∈ grid k, U.u z

def offset (a : ℕ × ℕ → ℕ) (z : ℕ × ℕ) := U.u z - a z % U.u z

def decode (a : ℕ × ℕ → ℕ) :=
  (Nat.chineseRemainderOfFinset (U.offset a) U.u (grid k)
    (fun i hi ↦ (U.pos i hi).ne') U.pair).val

def right := U.decode Prod.fst
def left := U.decode Prod.snd

theorem positive : 0 < U.W := prod_pos U.pos

theorem below (a) : U.decode a < U.W :=
  Nat.chineseRemainderOfFinset_lt_prod (U.offset a) U.u (fun i hi ↦ (U.pos i hi).ne') U.pair

theorem reads (a) (z) (hz : z ∈ grid k) : U.u z ∣ U.decode a + a z := by
  have h := (Nat.chineseRemainderOfFinset (U.offset a) U.u (grid k)
    (fun i hi ↦ (U.pos i hi).ne') U.pair).property z hz
  have ha : a z ≡ a z % U.u z [MOD U.u z] := (Nat.mod_mod _ _).symm
  apply Nat.modEq_zero_iff_dvd.mp
  apply (h.add ha).trans
  rw [offset,Nat.sub_add_cancel (Nat.mod_lt _ (U.pos z hz)).le]
  exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl

theorem decode_iff (a) (x : ℕ) :
    (∀ z ∈ grid k, U.u z ∣ x + a z) ↔ x ≡ U.decode a [MOD U.W] := by
  constructor
  · intro h
    have he (z) (hz : z ∈ grid k) : x ≡ U.decode a [MOD U.u z] :=
      Nat.ModEq.add_right_cancel' (a z) ((Nat.modEq_zero_iff_dvd.mpr (h z hz)).trans
        (Nat.modEq_zero_iff_dvd.mpr (U.reads a z hz)).symm)
    rw [Nat.modEq_iff_dvd,Int.natCast_dvd]
    refine prod_dvd_of_isRelPrime (fun _ hi _ hj hne ↦
      Nat.coprime_iff_isRelPrime.mp (U.pair hi hj hne)) ?_
    exact fun z hz ↦ Int.natCast_dvd.mp (he z hz).dvd
  · intro h z hz
    have hd : U.u z ∣ U.W := dvd_prod_of_mem U.u hz
    exact Nat.modEq_zero_iff_dvd.mp (((h.of_dvd hd).add_right (a z)).trans
      (Nat.modEq_zero_iff_dvd.mpr (U.reads a z hz)))

theorem standard (a) {x : ℕ} (h : ∀ z ∈ grid k, U.u z ∣ x + a z) :
    x % U.W = U.decode a := by
  have ht : x % U.W = U.decode a % U.W := (U.decode_iff a x).mp h
  rwa [Nat.mod_eq_of_lt (U.below a)] at ht

def realizes (m n : ℕ) := ∀ z ∈ grid k, packet m n k z = U.u z

variable {U} {m n : ℕ}
theorem total_eq (h : U.realizes m n) : total m n k = U.W := prod_congr rfl h

theorem residues (h : U.realizes m n) : m % U.W = U.right ∧ n % U.W = U.left := by
  constructor
  · apply U.standard Prod.fst
    intro z hz
    rw [← h z hz]
    exact (packet_dvd _ _ _ _).trans (Nat.gcd_dvd_left _ _)
  · apply U.standard Prod.snd
    intro z hz
    rw [← h z hz]
    exact (packet_dvd _ _ _ _).trans (Nat.gcd_dvd_right _ _)

theorem least (h : U.realizes m n) : U.right ≤ m ∧ U.left ≤ n := by
  obtain ⟨hm,hn⟩ := residues h
  rw [← hm,← hn]
  exact ⟨Nat.mod_le _ _,Nat.mod_le _ _⟩

theorem unique (hk : 0 < k) (hm : n + k ≤ m) (h : U.realizes m n) (hl : large m n k) :
    m = U.right ∧ n = U.left := by
  unfold large at hl
  rw [total_eq h] at hl
  have hu := period_bound hk (by omega : k ≤ m) hl
  have hh := residues h
  rwa [Nat.mod_eq_of_lt (by omega : m < U.W),Nat.mod_eq_of_lt (by omega : n < U.W)] at hh

/-- 任意附加约束可在解码之后同时检验。 -/
theorem feasible (hk : 0 < k) (P : ℕ → ℕ → Prop) :
    (∃ m n, n + k ≤ m ∧ U.realizes m n ∧ large m n k ∧ P m n) ↔
    U.left+k ≤ U.right ∧ U.realizes U.right U.left ∧
      prodI U.right k ≤ (k - 1)! * U.W * Nat.lcmUpto k ∧ P U.right U.left := by
  constructor
  · rintro ⟨m,n,hm,h,hl,hp⟩
    obtain ⟨rfl,rfl⟩ := unique hk hm h hl
    unfold large at hl
    rw [total_eq h] at hl
    exact ⟨hm,h,hl,hp⟩
  · rintro ⟨hm,h,hl,hp⟩
    exact ⟨_,_,hm,h,by rwa [large,total_eq h],hp⟩

/-- 若最小候选不满足联合条件，任何其他真实实现也必越过精确高度界。 -/
theorem reject (hk : 0 < k) (P : ℕ → ℕ → Prop)
    (bad : ¬ (U.left+k ≤ U.right ∧ U.realizes U.right U.left ∧ P U.right U.left))
    (hm : n + k ≤ m) (h : U.realizes m n) (hp : P m n) :
    (k - 1)! * U.W * Nat.lcmUpto k < prodI m k := by
  by_contra! hl
  apply bad
  obtain ⟨rfl,rfl⟩ := unique hk hm h (by rwa [large,total_eq h])
  exact ⟨hm,h,hp⟩

def actual (m n k : ℕ) : Plan k :=
  ⟨packet m n k,fun _ hz ↦ packet_pos m n k hz,fun _ hi _ hj he ↦
    Packets.coprime m n le_rfl hi hj he⟩

theorem actual_spec (m n k : ℕ) : (actual m n k).realizes m n := fun _ _ ↦ rfl

end Plan
end Erdos677.Height
