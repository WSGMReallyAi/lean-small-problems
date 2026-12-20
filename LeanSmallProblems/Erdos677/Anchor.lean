module

public import LeanSmallProblems.Erdos677.SmallMass

/-!
# 一个删格行积控制整个反例

只给某一行去掉任意一格后的乘积上界。无需给出该格、其所在列或起点上界。
-/

@[expose] public section
namespace Erdos677.Height
open Finset Packets

variable {m n k i j B : ℕ}

def restRow (m n k i j : ℕ) :=
  ∏ b ∈ (Ioc 0 k).erase j, packet m n k (i,b)

theorem anchor (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k) :
    m + i < 2 * Nat.lcmUpto k ^ 3 * (low m k i * restRow m n k i j) ^ 2 := by
  have hh := (left_start hk hm he).1
  have hx := mem_Ioc.mp hi
  have hy := mem_Ioc.mp hj
  apply Cross.no_small_multiplier (y := n+j) (by omega) hm he
    (mem_Ioc.mpr (by omega)) (mem_Ioc.mpr (by omega))
  · exact Nat.mul_pos (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _))
      (prod_pos fun _ hb ↦ packet_pos _ _ _ (mem_product.mpr ⟨hi,(mem_erase.mp hb).2⟩))
  · have hh' : m + i = low m k i * restRow m n k i j * packet m n k (i,j) := by
      rw [mul_assoc,restRow,prod_erase_mul _ _ hj]
      exact (edges he hi).1
    rw [hh']
    exact Nat.mul_dvd_mul_left _ ((packet_dvd _ _ _ _).trans (Nat.gcd_dvd_right _ _))

def ceiling (k B : ℕ) := 2 * Nat.lcmUpto k ^ 5 * B ^ 2

def anchored (m n k B : ℕ) :=
  ∃ i ∈ Ioc 0 k, ∃ j ∈ Ioc 0 k, restRow m n k i j ≤ B

theorem anchor_bound (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k)
    (hb : anchored m n k B) : m < ceiling k B := by
  obtain ⟨i,hi,j,hj,h⟩ := hb
  apply lt_of_le_of_lt (Nat.le_add_right m i)
  apply lt_of_lt_of_le (anchor hk hm he hi hj)
  have ht : low m k i ≤ Nat.lcmUpto k := Nat.gcd_le_right _ (Nat.lcmUpto_pos _)
  unfold ceiling
  convert Nat.mul_le_mul_left (2 * Nat.lcmUpto k ^ 3)
    (Nat.pow_le_pow_left (Nat.mul_le_mul ht h) 2) using 1
  ring

/-- 只需枚举右起点。左起点加一必须是右段最小公倍数的因子。 -/
def pool (k H : ℕ) : Finset (ℕ × ℕ) :=
  (range H).biUnion fun x ↦ (lcmI x k).divisors.image fun d ↦ (x,d-1)

def solve (k H : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] : Finset (ℕ × ℕ) :=
  (pool k H).filter fun z ↦ z.2 + k ≤ z.1 ∧ lcmI z.1 k = lcmI z.2 k ∧ P z.1 z.2

theorem solve_iff (hk : 0 < k) {H : ℕ} {P : ℕ → ℕ → Prop} [DecidableRel P] :
    (m,n) ∈ solve k H P ↔ m < H ∧ n + k ≤ m ∧ lcmInterval m k = lcmInterval n k ∧ P m n := by
  simp only [solve,mem_filter,← lcmInterval_eq_lcmI,pool,mem_biUnion,mem_range,mem_image,
    Nat.mem_divisors,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x,hx,_,_,rfl,_⟩,h⟩
    exact ⟨hx,h⟩
  · rintro ⟨hx,hm,he,h⟩
    refine ⟨⟨m,hx,n+1,⟨?_,(lcmInterval_pos m k).ne'⟩,rfl,rfl⟩,hm,he,h⟩
    rw [he]
    exact dvd_lcmInterval (by omega) (by omega)

instance (k B : ℕ) : DecidableRel (fun m n ↦ anchored m n k B) := by
  intro m n
  unfold anchored
  infer_instance

theorem anchored_iff (hk : 0 < k) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (m,n) ∈ solve k (ceiling k B) (fun x y ↦ anchored x y k B ∧ P x y) ↔
    n + k ≤ m ∧ lcmInterval m k = lcmInterval n k ∧ anchored m n k B ∧ P m n := by
  rw [solve_iff hk]
  exact ⟨And.right,fun h ↦ ⟨anchor_bound hk h.1 h.2.1 h.2.2.1,h⟩⟩

end Erdos677.Height
