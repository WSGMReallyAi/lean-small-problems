module

public import LeanSmallProblems.Erdos677.SlotSpan
public import LeanSmallProblems.Erdos677.SlotStop

/-!
# 把相等的区间最小公倍数转为既约分数的分子分母平衡

配对约分去掉的部分在两侧的最小公倍数中完全相同。
-/

@[expose] public section
namespace Erdos677.SlotBalance
open Finset MirrorCost SlotSpan

variable {S : Finset ℕ} {f g r c t : ℕ → ℕ} {n X d : ℕ}

lemma cut (hf : ∀ i ∈ S, 0 < f i) (he : ∀ i ∈ S, g i = f i + d) :
    (S.lcm f).gcd d = (S.lcm g).gcd d := by
  have hg (i) (hi : i ∈ S) : 0 < g i := by rw [he i hi]; exact Nat.add_pos_left (hf i hi) _
  refine Nat.dvd_antisymm (Nat.dvd_gcd (SlotError.total_gcd hf he) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _))
  apply StepDecode.detect (fun i hi => (hg i hi).ne')
  intro i hi
  rw [← (SlotError.shift (he i hi)).2]
  exact (Nat.gcd_dvd_right _ _).trans (dvd_lcm hi)

theorem cancel (hf : ∀ i ∈ S, 0 < f i) (hd : 0 < d) (he : ∀ i ∈ S, g i = f i + d) :
    S.lcm f = S.lcm g ↔ S.lcm (fun i => debt (f i) d) = S.lcm (fun i => debt (g i) d) := by
  rw [SlotError.collect hd,SlotError.collect hd]
  constructor
  · intro h
    rw [h]
  · intro h
    have e := congrArg (fun a => a * (S.lcm f).gcd d) h
    dsimp only [debt] at e
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),cut hf he,
      Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at e

def balanced (n : ℕ) (r c : ℕ → ℕ) :=
  (range (n + 1)).lcm r = (range (n + 1)).lcm (fun i => r i + c i)

def primitive (n : ℕ) (r c : ℕ → ℕ) :=
  ∀ i ≤ n, 0 < r i ∧ 0 < c i ∧ (r i).Coprime (c i)

lemma single {a b u : ℕ} (hu : 0 < u) (ha : a.Coprime b) :
    debt (a * u) (b * u) = a := by
  rw [debt,Nat.gcd_mul_right,ha.gcd_eq_one,one_mul,Nat.mul_div_cancel _ hu]

theorem read (hx : 0 < X) (hd : 0 < d) (hp : primitive n r c) (h : fit n X d r c t) :
    (range (n + 1)).lcm (fun i => X + i) = (range (n + 1)).lcm (fun i => X + d + i) ↔
      balanced n r c := by
  rw [cancel (fun i _ => Nat.add_pos_left hx i) hd (fun i _ => add_right_comm X d i)]
  have aux (i : ℕ) (hi : i ≤ n) :
      debt (X + i) d = r i ∧ debt (X + d + i) d = r i + c i := by
    have ht : 0 < t i := Nat.pos_of_ne_zero (fun he => by
      have hh := scaled h hi
      rw [he,mul_zero] at hh
      omega)
    have hh := (hp i hi).2.2
    rw [(h i hi).1,(h i hi).2,← scaled h hi]
    exact ⟨single ht hh,single ht (by simpa using hh)⟩
  have eq₁ := Finset.lcm_congr (s₁ := range (n + 1)) rfl
    (fun i hi => (aux i (Nat.le_of_lt_succ (mem_range.mp hi))).1)
  have eq₂ := Finset.lcm_congr (s₁ := range (n + 1)) rfl
    (fun i hi => (aux i (Nat.le_of_lt_succ (mem_range.mp hi))).2)
  rw [balanced,eq₁,eq₂]

theorem encode (n : ℕ) (hx : 0 < X) (hd : 0 < d) :
    ∃ r c t, primitive n r c ∧ fit n X d r c t := by
  refine ⟨fun i => (X + i) / (X + i).gcd d,fun i => d / (X + i).gcd d,
    fun i => (X + i).gcd d,?_,?_⟩
  · intro i _
    have h := Nat.gcd_pos_of_pos_right (X+i) hd
    exact ⟨SlotError.pos (Nat.add_pos_left hx i) d,
      Nat.div_pos (Nat.gcd_le_right _ hd) h,Nat.coprime_div_gcd_div_gcd h⟩
  · intro i _
    dsimp
    rw [add_mul,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),add_right_comm X d i]
    exact ⟨rfl,rfl⟩

end Erdos677.SlotBalance
