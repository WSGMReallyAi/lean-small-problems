module

public import LeanSmallProblems.Erdos677.ReadWindow

/-!
# 一段位置以外的插值系数何时给出恰好的因子
-/

@[expose] public section
namespace Erdos677.ReadBlock
open Finset ReadBase ReadLocal ReadMass

def off (n t : ℕ) (S : Finset ℕ) :=
  ((range (n + 1)) \ S).gcd fun j => (coeff n t j).natAbs

def mass (n t : ℕ) (S : Finset ℕ) := S.lcm (part n t)

def width (n p : ℕ) := n - n % p ^ (Nat.log p n)

variable {n t i b w p d : ℕ} {S : Finset ℕ}

lemma test : d ∣ off n t S ↔ ∀ i ≤ n, i ∉ S → (d : ℤ) ∣ coeff n t i := by
  simp only [off,Finset.dvd_gcd_iff,mem_sdiff,mem_range,Nat.lt_succ_iff,
    Int.natCast_dvd,and_imp]

lemma sound (ht : n < t) (hs : S ⊆ range (n + 1)) :
    mass n t S ∣ off n t S := by
  apply Finset.lcm_dvd
  intro i hi
  apply test.mpr
  intro j hj he
  exact vanish ht (Nat.le_of_lt_succ (mem_range.mp (hs hi))) hj (by rintro rfl; contradiction)

lemma inside (ht : n < t) (hi : i ≤ n) (hd : 1 < d) (ha : d ∣ off n t S)
    (hb : d ∣ part n t i) : i ∈ S := by
  by_contra hf
  have h := forward hi ht hb i
  rw [delta hi hi,ite_eq_left rfl] at h
  have hz := (Int.modEq_zero_iff_dvd.mpr (test.mp ha i hi hf))
  have hh := Int.modEq_zero_iff_dvd.mp (h.symm.trans hz)
  have : d ∣ 1 := by exact_mod_cast hh
  exact hd.ne' (Nat.eq_one_of_dvd_one this)

lemma size (hn : 0 < n) (hp : p.Prime) :
    0 < width n p ∧ width n p ≤ n ∧ n < 2 * width n p ∧ p ^ (Nat.log p n) ∣ width n p := by
  let u := p ^ (Nat.log p n)
  have hu : 0 < u := pow_pos hp.pos _
  have hl : u ≤ n := Nat.pow_log_le_self p hn.ne'
  have hr := Nat.mod_lt n hu
  have he := Nat.mod_add_div n u
  have hx := Nat.le_mul_of_pos_right u (Nat.div_pos hl hu)
  change 0 < n - n % u ∧ n - n % u ≤ n ∧ n < 2 * (n - n % u) ∧ u ∣ n - n % u
  exact ⟨by omega,by omega,by omega,⟨n/u,by omega⟩⟩

theorem block (hn : 0 < n) (ht : n < t) (hs : S ⊆ range (n + 1))
    (ha : ∀ i ∈ S, b ≤ i ∧ i < b + w) (hw : ∀ p, p.Prime → w ≤ width n p) :
    off n t S = mass n t S := by
  refine Nat.dvd_antisymm ?_ (sound ht hs)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hd
  by_cases hz : a = 0
  · simp [hz]
  obtain ⟨hv,hl,_,he⟩ := size hn hp
  specialize hw p hp
  let c := min b (n + 1 - width n p)
  have hh : c + width n p ≤ n + 1 := by unfold c; omega
  obtain ⟨i,hi,_,_,hi'⟩ := ReadWindow.locate ht hh hv hl hp (Nat.pos_of_ne_zero hz) he
    (fun j hj hj' => test.mp hd j hj (by
      intro h
      have := ha j h
      unfold c at hj'
      omega))
  have hy : 1 < p ^ a := one_lt_pow₀ hp.one_lt hz
  exact hi'.trans (dvd_lcm (inside ht hi hy hd hi'))

theorem short (hn : 0 < n) (ht : n < t) (hs : S ⊆ range (n + 1))
    (ha : ∀ i ∈ S, b ≤ i ∧ i < b + w) (hw : 2 * w ≤ n + 2) :
    off n t S = mass n t S := by
  apply block hn ht hs ha
  intro p hp
  obtain ⟨_,_,h,_⟩ := size hn hp
  omega

end Erdos677.ReadBlock
