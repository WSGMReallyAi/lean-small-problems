module

public import LeanSmallProblems.Erdos677.ReadBad

/-!
# 只用两组公因数恢复整段。统一宽度的精确界
-/

@[expose] public section
namespace Erdos677.ReadHalf
open Finset ReadBase ReadLocal ReadMass ReadBlock ReadCover

variable {n t w p : ℕ} {S : Finset ℕ}

lemma prod (ht : n < t) (hs : S ⊆ range (n + 1)) :
    mass n t S = ∏ i ∈ S, part n t i :=
  lcm_eq_prod fun _ hi _ hj he => ReadMass.coprime ht
    (Nat.le_of_lt_succ (mem_range.mp (hs hi))) (Nat.le_of_lt_succ (mem_range.mp (hs hj))) he

lemma div (ht : n < t) (hs : S ⊆ range (n + 1)) :
    mass n t S * mass n t (range (n + 1) \ S) = modulus n t := by
  rw [prod ht hs,prod ht sdiff_subset,mul_comm,prod_sdiff hs]
  exact (prod ht (Subset.refl _)).symm

lemma splice (ht : n < t) (hs : S ⊆ range (n + 1)) (h₁ : hits n S)
    (h₂ : hits n (range (n + 1) \ S)) :
    off n t S * off n t (range (n + 1) \ S) = modulus n t := by
  rw [ReadCover.exact ht hs h₁,ReadCover.exact ht sdiff_subset h₂,div ht hs]

lemma half (hn : 0 < n) (ht : n < t) (hw : 2 * w ≤ n + 2) (hw' : n ≤ 2 * w) :
    off n t (range w) * off n t (range (n + 1) \ range w) = modulus n t := by
  have hs : range w ⊆ range (n+1) := range_mono (by omega)
  have ha : ∀ i ∈ range w, 0 ≤ i ∧ i < 0 + w := by simp
  have hb : ∀ i ∈ range (n+1) \ range w, w ≤ i ∧ i < w + (n+1-w) := by
    simp only [mem_sdiff,mem_range]
    intros
    omega
  rw [ReadBlock.short hn ht hs ha hw, ReadBlock.short hn ht sdiff_subset hb (by omega),div ht hs]

theorem sharp (hn : 0 < n) (hw : w ≤ n + 1) (H : ℕ) :
    (∀ t, H < t → n < t → off n t (range w) = mass n t (range w)) ↔
      ∀ p : ℕ, p.Prime → w ≤ width n p := by
  constructor
  · intro hh p hp
    have hc := (ReadBad.criterion hn (range_mono hw) H).mp hh
    obtain ⟨i,hi,hf,he⟩ := hc p hp 0 (Nat.zero_le _)
    have hd := Nat.dvd_of_mod_eq_zero he
    have hy := Nat.mod_add_div n (p ^ (Nat.log p n))
    have hz := Nat.mul_le_mul_left (p ^ (Nat.log p n))
      (Nat.div_le_div_right (c := p ^ (Nat.log p n)) hi)
    rw [Nat.mul_div_cancel' hd] at hz
    rw [mem_range] at hf
    unfold width
    omega
  · intro hd t _ ht
    exact block hn ht (range_mono hw) (b := 0) (by simp) hd

def pair (n t : ℕ) :=
  off n t (range ((n + 1)/2)) * off n t (range (n + 1) \ range ((n + 1)/2))

theorem interval (hn : 0 < n) (x : ℕ) :
    Nat.lcmUpto n * pair n (x+n+1) = lcmInterval x (n+1) := by
  unfold pair
  rw [half hn (by omega) (by omega) (by omega),whole]

theorem compare (hn : 0 < n) (x y : ℕ) :
    lcmInterval x (n+1) = lcmInterval y (n+1) ↔ pair n (x+n+1) = pair n (y+n+1) := by
  rw [← interval hn,← interval hn y,Nat.mul_right_inj (Nat.lcmUpto_pos _).ne']

end Erdos677.ReadHalf
