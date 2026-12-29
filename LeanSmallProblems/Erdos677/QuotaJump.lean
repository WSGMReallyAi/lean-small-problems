module

public import LeanSmallProblems.Erdos677.QuotaGap

/-!
# 两个行积相近而各自偏离真实步长时，同一起点的下界
-/

@[expose] public section
namespace Erdos677.QuotaJump
open Finset QuotaGap

variable {L x b c i j : ℕ}

theorem jump (hl : 0 < L) (hi : 0 < i) (hij : i < j) (hb : 0 < b)
    (hg : b + L * (j - i) < c) (h1 : b ∣ L * (x + i)) (h2 : c ∣ L * (x + j)) :
    (b + L * (j - i)) * c ≤ L * (x + j) * (c - b) := by
  obtain ⟨r,hr⟩ := h1
  obtain ⟨s,hs⟩ := h2
  have he : c*s = b*r + L * (j - i) := by
    rw [← hs,← hr,← Nat.left_distrib,add_assoc,Nat.add_sub_of_le hij.le]
  have hp : 0 < s := Nat.pos_of_mul_pos_left
    (show 0 < c*s by rw [← hs]; exact Nat.mul_pos hl (by omega))
  have hsr : s < r := by
    by_contra! h
    have hu := Nat.mul_le_mul_left b h
    have hv := Nat.le_mul_of_pos_right (L * (j - i)) hp
    have hw := Nat.mul_lt_mul_of_pos_right hg hp
    rw [Nat.add_mul] at hw
    omega
  have hx := Nat.mul_le_mul_left b hsr
  rw [Nat.mul_succ] at hx
  have hd : b + L * (j - i) ≤ s * (c - b) := by
    rw [mul_comm s,Nat.sub_mul,he]
    omega
  rw [hs,mul_assoc,mul_comm (b + _)]
  exact Nat.mul_le_mul_left _ hd

lemma row {S : Finset Cell} {m : Cell → ℕ} {d h : ℕ}
    (hv : QuotaBand.Valid L m S) (hh : h ∣ L) (ha : anchor m S d x) (i : ℕ) :
    h * (∏ z ∈ S.filter (fun z => z.1 = i), m z) ∣ L * (x + i) := by
  refine Nat.mul_dvd_mul hh ?_
  let T := S.filter (fun z => z.1 = i)
  have ht : T ⊆ S := filter_subset _ _
  rw [← lcm_eq_prod (s := T) (f := m) (hv.subset ht).pair]
  apply Finset.lcm_dvd
  intro z hz
  rw [← (mem_filter.mp hz).2]
  exact (ha z (ht hz)).1

theorem exclude (hl : 0 < L) (hi : 0 < i) (hij : i < j) (hb : 0 < b)
    (hg : b + L * (j - i) < c) {N : ℕ} (hw : L * (N + j) * (c - b) < (b + L * (j - i)) * c)
    (hx : x ≤ N) : ¬ (b ∣ L * (x + i) ∧ c ∣ L * (x + j)) := by
  rintro ⟨h1,h2⟩
  exact hw.not_ge ((jump hl hi hij hb hg h1 h2).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right hx _))))

end Erdos677.QuotaJump
