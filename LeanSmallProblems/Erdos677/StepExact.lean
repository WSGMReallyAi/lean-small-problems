module

public import LeanSmallProblems.Erdos677.StepDecode
public import LeanSmallProblems.Erdos677.MirrorCost

/-!
# 连续项的精确补偿倍数向量

允许总最小公倍数变化，保留所有不超过 k 的除数。
刻画任意高处可实现的补偿倍数，不预设各列的相对大小。
-/

@[expose] public section
namespace Erdos677.StepExact
open Finset

variable {k Y : ℕ} {V b : ℕ → ℕ}

def valid (k Y : ℕ) (V b : ℕ → ℕ) :=
  ∀ i < k, V i * b i = Y + i ∧ V i = (Y + i).gcd ((range k).lcm V) ∧
    ∀ d, d ≤ k → d ∣ Y + i → d ∣ V i

lemma small {u v d : ℕ} (hu : u ^ k ∣ v) (hd : 0 < d) (hk : d ≤ k)
    (h : d ∣ v * u) : d ∣ v := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp he
  by_cases hc : p ∣ u
  · have hl : e ≤ k := ((Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_of_dvd hd he)).trans hk
    exact (pow_dvd_pow_of_dvd hc e).trans ((pow_dvd_pow u hl).trans hu)
  exact ((hp.coprime_iff_not_dvd.mpr hc).pow_left e).dvd_of_dvd_mul_right (he.trans h)

lemma close {i j d : ℕ} (hi : i < k) (hj : j < k) (hne : i ≠ j)
    (h : d ∣ Y + i) (h' : d ∣ Y + j) : d ≤ k := by
  rcases lt_or_gt_of_ne hne with he|he
  · exact (Nat.le_of_dvd (by omega) (Nat.dvd_sub h' h)).trans (by omega)
  · exact (Nat.le_of_dvd (by omega) (Nat.dvd_sub h h')).trans (by omega)

lemma build (hy : 0 < Y) (hf : ∀ i < k, V i * b i = Y + i)
    (hu : ∀ i < k, b i ^ k ∣ V i) : valid k Y V b := by
  have h₁ (i) (hi : i < k) : V i ∣ Y + i := by rw [← hf i hi]; exact dvd_mul_right _ _
  have h₂ (i) (hi : i < k) (d) (hd : d ≤ k) (he : d ∣ Y + i) : d ∣ V i := by
    apply small (hu i hi) (Nat.pos_of_dvd_of_pos he (by omega)) hd
    rwa [hf i hi]
  intro i hi
  refine ⟨hf i hi,Nat.dvd_antisymm (Nat.dvd_gcd (h₁ i hi) (dvd_lcm (mem_range.mpr hi))) ?_,
    h₂ i hi⟩
  rw [Nat.gcd_comm]
  apply StepDecode.detect (fun j hj => (Nat.pos_of_dvd_of_pos (h₁ j (mem_range.mp hj))
    (Nat.add_pos_left hy _)).ne')
  intro j hj
  rw [mem_range] at hj
  by_cases he : i = j
  · subst j
    exact Nat.gcd_dvd_left _ _
  exact h₂ i hi _ (close hi hj he (Nat.gcd_dvd_right _ _)
    ((Nat.gcd_dvd_left _ _).trans (h₁ j hj))) (Nat.gcd_dvd_right _ _)

lemma necessary (hy : 0 < Y) (hf : valid k Y V b) :
    Set.Pairwise (range k) (fun i j => (b i).Coprime (b j)) := by
  let G := (range k).lcm V
  have hb (i) (hi : i < k) : MirrorCost.debt (Y + i) G = b i := by
    have hp : 0 < V i := Nat.pos_of_dvd_of_pos (show V i ∣ Y + i by
      rw [← (hf i hi).1]; exact dvd_mul_right _ _) (by omega)
    unfold MirrorCost.debt G
    rw [← (hf i hi).2.1,← (hf i hi).1, Nat.mul_div_cancel_left _ hp]
  intro i hi j hj he
  rw [mem_coe,mem_range] at hi hj
  rw [← hb i hi,← hb j hj]
  exact MirrorCost.coprime (by omega) (((hf i hi).2.2 _
    (close hi hj he (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    (Nat.gcd_dvd_left _ _)).trans (dvd_lcm (mem_range.mpr hi)))

theorem realize (hb : ∀ i < k, 0 < b i)
    (hp : Set.Pairwise (range k) (fun i j => (b i).Coprime (b j))) (H : ℕ) :
    ∃ Y V, H < Y ∧ valid k Y V b := by
  let f := fun i => b i ^ (k + 1)
  have h₁ (i) (hi : i ∈ range k) : 0 < f i := pow_pos (hb i (mem_range.mp hi)) _
  obtain ⟨x,hx⟩ := StepDecode.lift (fun i hi => (h₁ i hi).ne') (by
    intro i hi j hj
    by_cases he : i = j
    · exact he ▸ Nat.ModEq.refl _
    have hc : (f i).Coprime (f j) := ((hp hi hj he).pow_left _).pow_right _
    rw [hc.gcd_eq_one]
    exact Nat.modEq_one)
  let P := ∏ i ∈ range k, f i
  let Y := x + (H + 1) * P
  have hy : H < Y :=
    (Nat.lt_succ_self H).trans_le ((Nat.le_mul_of_pos_right _
      (show 0 < P from prod_pos h₁)).trans (Nat.le_add_left _ _))
  have hd (i) (hi : i < k) : b i ^ k * b i ∣ Y + i := by
    rw [← pow_succ,show Y + i = x + i + (H + 1) * P by unfold Y; omega]
    exact dvd_add (hx i (mem_range.mpr hi))
      (dvd_mul_of_dvd_right (dvd_prod_of_mem f (mem_range.mpr hi)) _)
  let V := fun i => (Y + i) / b i
  have he (i) (hi : i < k) : V i * b i = Y + i :=
    Nat.div_mul_cancel ((dvd_mul_left _ _).trans (hd i hi))
  refine ⟨Y,V,hy,build (by omega) he ?_⟩
  intro i hi
  apply Nat.dvd_of_mul_dvd_mul_right (hb i hi)
  rw [he i hi]
  exact hd i hi

theorem iff_pairwise (hb : ∀ i < k, 0 < b i) :
    (∀ H, ∃ Y V, H < Y ∧ valid k Y V b) ↔
      Set.Pairwise (range k) (fun i j => (b i).Coprime (b j)) := by
  constructor
  · intro h
    obtain ⟨Y,V,hy,hf⟩ := h 0
    exact necessary hy hf
  · exact realize hb

end Erdos677.StepExact
