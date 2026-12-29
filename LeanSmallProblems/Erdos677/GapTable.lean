module

public import LeanSmallProblems.Erdos677.GapPell

/-!
# 在同一条等差数列上让每行同时承载大因子

第一次指定相邻两行。此后整张表的归一化值始终严格落在这两行原值之间。
-/

@[expose] public section
namespace Erdos677.GapTable
open Finset

variable {k z d N b H i : ℕ} {q : ℕ → ℕ}

def Table (k z d : ℕ) (q : ℕ → ℕ) :=
  (∏ l ∈ range k, q l) = d ∧ ∀ l < k, q l ^ 2 ∣ z + k * l

lemma step (hk : 0 < k) (hi : i + 1 < k) (ha : k ^ 2 < 4 * (z + k * i))
    (hN : 0 < N) (hd : 0 < d) (ht : Table k z d q) (H : ℕ) :
    ∃ z' d' q', Table k z' d' q' ∧ z' ≡ z [MOD N] ∧ d' ≡ d [MOD N] ∧
      d < d' ∧ H < d' ∧ (∀ l, q l ≤ q' l) ∧ H < q' i ∧ H < q' (i + 1) ∧
      ∃ t, 1 < t ∧ d' = d * t ∧
      z + (z + k * i) * t + k ^ 2 < z' + (z + k * i) ∧
      z' + (z + k * i + k) + k ^ 2 < z + (z + k * i + k) * t ∧
      ∃ u v, t = u * v ∧ H < v ∧ z' + k * i = (z + k * i) * u ^ 2 ∧
        z' + k * i + k = (z + k * i + k) * v ^ 2 := by
  obtain ⟨u, v, w, hv, hu, hun, hvn, hw, he, hf⟩ := GapPell.move hk ha
    (show 0 < N * d ^ 2 by positivity) (H + k ^ 2)
  let f (j t l : ℕ) := if l = j then t else 1
  let q' (l : ℕ) := q l * f i u l * f (i + 1) v l
  have hq (l : ℕ) (hl : l < k) : q l ∣ d :=
    ht.1 ▸ dvd_prod_of_mem q (mem_range.mpr hl)
  have hd' : d < d * (u * v) := by
    exact (Nat.mul_one d).symm.trans_lt (Nat.mul_lt_mul_of_pos_left
      (one_lt_mul_of_lt_of_le (by omega) (by omega)) hd)
  have hm : N ∣ N * d ^ 2 := dvd_mul_right _ _
  have hq' : ∀ l, q l ≤ q' l := by
    intro l
    exact (Nat.le_mul_of_pos_right _ (show 0 < f i u l by unfold f; split <;> omega)).trans
      (Nat.le_mul_of_pos_right _ (by unfold f; split <;> omega))
  have hf' : 0 < z + k * i := by omega
  have h₁ : (z + k * i) * (u * v) + k ^ 2 < w + (z + k * i) := by
    rw [he, pow_two u]
    have h := Nat.mul_le_mul_left ((z + k * i) * u) hu
    have hl := Nat.le_mul_of_pos_left u hf'
    simp only [Nat.succ_eq_add_one, mul_add, mul_one, mul_assoc] at h
    omega
  have h₂ : w + (z + k * i + k) + k ^ 2 < (z + k * i + k) * (u * v) := by
    rw [hf, pow_two v, mul_comm u v]
    have h := Nat.mul_le_mul_left ((z + k * i + k) * v) hu
    have hl := Nat.le_mul_of_pos_left v (show 0 < z + k * i + k by omega)
    simp only [Nat.succ_eq_add_one, mul_add, mul_one, mul_assoc] at h
    omega
  refine ⟨z + w, d * (u * v), q', ⟨?_, ?_⟩, ?_, ?_, hd', ?_, hq', ?_, ?_, u * v,
    one_lt_mul_of_lt_of_le (by omega) (by omega), rfl, by omega, by omega,
    u, v, rfl, by omega, by omega, by omega⟩
  · simp only [q', prod_mul_distrib, ht.1]
    simp [f, hi, show i < k by omega, mul_assoc]
  · intro l hl
    by_cases h : l = i
    · subst l
      simp only [q', f, ite_true, show ¬i = i + 1 by omega, ite_false, mul_one, mul_pow]
      rw [show z + w + k * i = (z + k * i) * u ^ 2 by omega]
      exact mul_dvd_mul (ht.2 _ hl) dvd_rfl
    by_cases h' : l = i + 1
    · subst l
      simp only [q', f, h, ite_false, ite_true, mul_one, mul_pow]
      rw [show z + w + k * (i + 1) = (z + k * i + k) * v ^ 2 by rw [mul_add, mul_one]; omega]
      exact mul_dvd_mul (by simpa [mul_add, add_assoc] using ht.2 _ hl) dvd_rfl
    simp only [q', f, h, h', ite_false, mul_one, add_right_comm z w]
    exact dvd_add (ht.2 _ hl) ((pow_dvd_pow_of_dvd (hq l hl) 2).trans
      ((dvd_mul_left _ _).trans hw))
  · simpa using (Nat.modEq_zero_iff_dvd.mpr (hm.trans hw)).add_left z
  · simpa using (((hun.of_dvd hm).mul (hvn.of_dvd hm)).mul_left d)
  · exact lt_of_lt_of_le (show H < v by omega) ((Nat.le_mul_of_pos_left _ (by omega : 0 < u)).trans
      (Nat.le_mul_of_pos_left _ hd))
  · simpa [q', f] using lt_of_lt_of_le (show H < u by omega)
      (Nat.le_mul_of_pos_left u (Nat.pos_of_dvd_of_pos (hq i (by omega)) hd))
  · simpa [q', f] using lt_of_lt_of_le (show H < v by omega)
      (Nat.le_mul_of_pos_left v (Nat.pos_of_dvd_of_pos (hq (i + 1) hi) hd))

def Band (k b z d : ℕ) := b * d < z ∧ z + k * (k - 1) < (b + k) * d

lemma keep {x e j t w : ℕ} (hs : Band k b x e) (hj : j + 1 < k) (ht' : 1 < t)
    (hl₁ : x + (x + k * j) * t + k ^ 2 < w + (x + k * j))
    (hl₂ : w + (x + k * j + k) + k ^ 2 < x + (x + k * j + k) * t) :
    Band k b w (e * t) := by
  obtain ⟨h₁, h₂⟩ := hs
  constructor
  · have h := Nat.mul_le_mul_left (t - 1) (show b * e ≤ x + k * j by omega)
    have hm : (t - 1) * (x + k * j) + (x + k * j) = (x + k * j) * t := by
      rw [mul_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hn : (t - 1) * (b * e) + (b * e) = b * (e * t) := by
      rw [mul_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
        mul_assoc]
    omega
  · have hkk : x + k * j + k ≤ x + k * (k - 1) := by
      rw [add_assoc, ← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have h := Nat.mul_le_mul_left (t - 1) (show x + k * j + k ≤ (b + k) * e by omega)
    have hm : (t - 1) * (x + k * j + k) + (x + k * j + k) = (x + k * j + k) * t := by
      rw [mul_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hn : (t - 1) * ((b + k) * e) + ((b + k) * e) = (b + k) * (e * t) := by
      rw [mul_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega),
        mul_assoc]
    omega

lemma fill (hk : 2 ≤ k) (hN : 0 < N) (ht : Table k z d q)
    (hd : k ^ 2 < d) (hb : 0 < b) (hs : Band k b z d) (H : ℕ) (S : Finset ℕ) :
    ∃ z' d' q', Table k z' d' q' ∧ Band k b z' d' ∧ z' ≡ z [MOD N] ∧
      d' ≡ d [MOD N] ∧ d ≤ d' ∧ ∀ l ∈ S, l < k → H < q' l := by
  induction S using Finset.induction_on with
  | empty => exact ⟨z, d, q, ht, hs, .refl _, .refl _, le_rfl, by simp⟩
  | @insert l S _ ih =>
    obtain ⟨x, e, f, hf, ⟨h₁, h₂⟩, hx, he, hle, hs'⟩ := ih
    by_cases hl : l < k
    · let j := min l (k - 2)
      have hj : j + 1 < k := by unfold j; omega
      have hz : k ^ 2 < 4 * (x + k * j) := by
        have := Nat.le_mul_of_pos_left e hb
        omega
      obtain ⟨x', e', f', hf', hx', he', he₁, _, hge, hj₁, hj₂, t, ht', rfl, hl₁, hl₂, _⟩ :=
        step (by omega) hj hz hN (by omega) hf H
      refine ⟨x', _, f', hf', ⟨?_, ?_⟩, hx'.trans hx, he'.trans he, by omega, ?_⟩
      · exact (keep ⟨h₁, h₂⟩ hj ht' hl₁ hl₂).1
      · exact (keep ⟨h₁, h₂⟩ hj ht' hl₁ hl₂).2
      · intro m hm hmk
        rcases mem_insert.mp hm with rfl|h
        · rcases (show m = j ∨ m = j + 1 by unfold j; omega) with h|h
          · exact h.symm ▸ hj₁
          exact h.symm ▸ hj₂
        exact (hs' m h hmk).trans_le (hge m)
    refine ⟨x, e, f, hf, ⟨h₁, h₂⟩, hx, he, hle, fun m hm hmk => hs' m ?_ hmk⟩
    exact (mem_insert.mp hm).resolve_left (by omega)

theorem realize (hk : 2 ≤ k) (hi : i + 1 < k) (ha : k ^ 2 < 4 * (z + k * i))
    (hN : 0 < N) (H : ℕ) :
    ∃ z' d q, Table k z' d q ∧ Band k (z + k * i) z' d ∧ z' ≡ z [MOD N] ∧
      d ≡ 1 [MOD N] ∧ H + k ^ 2 < d ∧ ∀ l < k, H < q l := by
  have ht : Table k z 1 (fun _ => 1) := by simp [Table]
  obtain ⟨w, e, f, hf, hw, he, _, hl, _, _, _, t, _, he', h₁, h₂, _⟩ :=
    step (by omega) hi ha hN (by omega) ht (H + k ^ 2)
  rw [one_mul] at he'
  have hu := Nat.mul_le_mul_left k (show i + 1 ≤ k by omega)
  rw [mul_add, mul_one, ← sq] at hu
  have hv : k * (k - 1) ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  have hs : Band k (z + k * i) w e := by rw [he']; constructor <;> omega
  obtain ⟨x, d, q, hq, hb, hx, hd, hle, hr⟩ := fill hk hN hf (by omega) (by omega) hs H (range k)
  exact ⟨x, d, q, hq, hb, hx.trans hw, hd.trans he, by omega, fun l h => hr l (mem_range.mpr h) h⟩

/-- 最后再动前两行。新乘子可以大于任何根据旧表给出的门槛。 -/
theorem finish (hk : 2 ≤ k) (hi : i + 1 < k) (ha : k ^ 2 < 4 * (z + k * i))
    (hN : 0 < N) (H : ℕ) (F : ℕ → ℕ → ℕ) :
    ∃ z' d q, Table k z' d q ∧ Band k (z + k * i) z' d ∧ z' ≡ z [MOD N] ∧
      d ≡ 1 [MOD N] ∧ H + k ^ 2 < d ∧ (∀ l < k, H < q l) ∧
      ∃ s r u v, 0 < s ∧ d = r * (u * v) ∧ F s r < v ∧ z' + k = (s + k) * v ^ 2 ∧
        s * u ^ 2 + k = (s + k) * v ^ 2 := by
  obtain ⟨s, r, f, hf, hs, hz, hr, hd, hl⟩ := realize hk hi ha hN H
  have hp : k ^ 2 < 4 * s := by
    have := Nat.le_mul_of_pos_left r (by omega : 0 < z + k * i)
    have := hs.1
    omega
  have hj : 0 + 1 < k := by omega
  obtain ⟨w, d, q, hq, hw, he, hg, _, hm, _, _, t, ht, rfl, h₁, h₂, u, v, rfl, hv, hu, hu'⟩ :=
    step (by omega) hj (by simpa using hp) hN (by omega) hf (F s r)
  refine ⟨w, _, q, hq, keep hs hj ht h₁ h₂, hw.trans hz, he.trans hr, by omega,
    fun l h => (hl l h).trans_le (hm l), s, r, u, v, by omega, rfl, hv, ?_⟩
  simp only [mul_zero, add_zero] at hu hu'
  exact ⟨hu', by rw [← hu, hu']⟩

end Erdos677.GapTable
