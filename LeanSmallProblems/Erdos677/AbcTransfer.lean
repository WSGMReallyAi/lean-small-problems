module

public import LeanSmallProblems.Erdos677.AbcBranch

/-!
# 将两个独立的一元证书接回完整乘积等式

左侧只控制指定辅助多项式及其根基。右侧只提供一个平方。
D 在共同整数处取同一个值。这里不把证书的存在作为无条件结论。
-/

@[expose] public section
namespace Erdos677.AbcTransfer
open Period AbcInput
variable {k A B m n : ℕ}

structure Certificate (k A B : ℕ) where
  N : ℕ
  w : ℕ
  C : ℕ
  T : ℕ
  E : ℕ
  D : ℕ → ℕ
  hn : 0 < N
  hw : 0 < w
  left : ∀ x, T ≤ x → ∃ v R : ℕ, 0 < v ∧ 0 < R ∧
    v * (v + w) ∣ R ^ E ∧ D (prodI x k * A) ∣ R ∧
    R ≤ C * x ^ (N + 1) ∧ x ^ N ≤ C * (v + w)
  right : ∀ y, T ≤ y → ∃ H : ℕ, H ^ 2 ∣ D (prodI y k * B) ∧
    (B * k * (y + 1)) ^ 2 ≤ C * H

def limit (s : Certificate k A B) (K : ℕ) :=
  max (B * k * s.T) ((s.C * s.w * K) ^ s.N * (s.C ^ 2 * s.w) ^ (s.N + 1))

lemma compare (hk : 0 < k) (ha : 0 < A)
    (he : prodI m k * A = prodI n k * B) : m ≤ B * k * (n + 1) := by
  have ht : B ≤ B ^ k := Nat.le_self_pow hk.ne' B
  have hp : n + k ≤ k * (n + 1) := by
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hk) _
  apply le_of_not_gt
  intro h
  apply (Nat.pow_lt_pow_left (lt_of_lt_of_le h (Nat.le_succ _)) hk.ne').not_ge
  calc
    _ ≤ prodI m k := pow_le_prodI _ _
    _ ≤ prodI m k * A := Nat.le_mul_of_pos_right _ ha
    _ = prodI n k * B := he
    _ ≤ (k * (n + 1)) ^ k * B ^ k :=
      Nat.mul_le_mul ((prodI_le_pow _ _).trans (Nat.pow_le_pow_left hp _)) ht
    _ = _ := by rw [← mul_pow, mul_assoc B k, mul_comm B]

theorem product (s : Certificate k A B) {K : ℕ} (hi : At s.N K)
    (hk : 0 < k) (ha : 0 < A) (hm : n < m)
    (he : prodI m k * A = prodI n k * B) : m ≤ limit s K := by
  have h := compare hk ha he
  rcases lt_or_ge n s.T with ht|ht
  · exact le_max_of_le_left (h.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨v,R,hv,hr,hu,hd,hc,hl⟩ := s.left m (ht.trans hm.le)
  obtain ⟨H,hs,hh⟩ := s.right n ht
  rw [he] at hd
  exact le_max_of_le_right (AbcBranch.bound s.hn hi (by omega) hv s.hw rfl hr hu (hs.trans hd)
    ((Nat.pow_le_pow_left h 2).trans hh) hc hl)

theorem interval (s : Certificate k (coef n m k) (coef m n k)) {K : ℕ}
    (hi : At s.N K) (hk : 0 < k) (hm : n + k ≤ m)
    (he : lcmInterval m k = lcmInterval n k) : m ≤ limit s K :=
  product s hi hk (coef_pos ..) (by omega) ((exact_ratio _ _ _).mp he)

theorem uniform (hk : 0 < k)
    (hs : ∀ A B, 0 < A → A < B → B ≤ Nat.lcmUpto k → Nonempty (Certificate k A B))
    (hi : ∀ N, 0 < N → ∃ K, At N K) :
    ∃ M : ℕ, ∀ m n, n + k ≤ m → lcmInterval m k = lcmInterval n k → m ≤ M := by
  classical
  let T := {z : ℕ × ℕ // 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ Nat.lcmUpto k}
  have hf : Set.Finite {z : ℕ × ℕ | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ Nat.lcmUpto k} := by
    refine ((Set.finite_Iic (Nat.lcmUpto k)).prod (Set.finite_Iic (Nat.lcmUpto k))).subset ?_
    intro z hz
    exact ⟨hz.2.1.le.trans hz.2.2,hz.2.2⟩
  let _ : Fintype T := hf.fintype
  let s (z : T) := Classical.choice (hs z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2)
  choose K hK using fun z : T => hi _ (s z).hn
  let f (z : T) := limit (s z) (K z)
  refine ⟨Finset.univ.sup f,fun m n hm he => ?_⟩
  have hd := squeeze (show m = n + (m - n) by omega) rfl (by omega) hk
  have hl : coef m n k ∣ Nat.lcmUpto k := (dvd_mul_left _ _).trans
    (hd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  let z : T := ⟨(coef n m k, coef m n k),coef_pos ..,Period.strict hk hm he,
    Nat.le_of_dvd (Nat.lcmUpto_pos _) hl⟩
  exact (interval (s z) (hK z) hk hm he).trans
    (Finset.le_sup (f := f) (Finset.mem_univ z))

end Erdos677.AbcTransfer
