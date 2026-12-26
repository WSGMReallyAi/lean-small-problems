module

public import LeanSmallProblems.TopKVoting.SortedAttack

/-! # Independent copies of a weighted prefix construction

Voters and radius vectors independently choose a copy. A foreign name
has radius one. Only names local to the voter can occur in the prefix.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.CopyBound
open Ballots Paper Mixed Biased TwoOmissions ReportFraction

/-- A weighted collection of priorities and radius vectors. The budget is
per ballot, not only in expectation over the electorate. -/
structure Pattern (C V S : Type) [Fintype C] [Fintype V] [Fintype S] (c ε : ℝ) where
  key : V → C → ℕ
  last : ℕ
  w : V → ℝ
  p : S → ℝ
  x : S → C → ℝ
  I : V → S → ℝ
  w0 : ∀ i, 0 ≤ w i
  p0 : ∀ s, 0 ≤ p s
  w1 : ∑ i, w i = 1
  p1 : ∑ s, p s = 1
  zero : ∀ s, ∃ a, x s a = 0
  box : ∀ s a, 0 ≤ x s a ∧ x s a ≤ 2
  I1 : ∀ i s, 1 ≤ I i s
  drop : ∀ i s a b, key i a ≤ last → key i a ≤ key i b → x s a - x s b ≤ I i s
  row : ∀ i, ∑ s, p s * I i s ≤ 1 + c
  col : ∀ a, 1 + (∑ i, w i * (if key i a ≤ last then (1 : ℝ) else 0)) - ε ≤
    ∑ s, p s * x s a

variable {C V S : Type} [Fintype C] [Fintype V] [Fintype S] {c ε : ℝ}
    {N n k : ℕ}

namespace Pattern
variable (P : Pattern C V S c ε)

def keyN (i : Fin N × V) (a : Fin N × C) : ℕ :=
  if i.1 = a.1 then P.key i.2 a.2 else P.last + 1

def rad (s : Fin N × S) (a : Fin N × C) : ℝ :=
  if s.1 = a.1 then P.x s.2 a.2 else 1

def cost (i : Fin N × V) (s : Fin N × S) : ℝ :=
  if i.1 = s.1 then P.I i.2 s.2 else 1

lemma dropN (i : Fin N × V) (s : Fin N × S) (a b : Fin N × C)
    (ha : P.keyN i a ≤ P.last) (hb : P.keyN i a ≤ P.keyN i b) :
    P.rad s a - P.rad s b ≤ P.cost i s := by
  have he : i.1 = a.1 := by by_contra hn; simp [keyN,hn] at ha
  by_cases hs : i.1 = s.1
  · by_cases h : i.1 = b.1
    · simp only [keyN,ite_eq_left he,ite_eq_left h] at ha hb
      simpa only [rad,cost,ite_eq_left hs,ite_eq_left (hs.symm.trans he),
        ite_eq_left (hs.symm.trans h)] using P.drop i.2 s.2 a.2 b.2 ha hb
    · simp only [rad,cost,ite_eq_left hs,ite_eq_left (hs.symm.trans he),
        ite_eq_right (show s.1 ≠ b.1 from fun heq => h (hs.trans heq))]
      linarith [(P.box s.2 a.2).2,P.I1 i.2 s.2]
  · simp only [cost,rad,ite_eq_right hs,
      ite_eq_right (show s.1 ≠ a.1 from fun heq => hs (he.trans heq.symm))]
    split <;> linarith [(P.box s.2 b.2).1]

lemma rowN (i : Fin N × V) :
    ∑ s : Fin N × S, P.p s.2 * P.cost i s ≤ (N : ℝ) + c := by
  have eq (j : Fin N) :
      ∑ a, P.p a * P.cost i (j,a) = 1 + (if i.1 = j then
        (∑ a, P.p a * P.I i.2 a)-1 else 0) := by
    by_cases he : i.1 = j <;> simp [cost,he,P.p1]
  rw [Fintype.sum_prod_type]
  simp only [eq,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith [P.row i.2]

lemma colN (a : Fin N × C) :
    (N : ℝ) + (∑ i : Fin N × V, P.w i.2 * (if P.keyN i a ≤ P.last then (1 : ℝ) else 0))
      - ε ≤ ∑ s : Fin N × S, P.p s.2 * P.rad s a := by
  have eq (j : Fin N) :
      ∑ b, P.p b * P.rad (j,b) a = 1 + (if j = a.1 then
        (∑ b, P.p b * P.x b a.2)-1 else 0) := by
    by_cases he : j = a.1 <;> simp [rad,he,P.p1]
  have eq' (j : Fin N) : ∑ i, P.w i * (if P.keyN (j,i) a ≤ P.last then (1:ℝ) else 0) =
      if j = a.1 then ∑ i, P.w i * (if P.key i a.2 ≤ P.last then (1:ℝ) else 0) else 0 := by
    by_cases he : j = a.1 <;> simp [keyN,he]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [eq,eq',sum_add_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith [P.col a.2]

lemma total : ∑ i : Fin N × V, P.w i.2 = (N : ℝ) := by
  simp [Fintype.sum_prod_type,P.w1]

open scoped Classical in
theorem lower (hk : 1 ≤ k) (hN : 1 ≤ N) (hc : 0 ≤ c)
    (hn : N * Fintype.card C = n) [NeZero n]
    (hfill : ∀ i, ∃ j : Fin k ↪ C, ∀ a, P.key i (j a) ≤ P.last) :
    1 + 2 * (((N : ℝ) ^ 2 - N * ε - c) / (N * (N + c))) ≤ optimal k n := by
  have hn' : Fintype.card (Fin N × C) = n := by simpa using hn
  have hV : Nonempty V := by
    by_contra! h
    have hz : (∑ i, P.w i) = 0 := by simp
    linarith [P.w1]
  have hkn : k ≤ n := by
    obtain ⟨j,_⟩ := hfill (Classical.choice hV)
    have hh := Fintype.card_le_of_injective j j.injective
    rw [Fintype.card_fin] at hh
    exact hh.trans ((Nat.le_mul_of_pos_left _ hN).trans_eq hn)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  refine SortedAttack.direct hn' hk hkn P.keyN P.last ?_
    P.rad (fun i => P.w i.2) (fun s => P.p s.2)
    (fun i => P.w0 i.2) (fun s => P.p0 s.2) ?_ ?_ P.cost ?_ P.dropN (by positivity) ?_ ?_
  · intro i
    obtain ⟨j,hj⟩ := hfill i.2
    exact ⟨⟨fun a => (i.1,j a),fun a b he => j.injective (congrArg Prod.snd he)⟩,fun a => by
      change P.keyN i (i.1, j a) ≤ P.last
      simpa [keyN] using hj a⟩
  · intro s a
    unfold rad
    split <;> [exact (P.box _ _).1;exact zero_le_one]
  · intro s
    obtain ⟨a,ha⟩ := P.zero s.2
    exact ⟨(s.1,a),by simp [rad,ha]⟩
  · intro i s
    unfold cost
    split <;> [exact zero_le_one.trans (P.I1 _ _);exact zero_le_one]
  · apply le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (P.rowN i) (P.w0 i.2))
    rw [← sum_mul,P.total]
  · intro a
    let t (i : Fin N × V) := if P.keyN i a ≤ P.last then (1:ℝ) else 0
    have ht : ∑ i, P.w i.2 * t i ≤ 1 := by
      rw [Fintype.sum_prod_type]
      have he (j : Fin N) : ∑ i, P.w i * t (j,i) ≤ if j = a.1 then (1:ℝ) else 0 := by
        by_cases hj : j = a.1
        · rw [ite_eq_left hj,← P.w1]
          apply sum_le_sum
          intro i _
          apply mul_le_of_le_one_right (P.w0 i)
          unfold t
          split <;> norm_num
        simp [t,keyN,hj]
      simpa using sum_le_sum (s := univ) fun j _ => he j
    have hh (i : Fin N × V) : P.w i.2 *
        (if P.keyN i a ≤ P.last then ∑ s : Fin N × S, P.p s.2 * P.cost i s else 0) ≤
        P.w i.2 * t i * (N+c) := by
      unfold t
      split
      · rw [mul_one]
        exact mul_le_mul_of_nonneg_left (P.rowN i) (P.w0 i.2)
      simp
    have hv := sum_le_sum (s := univ) fun i _ => hh i
    rw [← sum_mul] at hv
    rw [P.total]
    have hcol := P.colN a
    unfold t at *
    linarith only [hv,mul_le_mul_of_nonneg_left hcol hp.le,mul_le_mul_of_nonneg_left ht hc]


/-- A fixed set of exceptional names can be diluted by local filler names.
The reporting floor can approach the reciprocal number of copies from below. -/
theorem envelope {A : Type} [Fintype A] {y : ℝ} (hN : 1 ≤ N) (hc : 0 ≤ c)
    (hy : y * N < 1)
    (H : ∀ k : ℕ, ∃ Q : Pattern (A ⊕ Fin k) V S c ε,
      ∀ i a, Q.key i (.inr a) ≤ Q.last) :
    1 + 2 * (((N : ℝ) ^ 2 - N * ε - c) / (N * (N + c))) ≤ F (1-y) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (y*N*Fintype.card A/(1-y*N)))
  rw [max_lt_iff] at hk
  have hk' : 1 ≤ k := by exact_mod_cast hk.1
  let n := N * (Fintype.card A + k)
  have hn : 0 < n := Nat.mul_pos hN (by omega)
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hkn : k ≤ n := le_trans (Nat.le_add_left k _) (Nat.le_mul_of_pos_left _ hN)
  have hfrac : y ≤ (k : ℝ) / n := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    have hm := (div_lt_iff₀ (by linarith : 0 < 1 - y*N)).mp hk.2
    unfold n
    push_cast
    linarith
  unfold F
  rw [sub_sub_cancel]
  have hm : optimal k n ∈ values y := ⟨k,n,inferInstance,hk',hkn,hfrac,rfl⟩
  obtain ⟨Q,hQ⟩ := H k
  apply le_trans _ (le_csSup (bounded y) hm)
  apply Q.lower hk' hN hc (by simp [n])
  exact fun i => ⟨Function.Embedding.inr,fun a => hQ i a⟩

end Pattern
end TopKVoting.CopyBound
