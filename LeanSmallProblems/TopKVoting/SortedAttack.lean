module

public import LeanSmallProblems.TopKVoting.ReportFraction
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Realizing ordered tests on an arbitrary finite set of names -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SortedAttack
open Ballots Paper Mixed Biased TwoOmissions

variable {n k : ℕ}

/-- Sort by any priority, breaking ties consistently, and retain k names.
The bound L may include names that will not fit in the prefix. -/
lemma ordered (key : Fin n → ℕ) (L : ℕ) (h : ∃ j : Fin k ↪ Fin n, ∀ a, key (j a) ≤ L) :
    ∃ b : Report k n, (∀ a, key (b a) ≤ L) ∧
      ∀ a c, Above b a c → key a ≤ key c := by
  obtain ⟨j,hj⟩ := h
  have hk : k ≤ n := by simpa using Fintype.card_le_of_injective j j.injective
  let e := Tuple.sort key
  let b := (Fin.castLEEmb hk).trans e.toEmbedding
  have hmono : Monotone (key ∘ e) := Tuple.monotone_sort key
  have above (a c) (ha : Above b a c) : key a ≤ key c := by
    obtain ⟨i,rfl,hi⟩ := ha
    rcases hi with ⟨l,rfl,hl⟩ | hi
    · exact hmono (show Fin.castLE hk i ≤ Fin.castLE hk l from hl.le)
    obtain ⟨l,rfl⟩ := e.surjective c
    have hl : k ≤ l.val := by
      by_contra! hn
      exact hi ⟨⟨l.val,hn⟩,rfl⟩
    exact hmono (show Fin.castLE hk i ≤ l from i.isLt.le.trans hl)
  refine ⟨b,fun i => ?_,above⟩
  by_contra! he
  have hp (a) : (e.symm (j a)).val < i.val := by
    by_contra! hn
    have hx : key (b i) ≤ key (e (e.symm (j a))) :=
      hmono (show Fin.castLE hk i ≤ e.symm (j a) from hn)
    rw [e.apply_symm_apply] at hx
    exact he.not_ge (hx.trans (hj a))
  let g (a) : Fin i.val := ⟨_,hp a⟩
  have hinj : Function.Injective g := by
    intro a c h
    exact j.injective (e.symm.injective (Fin.ext (congrArg (@Fin.val i.val) h)))
  have hh := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hh
  exact i.isLt.not_ge hh

variable [NeZero n] {V S C : Type} [Fintype V] [Fintype S] [Fintype C]

/-- Lower bound in terms of an upper bound on expected drops and a uniform
lower bound on the score of every name. -/
theorem lower (hk : 1 ≤ k) (hkn : k ≤ n) (b : V → Report k n)
    (x : S → Attack n) (w : V → ℝ) (p : S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ s, 0 ≤ p s)
    {M G : ℝ} (hm : 0 < M)
    (hi : ∑ i, w i * ∑ s, p s * inversion (b i) (x s).val ≤ M)
    (hg : ∀ a, G ≤ ∑ i, w i * ∑ s, p s * suffix (b i) (x s).val a) :
    1 + 2 * (G / M) ≤ optimal k n := by
  let D := optimal k n
  obtain ⟨hd,hs⟩ := (attained hk hkn).1
  obtain ⟨q,hq,hq',ht⟩ := (tests b w hw hd).mp ((weighted_iff hd).mpr hs V b w hw)
  let L := (D-1)/2
  have hl : 0 ≤ L := by unfold L D; linarith
  have hle : G ≤ L * M := by
    have hh := sum_le_sum (s := univ) fun s _ => mul_nonpos_of_nonneg_of_nonpos (hp s) (ht (x s))
    have hzero : ∑ a, q a * ∑ i, w i * ∑ s, p s * test D (x s) (b i) a ≤ 0 := by
      simp only [mul_sum] at hh ⊢
      rw [sum_comm,sum_const_zero] at hh
      refine le_trans ?_ hh
      apply sum_le_sum
      intro a _
      rw [sum_comm]
      exact sum_le_sum fun s _ => sum_le_sum fun i _ => le_of_eq (by unfold D; ring)
    apply le_trans _ (mul_le_mul_of_nonneg_left hi hl)
    have hsum := sum_le_sum (s := univ) fun a _ =>
      mul_le_mul_of_nonneg_left (hg a) (hq a)
    simp only [← sum_mul,hq',one_mul] at hsum
    apply hsum.trans
    simp only [test,show (D-1)/2 = L from rfl, mul_sub,sum_sub_distrib,
      mul_left_comm (p _) L,mul_left_comm (w _) L,← mul_sum,← sum_mul,hq',one_mul] at hzero
    exact sub_nonpos.mp hzero
  have := (div_le_iff₀ hm).mpr hle
  unfold L D at this
  linarith

/-- Treat all names of priority at most L as listed when charging losses.
Equal keys may be broken in any order. -/
theorem direct (hn : Fintype.card C = n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (key : V → C → ℕ) (L : ℕ) (hfill : ∀ i, ∃ j : Fin k ↪ C, ∀ a, key i (j a) ≤ L)
    (x : S → C → ℝ) (w : V → ℝ) (p : S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ s, 0 ≤ p s)
    (hx : ∀ s a, 0 ≤ x s a) (hz : ∀ s, ∃ a, x s a = 0)
    (I : V → S → ℝ) (hi : ∀ i s, 0 ≤ I i s)
    (hdrop : ∀ i s a c, key i a ≤ L → key i a ≤ key i c → x s a - x s c ≤ I i s)
    {M G : ℝ} (hm : 0 < M)
    (hcost : ∑ i, w i * ∑ s, p s * I i s ≤ M)
    (hgain : ∀ a, G ≤ (∑ i, w i) * (∑ s, p s * x s a) -
      ∑ i, w i * (if key i a ≤ L then ∑ s, p s * I i s else 0)) :
    1 + 2 * (G / M) ≤ optimal k n := by
  classical
  let e := Fintype.equivFinOfCardEq hn
  have hrep (i : V) : ∃ b : Report k n, (∀ a, key i (e.symm (b a)) ≤ L) ∧
      ∀ a c, Above b a c → key i (e.symm a) ≤ key i (e.symm c) := by
    obtain ⟨j,hj⟩ := hfill i
    exact ordered (key i ∘ e.symm) L ⟨j.trans e.toEmbedding, by simpa using hj⟩
  choose b hb ho using hrep
  let r (s : S) : Attack n := ⟨x s ∘ e.symm,fun a => hx s _, by
    obtain ⟨a,ha⟩ := hz s
    exact ⟨e a,by simp [ha]⟩⟩
  have hI (i s) : inversion (b i) (r s).val ≤ I i s := by
    apply max_le (hi i s)
    apply sup'_le
    rintro ⟨a,c⟩ _
    simp only
    split
    next ha =>
      have he := ho i a c ha
      obtain ⟨j,rfl,_⟩ := ha
      exact hdrop i s _ _ (hb i j) he
    exact hi i s
  apply lower hk hkn b r w p hw hp hm
  · apply le_trans _ hcost
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hI i s) (hp s)) (hw i)
  intro a
  apply (hgain (e.symm a)).trans
  rw [sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw i)
  split
  · rw [← sum_sub_distrib]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sub]
    have hh := (suffix_gap (x := (r s).val) (w := a) (b i)).trans (hI i s)
    exact mul_le_mul_of_nonneg_left (sub_le_comm.mp hh) (hp s)
  next h =>
    rw [sub_zero]
    refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (hp s)
    apply le_inf'
    intro c hc
    rcases (mem_filter.mp hc).2 with rfl | ⟨j,rfl,_⟩
    · exact le_rfl
    exact False.elim (h (hb i j))

end TopKVoting.SortedAttack
