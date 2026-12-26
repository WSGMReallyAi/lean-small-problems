module

public import LeanSmallProblems.TopKVoting.Channel

/-! # A finite flow test for arbitrary lotteries and heterogeneous ballots

The original expected metric inequality is equivalent to sending the
winner distribution to each target. A ballot has one general budget
and a further budget for each possible winner, restricted to its suffix.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.VoteChannels
open Channel Variable Decision Biased Paper TwoOmissions

variable {V : Type} [Fintype V] {d : V → ℕ} {k n : ℕ} [NeZero n]

def allowed (b : Fin k ↪ Fin n) : Option (Fin n) → Edge n → Prop
  | none, e => Above b e.1 e.2
  | some a, e => e.1 = a ∧ (a = e.2 ∨ Above b a e.2)

def peak (b : Fin k ↪ Fin n) (j : Option (Fin n)) (x : Fin n → ℝ) :=
  j.elim (inversion b x) (fun a => x a - suffix b x a)

lemma peak_le (b : Fin k ↪ Fin n) (j : Option (Fin n)) (x : Fin n → ℝ) (e : Edge n) :
    use (allowed b j) e x ≤ peak b j x := by
  cases j with
  | none => exact SparseTransport.edge_le b e x
  | some a =>
    simp only [use,peak,Option.elim_some]
    split
    next h =>
      change e.1 = a ∧ (a = e.2 ∨ Above b a e.2) at h
      rw [h.1]
      exact sub_le_sub_left (suffix_le h.2) _
    exact sub_nonneg.mpr (suffix_le (Or.inl rfl))

lemma peak_at (b : Fin k ↪ Fin n) (j : Option (Fin n)) (x : Fin n → ℝ) :
    ∃ e, use (allowed b j) e x = peak b j x := by
  classical
  cases j with
  | none => exact SparseTransport.choose_edge b x
  | some a =>
    obtain ⟨v,h,he⟩ := exists_mem_eq_inf' (s := univ.filter fun u => a = u ∨ Above b a u)
      ⟨a,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩ x
    have eq : suffix b x a = x v := he
    exact ⟨(a,v), by simp [use,allowed,peak,(mem_filter.mp h).2,eq]⟩

lemma peak_shift (b : Fin k ↪ Fin n) (j : Option (Fin n)) (x : Fin n → ℝ) (t : ℝ) :
    peak b j (fun a => x a - t) = peak b j x := by
  have hu (e) : use (allowed b j) e (fun a => x a - t) = use (allowed b j) e x := by
    simp only [use,sub_sub_sub_cancel_right]
  obtain ⟨e,he⟩ := peak_at b j (fun a => x a - t)
  obtain ⟨f,hf⟩ := peak_at b j x
  exact le_antisymm ((he.symm.trans (hu _)).le.trans (peak_le _ _ _ _))
    ((hf.symm.trans (hu _).symm).le.trans (peak_le _ _ _ _))

variable (b : Lists d n) (w : V → ℝ) (q : Fin n → ℝ) (L : ℝ)

def budget (z : V × Option (Fin n)) := w z.1 * z.2.elim L q

def reach (s : Fin n) :=
  Sends (fun z : V × Option (Fin n) => allowed (b z.1) z.2)
    (budget w q L) (fun a => q a - (Pi.single s 1 : Fin n → ℝ) a)

def expense (x : Fin n → ℝ) :=
  ∑ z : V × Option (Fin n), budget w q L z * peak (b z.1) z.2 x

lemma bill (hw : ∑ i, w i = 1) (x : Fin n → ℝ) :
    expense b w q L x = (∑ a, q a * x a) -
      ∑ i, w i * ((∑ a, q a * suffix (b i) x a) - L * inversion (b i) x) := by
  have h : (∑ a, q a * x a) = ∑ i, w i * (∑ a, q a * x a) := by
    rw [← sum_mul,hw,one_mul]
  rw [h,← sum_sub_distrib]
  unfold expense
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_option]
  simp only [budget,peak,Option.elim_some,Option.elim_none,mul_assoc,mul_sub,
    sum_sub_distrib,← mul_sum]
  ring

theorem test (hw : ∀ i, 0 ≤ w i) (hq : q ∈ simplex (Fin n)) (hl : 0 ≤ L) (s : Fin n) :
    reach b w q L s ↔ ∀ x : Fin n → ℝ, (∑ a, q a * x a) - x s ≤ expense b w q L x := by
  have hb (z : V × Option (Fin n)) : 0 ≤ budget w q L z := by
    rcases z with ⟨i,(_|a)⟩
    · exact mul_nonneg (hw i) hl
    exact mul_nonneg (hw i) (hq.1 a)
  unfold reach
  rw [exact_iff _ _ _ hb (fun z => peak (b z.1) z.2)
    (fun z => peak_le (b z.1) z.2) (fun z => peak_at (b z.1) z.2)]
  simp [expense,mul_sub,sum_sub_distrib,Pi.single_apply,mul_comm (q _) _]

/-- This equivalence has no common omitted name, asymptotic or equal-length hypothesis. -/
theorem safe_iff (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hq : q ∈ simplex (Fin n)) {D : ℝ} (hd : 1 ≤ D) :
    Safe b w D q ↔ ∀ s, reach b w q ((D - 1) / 2) s := by
  let L := (D - 1) / 2
  have hL : 0 ≤ L := by unfold L; linarith
  rw [lottery b w hw hd q hq.1 hq.2]
  constructor
  · intro h s
    rw [test b w q _ hw hq hL]
    intro x
    obtain ⟨o,_,ho⟩ := exists_min_image univ x univ_nonempty
    let y (a) := x a - x o
    have h' := h y (fun a => sub_nonneg.mpr (ho a (mem_univ _))) ⟨o,sub_self _⟩
    have hy := bill b w q L h1 y
    have he : expense b w q L y = expense b w q L x := by
      simp only [expense,y,peak_shift]
    rw [he] at hy
    have ht : ∑ a, q a * y a = (∑ a, q a * x a) - x o := by
      simp only [y,mul_sub,sum_sub_distrib,← sum_mul,hq.2,one_mul]
    rw [ht] at hy
    change (∑ a, q a * x a) - x s ≤ expense b w q L x
    unfold L at hy ⊢
    linarith only [hy,h',ho s (mem_univ _)]
  rintro h x _ ⟨s,hs⟩
  have ht := (test b w q _ hw hq hL s).mp (h s) x
  rw [bill b w q _ h1,hs] at ht
  linarith only [ht]

end TopKVoting.VoteChannels
