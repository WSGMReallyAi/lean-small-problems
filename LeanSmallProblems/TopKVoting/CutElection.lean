module

public import LeanSmallProblems.TopKVoting.CutLayer
public import LeanSmallProblems.TopKVoting.VoteChannels

/-! # A simultaneous set criterion for arbitrary lottery distortion

One choice distribution for each possible zero covers all sets avoiding
that zero. The fixed part of each ballot comes from the lottery itself.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.CutElection
open CutGame Variable Decision Biased Paper VoteChannels TwoOmissions

variable {V : Type} [Fintype V] {d : V → ℕ} {n : ℕ} [NeZero n]
  (b : Lists d n) (w : V → ℝ) (q : Fin n → ℝ) (L : ℝ)

def game : Game (Fin n) (V × Option (Fin n)) (Fin n) where
  pick z a := z.2.elim a id
  edge z := Above (b z.1)

def criterion (s : Fin n) :=
  ∃ f, Plan (game b) s (budget w q L) q 0 0 f

omit [Fintype V] in
lemma top (x : Fin n → ℝ) (z : V × Option (Fin n)) (a : Fin n) :
    0 ≤ peak (b z.1) z.2 x ∧
      ∀ t, (game b).edge z ((game b).pick z a) t →
        x ((game b).pick z a) - x t ≤ peak (b z.1) z.2 x := by
  rcases z with ⟨i,_ | u⟩
  · exact ⟨le_max_left _ _,fun _ h => inversion_ge h⟩
  exact ⟨sub_nonneg.mpr (suffix_le (Or.inl rfl)),fun _ h =>
    sub_le_sub_left (suffix_le (Or.inr h)) _⟩

omit [Fintype V] in
lemma least (s : Fin n) (P : ℝ) (x y : Fin n → ℝ) (M : V × Option (Fin n) → ℝ)
    (ht : Test (game b) s P x y M) (z : V × Option (Fin n)) :
    peak (b z.1) z.2 x ≤ M z := by
  have h0 (a) : 0 ≤ M z := (ht.2.2.2.2.1 ((game b).pick z a)).trans (ht.2.2.2.2.2.1 z a)
  have h1 (a t) (h : (game b).edge z ((game b).pick z a) t) :
      x ((game b).pick z a) - x t ≤ M z :=
    (sub_le_sub (le_add_of_nonneg_left (ht.2.2.2.2.1 _)) le_rfl).trans
      (ht.2.2.2.2.2.2 z a t h)
  obtain ⟨⟨a,t⟩,he⟩ := peak_at (b z.1) z.2 x
  rw [← he,Channel.use]
  split
  · next h =>
      rcases z with ⟨i,_ | u⟩
      · exact h1 a t h
      change a = u ∧ (u = t ∨ Above (b i) u t) at h
      rcases h with ⟨rfl,rfl | h⟩
      · exact (sub_self _).le.trans (h0 a)
      exact h1 a t h
  exact h0 a

omit [Fintype V] [NeZero n] in
lemma budget0 (hw : ∀ i, 0 ≤ w i) (hq : q ∈ simplex (Fin n)) (hl : 0 ≤ L)
    (z : V × Option (Fin n)) : 0 ≤ budget w q L z := by
  rcases z with ⟨i,_ | u⟩
  · exact mul_nonneg (hw i) hl
  exact mul_nonneg (hw i) (hq.1 u)

theorem exact (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hq : q ∈ simplex (Fin n)) {D : ℝ} (hd : 1 ≤ D) :
    Safe b w D q ↔ ∀ s, criterion b w q ((D - 1) / 2) s := by
  let L := (D-1)/2
  have hb := budget0 w q L hw hq (by unfold L;linarith)
  rw [lottery _ _ hw hd _ hq.1 hq.2]
  constructor
  · intro hf s
    apply (CutLayer.exact_iff (G := game b) (s := s) (Q := q) (g := 0) (h := 0) hb).mp
    intro P x y M ht
    have hu : expense b w q L x ≤ ∑ z, budget w q L z * M z :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (least b s P x y M ht z) (hb z)
    rw [bill b w q L h1] at hu
    simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero]
    unfold L at hu ⊢
    linarith only [hu,hf x ht.2.2.1 ⟨s,ht.2.1⟩]
  rintro hf x hx ⟨s,hs⟩
  obtain ⟨f,hf⟩ := hf s
  have ht : Test (game b) s (∑ a, x a) x 0 (fun z => peak (b z.1) z.2 x) := by
    refine ⟨sum_nonneg fun _ _ => hx _,hs,hx,fun a =>
      single_le_sum (f := x) (fun a _ => hx a) (mem_univ a),fun _ => le_rfl,?_,?_⟩
    · exact fun z a => (top b x z a).1
    intro z a t h
    simpa using (top b x z a).2 t h
  have he := CutLayer.recover hf _ _ _ _ ht
  simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at he
  change (∑ a, q a * x a) ≤ expense b w q L x at he
  rw [bill b w q L h1] at he
  unfold L at he
  linarith only [he]

end TopKVoting.CutElection
