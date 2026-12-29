module

public import LeanSmallProblems.Erdos677.BandCap
public import LeanSmallProblems.Erdos677.ShiftGlue

/-!
# 任意有限素数族的最高指数和损耗指数在同一真实起点上的完整取值
-/

@[expose] public section
namespace Erdos677.BandJoint
open Finset ShiftPeak Period BandLevel BandCap

variable {p k a w n : ℕ}

def spec (k p a w n : ℕ) :=
  (lcmInterval n k).factorization p = a ∧
    (loss n k).factorization p = (loss 0 k).factorization p + w

def allowed (k p a w : ℕ) :=
  Nat.log p k ≤ a ∧ (loss 0 k).factorization p + w ≤ cap k p a

lemma necessary (hp : p.Prime) (hk : 0 < k) (h : spec k p a w n) : allowed k p a w := by
  obtain ⟨hn,he⟩ := h
  refine ⟨hn ▸ (exponent hp hk n _).mp
    (low n (pow_pos hp.pos _) (Nat.pow_log_le_self p hk.ne')),?_⟩
  rw [← he]
  exact bound hp hk hn

lemma realize (hp : p.Prime) (hk : 0 < k) (h : allowed k p a w) :
    ∃ n, spec k p a w n := by
  obtain ⟨ha,hw⟩ := h
  unfold cap at hw
  dsimp only at hw
  have ht := Nat.add_le_add_iff_left.mp hw
  rcases ha.eq_or_lt with rfl|hl
  · have hd := Nat.add_sub_of_le (Nat.lt_pow_succ_log_self hp.one_lt k).le
    apply (BandLevel.range hp hk rfl hd).mpr
    simpa only [room_eq hp hk,ite_true] using ht
  apply (high_range hp hk rfl hl).mpr
  simpa only [room_eq hp hk,ite_eq_right hl.ne'] using ht

lemma lift (hp : p.Prime) (hk : 0 < k) (h : spec k p a w n) :
    ∀ m, m ≡ n [MOD p ^ (a + 1)] → spec k p a w m := by
  intro m hm
  have ht := (necessary hp hk h).1
  obtain ⟨hn,he⟩ := h
  have hc := (level hp hk).mpr hn
  refine ⟨(level hp hk).mp ?_,?_⟩
  · rw [atLevel,ShiftPeak.congr hm (pow_pos hp.pos _),
      ShiftPeak.congr (hm.of_dvd (pow_dvd_pow p (Nat.le_succ a))) (pow_pos hp.pos _)]
    exact hc
  rw [← he,actual hp hk rfl n,actual hp hk rfl m,
    BandDigit.congr (hm.of_dvd (pow_dvd_pow p (ht.trans (Nat.le_succ a))))]

theorem joint {S : Finset ℕ} (hk : 0 < k) (hs : ∀ p ∈ S, Nat.Prime p)
    (a w : ℕ → ℕ) (H : ℕ) :
    (∃ n, H ≤ n ∧ ∀ p ∈ S, spec k p (a p) (w p) n) ↔ ∀ p ∈ S, allowed k p (a p) (w p) := by
  constructor
  · rintro ⟨n,_,hn⟩ p hp
    exact necessary (hs p hp) hk (hn p hp)
  intro h
  apply ShiftGlue.lift hs
  intro p hp
  obtain ⟨n,hn⟩ := realize (hs p hp) hk (h p hp)
  exact ⟨n,a p + 1,lift (hs p hp) hk hn⟩

end Erdos677.BandJoint
