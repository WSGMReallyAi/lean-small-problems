module
public import LeanSmallProblems.CHSH.CenteredSignal

/-! # Joint physical realization at the specified absolute scales -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Centered

open Axis Bundle

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] {l : J}
  {d : I → Demand l}

namespace Slot
variable (k : Slot d)

def named : Option I → Space Bool
  | none => 0
  | some i => signal k i

theorem assemble (q : Point) (hq : Covers (ask k) q) (x : Option I) :
    ∃ v : Plane (Answer J) Bool, (tilt k).values v = q ∧ v none = named k x ∧
      ∀ r : Role J, Clear r ((device k).read (v (some r))) := by
  have hh : Square (q - (tilt k).value (named k x)) := by
    cases x
    · rw [named, Tilt.zero, sub_zero]
      exact hq.1
    · rw [named, signal_value]
      exact hq.2 _
  obtain ⟨p,n,f,g,hp,hn,hf,hg,he⟩ := (corners_iff _).mp hh
  let v : Plane (Answer J) Bool := WithLp.toLp 2 fun a =>
    Option.casesOn a (named k x) ((tilt k).neutral l (letter k) p n f g)
  refine ⟨v, ?_, rfl, fun r => (tilt k).clear l (letter k) p n f g r⟩
  rw [Tilt.values, Fintype.sum_option]
  change (tilt k).value (named k x) +
    ∑ r, (tilt k).value ((tilt k).neutral l (letter k) p n f g r) = q
  rw [(tilt k).neutral_sum l (letter k) (away k) p n f g hp hn hf hg, he]
  abel

end Slot

theorem calibrated_of_zero {A : Type*} [Fintype A] {f : A → Column J}
    (hv : ∀ a, (f a).Valid) (h : ∀ U, profile f U = 0) :
    ∀ j, visible f {j} + visible f {j}ᶜ = (Column.whole f).u := by
  intro j
  have h1 := h {j}
  have h2 := h {j}ᶜ
  rw [profile_eq] at h1 h2
  rw [sub_eq_zero.mp h1, sub_eq_zero.mp h2, sum_add_sum_compl]
  exact (Column.Valid.merge hv).2.1

abbrev Room (d : I → Demand l) := Bundle (Slot d) (Plane (Answer J) Bool)

theorem inverse [Nonempty I] [Nontrivial J] (hd : totalCost d ≤ 1) :
    ∃ f : Frames J (Slot d) (Answer J) Bool (Option I) (Answer J),
      f.strategy.Calibrates none ∧ ∀ i, f.strategy.Fits none (some i) (d i) := by
  obtain ⟨q,hq,hc⟩ := Slot.enough hd
  choose v hv ha hn using fun k x => Slot.assemble k (q k) (hc k) x
  let f : Frames J (Slot d) (Answer J) Bool (Option I) (Answer J) := {
    ref := none
    partner := Slot.device
    vec := v
    lab := fun _ _ => id
    gram := fun k x =>
      (Slot.tilt k).gram ((hv k none).trans (hv k x).symm)
    unit := by
      rw [← hq]
      refine sum_congr rfl fun k _ => ?_
      rw [← (Slot.tilt k).trace, hv]
  }
  have data (x : Option I) (a : Answer J) :
      f.strategy.col x a = Column.whole fun k : Slot d => k.device.read (v k x a) := by
    rw [f.observed, Frames.data]
    congr 1
    funext k
    exact identity_label a (fun b => k.device.read (v k x b))
  have profile_named (x : Option I) (U : Finset J) :
      profile (f.strategy.col x) U = (f.strategy.col x none).score U := by
    rw [profile, Fintype.sum_option, add_eq_left]
    apply sum_eq_zero
    intro a _
    apply (f.strategy.valid _ _).neutral
    rw [data]
    exact (Clear.whole (role := a) fun k => hn k x a).inactive
  have ho : f.strategy.Calibrates none := by
    apply calibrated_of_zero (f.strategy.valid none)
    intro U
    rw [profile_named]
    apply (f.strategy.valid _ _).neutral
    rw [data]
    apply Clear.inactive (role := Sum.inl false)
    apply Clear.whole
    intro k
    simp [ha, Slot.named, Clear, Probe.read]
  refine ⟨f,ho,fun i U => ?_⟩
  have e : Column.whole (f.strategy.col (some i)) = Column.whole (f.strategy.col none) :=
    (f.strategy.common _).trans (f.strategy.common _).symm
  rw [← calibrated_profile (f.strategy.valid none) ho e, profile_named, data]
  simp_rw [ha]
  exact congrArg (fun col => col.score U) (Slot.exact_column d i)

end CHSH.Centered
