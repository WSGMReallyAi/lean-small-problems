module
public import LeanSmallProblems.CHSH.DetectorEPR

/-! # One EPR experiment detecting every forbidden response pattern -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Detector

variable {I : Type*} {X A : I → Type*}

abbrev Marks (X : I → Type*) := ∀ i, X i → Bool

/-- A click set has at most one element. -/
def Single {Y : Type*} (c : Y → Bool) : Prop := ∀ x y, c x = true → c y = true → x = y

def Allowed (C : Marks X) : Prop :=
  ∀ i j, i ≠ j → Single (C i) ∨ Single (C j)

def detected (a : Report A) (i : I) : Bool := (a i).isSome

def clicks (d : Response X A) : Marks X := fun i z => (d i z).isSome

theorem detected_ask (d : Response X A) (x : ∀ i, X i) :
    detected (ask d x) = flags (clicks d) x := rfl

theorem detected_blank (w : I → Bool) (a : ∀ i, A i) :
    detected (blank w a) = w := by
  ext i; unfold detected blank; cases w i <;> rfl

/-- Each ordered pair of distinguished settings at distinct parties gets a block.
This deliberately redundant code makes the formal witness independent of logarithms. -/
abbrev Port (X : I → Type*) := Σ i, X i
abbrev Link (X : I → Type*) :=
  {z : Port X × Port X // z.1.1 ≠ z.2.1}

def src (k : Link X) := k.val.1.1
def dst (k : Link X) := k.val.2.1

theorem apart (k : Link X) : src k ≠ dst k := k.property

abbrev Strings (X : I → Type*) (t : ℕ) (_ : I) := Link X → Fin t → Bool
abbrev PairRun (t : ℕ) := Fin t → Bool × Bool

variable [DecidableEq I] [∀ i, DecidableEq (X i)]

def selectBit (x : ∀ i, X i) (a : Port X) := decide (x a.1 = a.2)

def firstBit (x : ∀ i, X i) (k : Link X) := selectBit x k.val.1
def secondBit (x : ∀ i, X i) (k : Link X) := selectBit x k.val.2

def play (t : ℕ) (x : ∀ i, X i) (k : Link X) : Prob (PairRun t) :=
  Prob.product fun _ => pair (firstBit x k) (secondBit x k)

def showBits {t : ℕ} (v : Link X → PairRun t) : ∀ i, Strings X t i :=
  fun i k l => if i = src k then (v k l).1 else if i = dst k then (v k l).2 else false

variable [Fintype I] [∀ i, Fintype (X i)] {t : ℕ}

/-- Independent pairs at every link and position. The readout at a party retains
only that party's endpoint of each incident pair. -/
def probe (X : I → Type*) [∀ i, DecidableEq (X i)] [∀ i, Fintype (X i)]
    (t : ℕ) : Source X (Strings X t) :=
  fun x => (Prob.product (play t x)).map showBits

def checkBlock (x : ∀ i, X i) (o : Report (Strings X t)) (k : Link X) : ℝ :=
  match o (src k), o (dst k) with
  | some a, some b => block (firstBit x k) (secondBit x k) (a k) (b k)
  | _, _ => 0

def charge (x : ∀ i, X i) (o : Report (Strings X t)) := ∑ k, checkBlock x o k

omit [DecidableEq I] [Fintype I] [∀ i, Fintype (X i)] in
theorem checkBlock_nonneg (x : ∀ i, X i) (o : Report (Strings X t)) (k : Link X) :
    0 ≤ checkBlock x o k := by
  unfold checkBlock
  split
  · exact block_nonneg ..
  · exact le_rfl

theorem charge_nonneg (x : ∀ i, X i) (o : Report (Strings X t)) : 0 ≤ charge x o :=
  sum_nonneg fun k _ => checkBlock_nonneg x o k

omit [Fintype I] [∀ i, Fintype (X i)] in
theorem checkBlock_upper (x : ∀ i, X i) (w : I → Bool) (v : Link X → PairRun t)
    (k : Link X) :
    checkBlock x (blank w (showBits v)) k ≤
      ∏ l, fine (firstBit x k) (secondBit x k) (v k l).1 (v k l).2 := by
  have hn : 0 ≤ ∏ l, fine (firstBit x k) (secondBit x k) (v k l).1 (v k l).2 :=
    prod_nonneg fun _ _ => le_trans (by norm_num) (fine_lb ..)
  unfold checkBlock blank
  by_cases hi : w (src k) = true
  · by_cases hj : w (dst k) = true
    · simp [hi, hj, block, showBits, (apart k).symm]
    · simpa [hi, hj] using hn
  · simpa [hi] using hn

theorem probe_estimate (x : ∀ i, X i) (w : I → Bool) (t : ℕ) :
    (probe X t x).E (fun a => charge x (blank w a)) ≤
      (Fintype.card (Link X) : ℝ) * (49 / 50) ^ t := by
  unfold charge
  rw [Prob.linear_sum]
  have hc : (Fintype.card (Link X) : ℝ) * (49 / 50) ^ t =
      ∑ _ : Link X, (49 / 50 : ℝ) ^ t := by simp
  rw [hc]
  refine sum_le_sum fun k _ => ?_
  let f (z : Bool × Bool) := fine (firstBit x k) (secondBit x k) z.1 z.2
  have h : (Prob.product (play t x)).E (fun v => checkBlock x (blank w (showBits v)) k)
      ≤ (Prob.product (play t x)).E (fun v => ∏ l, f (v k l)) :=
    Prob.mono _ fun v => checkBlock_upper x w v k
  refine h.trans ?_
  rw [Prob.product_coord (play t x) k (fun u => ∏ l, f (u l))]
  unfold play
  rw [Prob.product_test _ (fun _ => f), prod_const, card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ ?_ (pair_fine_le _ _) t
  exact Prob.pos _ _ (fun z => le_trans (by norm_num) (fine_lb ..))

/-- One forbidden deterministic table must be expensive at some input. -/
theorem charge_detects [∀ i, Nonempty (X i)] (d : Response X (Strings X t))
    (h : ¬Allowed (clicks d)) : ∃ x, 1 ≤ charge x (ask d x) := by
  unfold Allowed Single clicks at h
  push Not at h
  obtain ⟨i, j, hij, ⟨u, u', hu, hu', hne⟩, ⟨v, v', hv, hv', hne'⟩⟩ := h
  let k : Link X := ⟨(⟨i, u'⟩, ⟨j, v'⟩), hij⟩
  let a (z : Bool) : X i := if z then u' else u
  let b (z : Bool) : X j := if z then v' else v
  have ha (z) : (d i (a z)).isSome = true := by simp only [a]; split <;> assumption
  have hb (z) : (d j (b z)).isSome = true := by simp only [b]; split <;> assumption
  let ca (z) := (d i (a z)).get (ha z)
  let cb (z) := (d j (b z)).get (hb z)
  let base : ∀ i, X i := fun _ => Classical.arbitrary _
  let U (y z) := Function.update (Function.update base i (a y)) j (b z)
  have ai (y z) : U y z i = a y := by simp [U, Function.update_of_ne hij]
  have bj (y z) : U y z j = b z := by simp [U]
  have e (y z : Bool) :
      checkBlock (U y z) (ask d (U y z)) k = block y z (ca y k) (cb z k) := by
    have ea : firstBit (U y z) k = y := by
      change decide (U y z i = u') = _
      rw [ai]
      cases y <;> simp [a, hne]
    have eb : secondBit (U y z) k = z := by
      change decide (U y z j = v') = _
      rw [bj]
      cases z <;> simp [b, hne']
    have hA : ask d (U y z) (src k) = some (ca y) := by
      change d i (U y z i) = _
      rw [ai]; exact (Option.some_get (ha y)).symm
    have hB : ask d (U y z) (dst k) = some (cb z) := by
      change d j (U y z j) = _
      rw [bj]; exact (Option.some_get (hb z)).symm
    simp [checkBlock, hA, hB, ea, eb]
  have done (y z) (hv : 1 ≤ block y z (ca y k) (cb z k)) :
      ∃ x, 1 ≤ charge x (ask d x) := by
    rw [← e] at hv
    exact ⟨U y z, hv.trans (single_le_sum (fun l _ => checkBlock_nonneg _ _ l) (mem_univ k))⟩
  rcases block_detects (ca false k) (ca true k) (cb false k) (cb true k) with h|h|h|h
  · exact done false false h
  · exact done false true h
  · exact done true false h
  · exact done true true h

end CHSH.Detector
