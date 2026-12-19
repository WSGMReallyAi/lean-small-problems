module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Basic

/-!
# A horizon bound for the k-even game

Barmpalias, Zhang and Zhan, §5.2 of arXiv:2304.03030.
This is a relaxation in gap coordinates, described in notes/even-game.md.
Alice may refresh shared separators and Bob may only answer at an extreme
available separator. The translation from plays on the line is on paper.
-/

@[expose] public section
namespace EvenGame

abbrev Board := List ℕ

def mass : Board → ℕ
  | [] => 0
  | x :: xs => (x - 1) + mass xs

def Safe (k : ℕ) (g : Board) : Prop := ∀ x ∈ g, x < k

@[simp] theorem mass_append (x y : Board) : mass (x ++ y) = mass x + mass y := by
  induction x <;> simp [mass, *, Nat.add_assoc]

@[simp] theorem safe_append {k : ℕ} {x y : Board} :
    Safe k (x ++ y) ↔ Safe k x ∧ Safe k y := by
  simp [Safe, or_imp, forall_and]

@[simp] theorem safe_cons {k a : ℕ} {g : Board} :
    Safe k (a :: g) ↔ a < k ∧ Safe k g := by
  simp [Safe]

@[simp] theorem safe_nil {k : ℕ} : Safe k [] := by simp [Safe]

/-- Possible pairs of responses at the leftmost and rightmost cut in the span.
x, y,... count free Alice tokens in open gaps before the move. The merged
gap contains at most the sum of its old neighbors, since a token was
spent at or next to the cut. The middle of a long span can only shrink. -/
inductive Turn (k : ℕ) : Board → Board → Board → Prop
  | one {a b c : ℕ} (spent : c + k ≤ a + b + 1) :
      Turn k [a, b] [c] [c]
  | two {a b c x y a' c' : ℕ} (ha : a' ≤ a) (hc : c' ≤ c)
      (left : x ≤ a + b) (right : y ≤ b + c)
      (spent : x + y + k ≤ a + b + c + b + 2) :
      Turn k [a, b, c] [x, c'] [a', y]
  | many {a b c d x y a' b' c' d' : ℕ} {g g' : Board}
      (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) (hd : d' ≤ d)
      (middle : ∀ n, Safe n g → Safe n g') (weight : mass g' ≤ mass g)
      (left : x ≤ a + b) (right : y ≤ c + d) :
      Turn k ([a, b] ++ g ++ [c, d]) ([x] ++ g' ++ [c', d']) ([a', b'] ++ g' ++ [y])
  | frame {g x y : Board} (l r : Board) (h : Turn k g x y) :
      Turn k (l ++ g ++ r) (l ++ x ++ r) (l ++ y ++ r)

/-- One safe answer at a cost of at most one unit of excess. -/
theorem reply {k : ℕ} (hk : 2 ≤ k) {g x y : Board}
    (t : Turn k g x y) (s : Safe k g) (h : mass g < 2 * k - 4) :
    (Safe k x ∧ mass x ≤ mass g + 1) ∨ (Safe k y ∧ mass y ≤ mass g + 1) := by
  induction t with
  | one => simp [mass] at *; omega
  | two => simp [mass] at *; omega
  | @many a b c d x y aa bb cc dd g g' ha hb hc hd mid wt left right =>
    simp only [safe_append, safe_cons, safe_nil, mass_append, mass] at s h ⊢
    have hg := mid k s.1.2
    by_cases hx : x < k
    · exact .inl ⟨⟨⟨⟨hx, trivial⟩, hg⟩, by exact ⟨by omega, by omega, trivial⟩⟩, by omega⟩
    · exact .inr ⟨⟨⟨⟨by omega, by omega, trivial⟩, hg⟩, by exact ⟨by omega, trivial⟩⟩, by omega⟩
  | frame l r hturn ih =>
    simp only [safe_append, mass_append] at s h ⊢
    rcases ih s.1.2 (by omega) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨⟨⟨s.1.1, h₁⟩, s.2⟩, by omega⟩
    · exact .inr ⟨⟨⟨s.1.1, h₁⟩, s.2⟩, by omega⟩

/-- At positive depth the current board must have no immediate winning move
for Alice. All nonterminal moves admit a continuation chosen by Bob. -/
def Survive (k : ℕ) : ℕ → Board → Prop
  | 0, _ => True
  | n+1, g => Safe k g ∧ ∀ x y, Turn k g x y → Survive k n x ∨ Survive k n y

theorem horizon {k n : ℕ} (hk : 2 ≤ k) (g : Board) (s : Safe k g)
    (h : mass g + n ≤ 2 * k - 3) : Survive k n g := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨s, fun x y t => ?_⟩
    by_cases z : n = 0
    · subst n
      exact .inl trivial
    rcases reply hk t s (by omega) with ⟨hs, hw⟩ | ⟨hs, hw⟩
    · exact .inl (ih x hs (by omega))
    · exact .inr (ih y hs (by omega))

theorem initial {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Survive k (2 * k - 3) (List.replicate n 1) := by
  have h : mass (List.replicate n 1) = 0 := by
    induction n <;> simp [List.replicate_succ, mass, *]
  apply horizon hk _ _ (by omega)
  intro a ha
  have := List.eq_of_mem_replicate ha
  omega

/-- A run of cuts after Alice's move. Every cut would produce an
immediately winning gap. The indices record the number of cuts, the last
gap and the total number of remaining tokens including those on cuts. -/
inductive Pressure (k : ℕ) : ℕ → ℕ → ℕ → Prop
  | first {a b c : ℕ} (small : b < k) (unsafeCut : k ≤ a + c + b) :
      Pressure k 1 b (a + c + b)
  | more {s b t c d : ℕ} (path : Pressure k s b t) (small : d < k)
      (unsafeCut : k ≤ b + c + d) : Pressure k (s + 1) d (t + c + d)

/-- Each edge contributes at least k. The first gap and the first
separator together contribute at least one unused token. -/
theorem pressure_sum {k s b t : ℕ} (p : Pressure k s b t) :
    s * k + 1 + b ≤ 2 * t := by
  induction p with
  | first => rw [Nat.one_mul]; omega
  | more => rw [Nat.succ_mul]; omega

/-- An interval where Alice can force an immediate win on the next
round has excess at least 2k−4 before spending her k tokens. -/
theorem pressure_excess {k s b t : ℕ} (hk : 4 ≤ k) (hs : 2 ≤ s)
    (p : Pressure k s b t) : 2 * s + 1 + (2 * k - 4) ≤ t + k := by
  have h := pressure_sum p
  have low := Nat.mul_le_mul_right k hs
  have mul := Nat.mul_le_mul_left (s - 2) hk
  rw [Nat.sub_mul, Nat.sub_mul] at mul
  omega

/-- Numerical part of the overlap argument. Two end certificates
jointly cover all k tokens. If the overlap has weight at most k−2,
one direct overflow and one pressure certificate cannot coexist. -/
theorem mixed_impossible {k u v l r : ℕ} (hk : 4 ≤ k) (cover : k ≤ l + r)
    (direct : k - 3 + l ≤ u) (press : 2 * k - 6 + r ≤ v)
    (budget : u + v ≤ 2 * k - 4 + (k - 2)) : False := by omega

theorem double_pressure {k u v l r w : ℕ} (hk : 4 ≤ k) (cover : k ≤ l + r)
    (left : 2 * k - 6 + l ≤ u) (right : 2 * k - 6 + r ≤ v)
    (hu : u ≤ w) (hv : v ≤ w) (hw : w ≤ 2 * k - 4) :
    k = 4 ∧ w = 4 ∧ u = 4 ∧ v = 4 ∧ l = 2 ∧ r = 2 := by omega

end EvenGame
