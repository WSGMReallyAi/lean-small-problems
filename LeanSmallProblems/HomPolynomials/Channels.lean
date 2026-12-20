module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Encoding path lengths in a shared edge matrix

A channel contains two coordinates carrying the same diagonal weight.
Its two endpoint vectors are isotropic for the bilinear dot product.
See notes/hom-local.md for the use of the identity after separating
vertices of degree two from the other vertices.
-/

@[expose] public section
namespace HomChannels

open Finset

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

/-- Repeated propagation using the diagonal block of the shared matrix. -/
def propagate (w v : I → R) : ℕ → I → R
  | 0 => v
  | n + 1 => fun i => ∑ j, (if i = j then w i else 0) * propagate w v n j

theorem diagonal (w v : I → R) (n : ℕ) (i : I) :
    propagate w v n i = w i ^ n * v i := by
  induction n with
  | zero => simp [propagate]
  | succ n ih =>
    simp only [propagate]
    rw [sum_eq_single i]
    · rw [ite_eq_left rfl, ih, pow_succ']
      exact (mul_assoc _ _ _).symm
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj), zero_mul]
    · simp

/-- In each channel, allow both endpoint roles to use the same state.
Only the cross terms survive, even when the two roles coincide. -/
theorem cross (ι h a b c d : R) (hi : ι ^ 2 = -1) (hh : 2 * h = 1) :
    (a + h * b) * (c + h * d) + (ι * (a - h * b)) * (ι * (c - h * d)) =
      a * d + b * c := by
  calc
    _ = (a + h * b) * (c + h * d) + ι ^ 2 * ((a - h * b) * (c - h * d)) := by ring
    _ = (2 * h) * (a * d + b * c) := by rw [hi]; ring
    _ = _ := by rw [hh, one_mul]

/-- n internal edges of a path of length n+2 record the exponent n.
All values are formal ring elements, so they may contain indeterminates. -/
theorem transfer (ι h : R) (hi : ι ^ 2 = -1) (hh : 2 * h = 1)
    (w a b c d : I → R) (n : ℕ) :
    (∑ i, ((a i + h * b i) * propagate w (fun j => c j + h * d j) n i +
      ι * (a i - h * b i) * propagate w (fun j => ι * (c j - h * d j)) n i)) =
    ∑ i, w i ^ n * (a i * d i + b i * c i) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [diagonal]
  rw [← cross ι h (a i) (b i) (c i) (d i) hi hh]
  ring

end HomChannels
