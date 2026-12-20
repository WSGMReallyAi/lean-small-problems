module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # Testing low-degree coefficient polynomials with additive packets

Each packet already satisfies the required zero constraints on the
small components. On the large coordinates only linear span is required.
-/
@[expose] public section
namespace HomPackets
open Polynomial
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Polynomial expressions with an upper bound on the total degree. -/
inductive Low : ℕ → (V → K) → Prop
  | const (k : ℕ) (c : K) : Low k (fun _ => c)
  | add {k : ℕ} {f g : V → K} (a : Low k f) (b : Low k g) : Low k (fun x => f x + g x)
  | mul {k : ℕ} {f : V → K} (a : Low k f) (l : V →ₗ[K] K) :
      Low (k + 1) (fun x => f x * l x)

variable {k : ℕ} {f : V → K}

theorem Low.scale (h : Low k f) (c : K) : Low k (fun x => f x * c) := by
  induction h with
  | const => exact .const _ _
  | add _ _ a b => simp only [add_mul]; exact .add a b
  | mul _ l a =>
    simp only [mul_right_comm _ (l _) c]
    exact .mul a l

theorem Low.line (h : Low k f) (x v : V) :
    ∃ p : K[X], ∀ t : K, p.eval t = f (x + t • v) := by
  induction h with
  | const _ c => exact ⟨C c,fun t => by simp⟩
  | add _ _ a b =>
    obtain ⟨p,hp⟩ := a
    obtain ⟨q,hq⟩ := b
    exact ⟨p+q,fun t => by simp [hp,hq]⟩
  | mul _ l a =>
    obtain ⟨p,hp⟩ := a
    exact ⟨p * (C (l x) + X * C (l v)),fun t => by
      simp only [X_mul_C,eval_mul,eval_add,eval_C,eval_X,map_add,map_smul,smul_eq_mul,hp]
      ring⟩

theorem Low.zero (h : Low k f) (e : k = 0) (x y : V) : f x = f y := by
  induction h with
  | const => rfl
  | add _ _ a b => exact congrArg₂ (· + ·) (a e) (b e)
  | mul => contradiction

theorem Low.raise (h : Low k f) : Low (k + 1) f := by
  induction h with
  | const => exact .const _ _
  | add _ _ a b => exact .add a b
  | mul _ l a => exact .mul a l

/-- A finite difference spends just one degree. -/
theorem Low.diff (h : Low k f) (v : V) (n : ℕ) (e : k = n + 1) :
    Low n (fun x => f (x + v) - f x) := by
  induction h generalizing n with
  | const => simp only [sub_self]; exact .const _ _
  | add _ _ a b =>
    simp only [add_sub_add_comm]
    exact .add (a n e) (b n e)
  | @mul j f a l ih =>
    have je : j = n := Nat.succ.inj e
    subst j
    cases n with
    | zero =>
      have eq : (fun x => f (x + v) * l (x + v) - f x * l x) = (fun x => f x * l v) := by
        funext x
        rw [a.zero rfl (x + v) x, map_add]
        ring
      rw [eq]
      exact a.scale _
    | succ n =>
      have eq : (fun x => f (x + v) * l (x + v) - f x * l x) =
          fun x => (f (x + v) - f x) * l x + ((f (x + v) - f x) * l v + f x * l v) := by
        funext x
        rw [map_add]
        ring
      rw [eq]
      have d := ih n rfl
      exact .add (.mul d l) (.add (d.raise.scale _) (a.scale _))

variable [CharZero K]

/-- A period of a characteristic-zero polynomial gives a whole line of periods. -/
theorem Low.period (h : Low k f) (v : V) (p : ∀ x, f (x + v) = f x) (t : K) (x : V) :
    f (x + t • v) = f x := by
  obtain ⟨q,hq⟩ := h.line x v
  have eq : q = C (f x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_C,hq]
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_smul,one_smul,← add_assoc,p,ih]
  rw [← hq,eq,eval_C]

/-- The empty sum is allowed, so the theorem also covers constants. -/
theorem packets (S : Set V) (span : Submodule.span K S = ⊤)
    (h : Low k f) (nz : ∃ x, f x ≠ 0) :
    ∃ l : List V, l.length ≤ k ∧ (∀ a ∈ l, a ∈ S) ∧ f l.sum ≠ 0 := by
  induction k generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := nz
    exact ⟨[],by simp, by simp, by rw [h.zero rfl _ x]; exact hx⟩
  | succ k ih =>
    by_cases a : ∃ v ∈ S, ∃ x, f (x + v) - f x ≠ 0
    · obtain ⟨v,hv,hd⟩ := a
      obtain ⟨l,hl,hs,hit⟩ := ih (h.diff v k rfl) hd
      by_cases z : f l.sum = 0
      · exact ⟨v :: l, by simp [hl], by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨hv,hs⟩,
          by simpa [z,add_comm] using hit⟩
      exact ⟨l,by omega,hs,z⟩
    · push Not at a
      have inv : ∀ v ∈ Submodule.span K S, ∀ x, f (x + v) = f x := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem x hx => exact fun y => sub_eq_zero.mp (a x hx y)
        | zero => simp
        | add x y _ _ ex ey => intro z; rw [← add_assoc,ey,ex]
        | smul t x _ ex => exact h.period x ex t
      obtain ⟨x,hx⟩ := nz
      have eq := inv x (by simp [span]) 0
      exact ⟨[],by simp,by simp,by simpa [← show f x = f 0 by simpa using eq] using hx⟩

end HomPackets
