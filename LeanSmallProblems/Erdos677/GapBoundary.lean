module

public import LeanSmallProblems.Erdos677.GapCover

/-!
# 所有行同时通过平方检验，两个比较方向均可实现

Q 的素因子预先任取，d 的素因子由构造产生。在两类素数处，
两段最小公倍数的全部指数都一致。两边仍各有另一素数出现严格增长。
-/

@[expose] public section
namespace Erdos677.GapBoundary
open Finset Period QuotientSquare GapWindow GapCarrier GapExpansion GapPrecision GapCover

variable {k u x d Q H X Y S L p : ℕ} {q : ℕ → ℕ}

lemma visible (hx : 0 < X) (hy : 0 < Y) (hs : 0 < S) (hl : 0 < L)
    (h : X.gcd (S * L) = Y.gcd (S * L)) (ht : X.gcd (S * L) ∣ L)
    (hp : p.Prime) (hv : p ∣ S) : X.factorization p = Y.factorization p := by
  have hm := Nat.mul_pos hs hl
  have hh := congrArg (fun n : ℕ => n.factorization p) h
  have hb := (Nat.factorization_prime_le_iff_dvd
    (Nat.gcd_pos_of_pos_left _ hx).ne' hl.ne').mpr ht p hp
  simp only [Nat.factorization_gcd hx.ne' hm.ne', Nat.factorization_gcd hy.ne' hm.ne',
    Finsupp.inf_apply, Nat.factorization_mul hs.ne' hl.ne', Finsupp.add_apply] at hh hb
  have := hp.factorization_pos_of_dvd hs.ne' hv
  omega

lemma outside (hx : 0 < X) (hy : 0 < Y) (hd : ¬ X ∣ Y)
    (he : ∀ p : ℕ, p.Prime → p ∣ S → X.factorization p = Y.factorization p) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ S ∧ Y.factorization p < X.factorization p := by
  rw [← Nat.factorization_prime_le_iff_dvd hx.ne' hy.ne'] at hd
  push Not at hd
  obtain ⟨p, hp, hl⟩ := hd
  exact ⟨p, hp, fun hv => hl.ne (he p hp hv).symm, hl⟩

def modulus (Q k : ℕ) := Q * Nat.lcmUpto (2 * k)

def excess (X Y S : ℕ) :=
  ∃ p : ℕ, p.Prime ∧ ¬ p ∣ S ∧ Y.factorization p < X.factorization p

structure Test (k u Q H x d : ℕ) (q : ℕ → ℕ) : Prop where
  run : Profile k u (modulus Q k) H x d q
  lower : (u + 1) * d < x + 1
  upper : x + k < (u + 1 + k) * d
  gcd : (d ^ 2).gcd (lcmInterval x k) = d
  agree : ∀ p : ℕ, p.Prime → p ∣ Q * d →
    (lcmInterval x k).factorization p = (lcmInterval (x + d) k).factorization p
  left : excess (lcmInterval x k) (lcmInterval (x + d) k) (Q * d)
  right : excess (lcmInterval (x + d) k) (lcmInterval x k) (Q * d)
  square : lcmInterval (x + d) k ≡ lcmInterval x k [MOD d ^ 2]
  product : let A := coef x (x + d) k
            let B := coef (x + d) x k
            A * B * d ^ 2 ∣ total x d k A B
  row : ∀ i < k,
    let E := gap (coef x (x + d) k) (coef (x + d) x k) d (x + 1 + i)
    (x + 1 + i).gcd (d ^ 2) = q i ∧ (x + d + 1 + i).gcd (d ^ 2) = q i ∧
    0 < E ∧ E < k * coef (x + d) x k * d ∧ q i ^ 2 ∣ E ∧
    ∀ t, t ∣ d → t.gcd (lcmInterval x k) ∣ x + 1 + i → t ^ 2 ∣ E

theorem test (h : Profile k u (modulus Q k) H x d q) (hk : 4 ≤ k) (hQ : 0 < Q)
    (ha : k ≤ u + 1 + 2) (hu : u + 1 ≤ k) (he : lcmInterval (u + 1) k = lcmInterval u k)
    (hx : (u + 1) * d < x + 1) (hy : x + k < (u + 1 + k) * d) : Test k u Q H x d q := by
  have hg := gcd_early h hu hx
  obtain ⟨ht, hm⟩ := joint h hu he hx hy
  have hd : 0 < d := by have := h.large; omega
  have hl : lcmInterval u k ∣ Nat.lcmUpto (2 * k) := by
    apply Finset.lcm_dvd
    intro i hi
    obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hi
    exact Cross.upto (by change 0 < i; omega) (by change i ≤ 2 * k; omega)
  have hv : ∀ p : ℕ, p.Prime → p ∣ Q * d →
      (lcmInterval x k).factorization p = (lcmInterval (x + d) k).factorization p := by
    intro p hp hv
    rcases hp.dvd_or_dvd hv with h₁|h₂
    · apply visible (lcmInterval_pos _ _) (lcmInterval_pos _ _) hQ
        (Nat.lcmUpto_pos (2 * k)) h.same.gcd_eq _ hp h₁
      exact h.anchor.gcd_eq.dvd.trans ((Nat.gcd_dvd_left _ _).trans hl)
    apply visible (lcmInterval_pos _ _) (lcmInterval_pos _ _) hd hd _ _ hp h₂
    · rw [← sq]; exact hm.symm.gcd_eq
    rw [← sq, Nat.gcd_comm, hg]
  refine ⟨h, hx, hy, hg, hv, ?_, ?_, hm, ht, ?_⟩
  · exact outside (lcmInterval_pos _ _) (lcmInterval_pos _ _) (missing h hk ha hu he hx hy) hv
  · exact outside (lcmInterval_pos _ _) (lcmInterval_pos _ _) (reverse_missing h hk hu he hx hy)
      (fun p hp hh => (hv p hp hh).symm)
  intro i hi
  obtain ⟨h₁, h₂⟩ := exact_rows h hu hx hi
  obtain ⟨h₃, h₄, h₅⟩ := squares h hu he hx hy hi
  exact ⟨h₁, h₂, h₃, h₄, h₅, fun _ => every h hu he hx hy hi⟩

theorem opposite (hk : 4 ≤ k) (hQ : 0 < Q) (H : ℕ) :
    ∃ u, k ≤ u + 1 + 2 ∧ u + 1 ≤ k ∧ lcmInterval (u + 1) k = lcmInterval u k ∧
      (∃ x d q, Test k u Q H x d q ∧ x + k < (u + 2) * d ∧
        lcmInterval x k < lcmInterval (x + d) k) ∧
      (∃ x d q, Test k u Q H x d q ∧ (u + 1 + k - 2) * d < x + 1 ∧
        lcmInterval (x + d) k < lcmInterval x k) := by
  have hp : 0 < modulus Q k := Nat.mul_pos hQ (Nat.lcmUpto_pos _)
  obtain ⟨u, ha, hu, he, ⟨x, d, q, h, hx, hy, hl⟩, y, e, f, g, hm, hn, hr⟩ := both hk hp H
  have ht := hy.trans_le (Nat.mul_le_mul_right d (show u + 2 ≤ u + 1 + k by omega))
  have hs := (Nat.mul_le_mul_right e (show u + 1 ≤ u + 1 + k - 2 by omega)).trans_lt hm
  have hw := hn.trans_le (Nat.mul_le_mul_right e (show u + k ≤ u + 1 + k by omega))
  exact ⟨u, ha, hu, he, ⟨x, d, q, test h hk hQ ha hu he hx ht, hy, hl⟩,
    y, e, f, test g hk hQ ha hu he hs hw, hm, hr⟩

end Erdos677.GapBoundary
