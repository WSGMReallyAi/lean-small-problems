module

public import LeanSmallProblems.Erdos677.BandLevel

/-!
# 早段在给定小素数最高指数下达到全部损耗上限时，排除所有晚段
-/

@[expose] public section
namespace Erdos677.BandCap
open BandDigit BandLevel Period

variable {k p n x y a : ℕ}

def cap (k p a : ℕ) :=
  let b := Nat.log p k
  let t := if a = b then Nat.log p (p ^ (b + 1) - k) else b
  (loss 0 k).factorization p + (t - k.factorization p)

theorem bound (hp : p.Prime) (hk : 0 < k) (hn : (lcmInterval n k).factorization p = a) :
    (loss n k).factorization p ≤ cap k p a := by
  let b := Nat.log p k
  have he := actual hp hk (show b = Nat.log p k from rfl) n
  unfold cap
  dsimp only
  split
  · next ha =>
      have hd : k + (p ^ (b + 1) - k) = p ^ (b + 1) :=
        Nat.add_sub_of_le (Nat.lt_pow_succ_log_self hp.one_lt k).le
      have hu := (BandLevel.range hp hk rfl hd).mp ⟨n,hn.trans ha,he⟩
      rw [room_eq hp hk] at hu
      rw [he]
      exact Nat.add_le_add_left hu _
  · have hu := upper hp.pos k b n
    rw [room_eq hp hk] at hu
    rw [he]
    exact Nat.add_le_add_left hu _

theorem exit (hk : 0 < k) (hy : x + k ≤ y)
    (hc : ∀ p : ℕ, p.Prime → p ≤ k →
      cap k p ((lcmInterval x k).factorization p) ≤ (loss x k).factorization p) :
    lcmInterval x k ≠ lcmInterval y k := by
  intro he
  have hd : loss y k ∣ loss x k := by
    apply (Nat.factorization_prime_le_iff_dvd (loss_pos y k).ne' (loss_pos x k).ne').mp
    intro p hp
    rcases le_or_gt p k with ht|ht
    · exact (bound hp hk (congrArg (fun z : ℕ => z.factorization p) he.symm)).trans (hc p hp ht)
    have hb : Nat.log p k = 0 := Nat.log_eq_zero_iff.mpr (.inl ht)
    rw [actual hp hk hb.symm y,actual hp hk hb.symm x]
    simp [total]
  have hs := Period.strict hk hy he.symm
  unfold coef at hs
  rw [Nat.gcd_comm (loss y k)] at hs
  exact hs.not_ge (Nat.div_le_div_right (Nat.le_of_dvd (loss_pos x k) hd))

end Erdos677.BandCap
