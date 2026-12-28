module

public import LeanSmallProblems.Erdos677.QuotientTwo

/-!
# 两个位置共同承载的间距因子

若 d = r u v，u 与 v 互素，各自与左段的共同部分分别落在一个位置上，
则 d 具有仅依赖 k,r 的显式上界。素数幂自动满足位置条件。
-/

@[expose] public section
namespace Erdos677.QuotientCover
open Finset Period QuotientSquare QuotientTwo

variable {u v r d k n y w A B : ℕ}

def fee (k D q : ℕ) := q.gcd D * q.gcd (Nat.lcmUpto (k-1))

theorem combine (hk : 2 ≤ k) (hd : k ≤ d) (ha : 0 < A) (hab : A < B)
    (he : prodI (n + d) k * A = prodI n k * B)
    (hh : A.Coprime B) (ht : k * B ∣ Nat.lcmUpto k)
    (hr : d = r * (u * v))
    (hy : y ∈ Ioc n (n + k)) (hu : u.gcd (lcmInterval n k) ∣ y)
    (hw : w ∈ Ioc n (n + k)) (hv : v.gcd (lcmInterval n k) ∣ w) :
    d ≤ limit k (r ^ 2 * (fee k (B-A) u * fee k (B-A) v)) := by
  have h₁ : u ∣ d := by rw [hr]; exact dvd_mul_of_dvd_right (dvd_mul_right u v) r
  have h₂ : v ∣ d := by rw [hr]; exact dvd_mul_of_dvd_right (dvd_mul_left v u) r
  have hp (q : ℕ) : 0 < fee k (B-A) q := Nat.mul_pos
    (Nat.gcd_pos_of_pos_right _ (Nat.sub_pos_of_lt hab))
    (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _))
  have h₀ : 0 < d := by omega
  have hr' := Nat.pos_of_dvd_of_pos (show r ∣ d by rw [hr]; exact dvd_mul_right _ _) h₀
  apply threshold hk hd ha hab he ht hh hy hw
    (Nat.mul_pos (pow_pos hr' _) (Nat.mul_pos (hp u) (hp v)))
  have h := Nat.mul_dvd_mul_left (r^2) (mul_dvd_mul (twice h₀ hab he h₁ hy hu)
    (twice h₀ hab he h₂ hw hv))
  unfold fee
  convert h using 1
  · rw [hr,mul_pow,mul_pow]
  ring

theorem cost (hh : u.Coprime v) (hD : 0 < B - A)
    (hb : B - A ≤ Nat.lcmUpto k) :
    fee k (B-A) u * fee k (B-A) v ≤ Nat.lcmUpto k ^ 2 := by
  have hd (t : ℕ) : u.gcd t * v.gcd t ∣ t :=
    (Nat.Coprime.of_dvd (Nat.gcd_dvd_left u t) (Nat.gcd_dvd_left v t) hh).mul_dvd_of_dvd_of_dvd
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  rw [fee,fee,mul_mul_mul_comm,sq]
  exact Nat.mul_le_mul ((Nat.le_of_dvd hD (hd _)).trans hb)
    (Nat.le_of_dvd (Nat.lcmUpto_pos _) ((hd _).trans
      (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le k 1))))

theorem bound (hk : 2 ≤ k) (hd : k ≤ d) (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hr : d = r * (u * v)) (hh : u.Coprime v)
    (hy : y ∈ Ioc n (n + k)) (hu : u.gcd (lcmInterval n k) ∣ y)
    (hw : w ∈ Ioc n (n + k)) (hv : v.gcd (lcmInterval n k) ∣ w) :
    d ≤ limit k (r ^ 2 * Nat.lcmUpto k ^ 2) := by
  have ht := QuotientGap.allocation (by omega) hd (one_dvd d) n
  have hb := (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right _ k) _).trans ht
  have hab := Period.strict (by omega) (by omega) hc
  have he := combine hk hd (coef_pos _ _ _) hab ((exact_ratio _ _ _).mp hc)
    (Period.coprime _ _ _) hb hr hy hu hw hv
  obtain ⟨hp,hb'⟩ := QuotientExclude.loss hk hd hc
  have hm := cost hh hp ((Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans hb'.le)
  apply he.trans
  unfold limit
  dsimp
  gcongr

theorem powers {p q e f : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (hc : lcmInterval (n + d) k = lcmInterval n k)
    (hp : p.Prime) (hq : q.Prime) (hr : d = r * (p ^ e * q ^ f)) :
    d ≤ limit k (r ^ 2 * Nat.lcmUpto k ^ 2) := by
  by_cases he : p = q
  · subst q
    obtain ⟨y,hy,hu⟩ := choose hp (by omega : 0 < k) (e+f) n
    rw [← pow_add] at hr
    exact bound hk hd hc (u := p^(e+f)) (v := 1) (by simpa using hr) (by simp)
      hy hu hy (by simp)
  have hh := ((Nat.coprime_primes hp hq).mpr he).pow e f
  obtain ⟨y,hy,hu⟩ := choose hp (by omega : 0 < k) e n
  obtain ⟨w,hw,hv⟩ := choose hq (by omega : 0 < k) f n
  exact bound hk hd hc hr hh hy hu hw hv

theorem empty {p q e f : ℕ} (hk : 2 ≤ k) (hd : k ≤ d)
    (hp : p.Prime) (hq : q.Prime) (hr : d = r * (p ^ e * q ^ f))
    (h : limit k (r ^ 2 * Nat.lcmUpto k ^ 2) < d) (a : ℕ) :
    QuotientLists.starts k d a = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  exact fun _ hn => h.not_ge (powers hk hd ((QuotientLists.exact (by omega) hd).mp hn).2 hp hq hr)

end Erdos677.QuotientCover
