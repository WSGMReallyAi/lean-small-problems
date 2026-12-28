module

public import LeanSmallProblems.Erdos677.MirrorLift

/-!
# 只错指定素数的一层

对任意素数，所有充分高的固定层都能单独成为差异，起点与间距可任意大。
-/

@[expose] public section
namespace Erdos677.MirrorLayer
open MirrorLift

variable {p u t m n v h : ℕ}

theorem prime_ratio (hp : p.Prime) (ht : Point p u t) (hl : 2 ≤ t) :
    ∃ m n v : ℕ, t ≤ n + 1 ∧ n + t ≤ m ∧ 0 < v ∧
      v.factorization p = t.factorization p ∧ lcmInterval n 2 = v ∧ lcmInterval m 2 = v*p := by
  let x := t*(u+p*t)
  let y := p*t*(u+t)
  have hu := ht.x
  have ht' := ht.y
  have hc := ht.eq
  have hx : t ≤ x := Nat.le_mul_of_pos_right _ (by omega)
  have hg : x + t ≤ y := by
    have := Nat.mul_le_mul_right (t*u) hp.one_lt
    have := Nat.le_mul_of_pos_right t hu
    unfold x y
    nlinarith
  have hx' : x + 1 = u*(u+t) := by unfold x; nlinarith
  have hy' : y + 1 = u*(u+p*t) := by unfold y; nlinarith
  have hn : ¬p ∣ u*(u+t)*(u+p*t) := by
    rw [hp.dvd_mul,hp.dvd_mul,Nat.dvd_add_left ht.div,Nat.dvd_add_left (dvd_mul_right p t)]
    simp [unit hp ht]
  refine ⟨y-1,x-1,t*(u*(u+t)*(u+p*t)),by omega,by omega,by positivity,?_,?_,?_⟩
  · rw [Nat.factorization_mul ht'.ne' (by positivity),Finsupp.add_apply,
       Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
  · rw [lcmInterval_two,show x-1+2 = x+1 by omega,show x-1+1 = x by omega,hx']
    unfold x
    ring
  · rw [lcmInterval_two,show y-1+2 = y+1 by omega,show y-1+1 = y by omega,hy']
    unfold y
    ring

theorem difference (hp : p.Prime) (hv : 0 < v) {q : ℕ} (hq : IsPrimePow q) :
    q ∣ v*p ∧ ¬q ∣ v ↔ q = p ^ (v.factorization p + 1) := by
  obtain ⟨r,e,hr,_,rfl⟩ := (isPrimePow_nat_iff _).mp hq
  have hc := Nat.mul_pos hv hp.pos
  constructor
  · rintro ⟨hd,hn⟩
    rw [hr.pow_dvd_iff_le_factorization hc.ne',Nat.factorization_mul hv.ne' hp.ne_zero,
      Finsupp.add_apply] at hd
    rw [hr.pow_dvd_iff_le_factorization hv.ne'] at hn
    have he : r = p := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd
        (mt (Nat.prime_dvd_prime_iff_eq hr hp).mp h)] at hd
      omega
    subst r
    rw [hp.factorization_self] at hd
    rw [show e = v.factorization p + 1 by omega]
  · intro he
    rw [he,hp.pow_dvd_iff_le_factorization hc.ne',hp.pow_dvd_iff_le_factorization hv.ne',
      Nat.factorization_mul hv.ne' hp.ne_zero,Finsupp.add_apply,hp.factorization_self]
    omega

def onlyAt (p e n m : ℕ) :=
  lcmInterval n 2 ∣ lcmInterval m 2 ∧
    ∀ q : ℕ, IsPrimePow q →
      (q ∣ lcmInterval m 2 ∧ ¬q ∣ lcmInterval n 2 ↔ q = p^e)

theorem fixed (hp : p.Prime) (ht : Point p u t) {e : ℕ}
    (he : t.factorization p < e) (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ n + 2 ≤ m ∧ n + N ≤ m ∧
      lcmInterval m 2 = lcmInterval n 2 * p ∧ onlyAt p e n m := by
  obtain ⟨a,b,hb,h₁,h₂⟩ := levels hp ht (e - t.factorization p - 1) (N+2)
  obtain ⟨m,n,v,h₃,h₄,hv,h₅,h₆,h₇⟩ := prime_ratio hp hb (by omega)
  refine ⟨n,m,by omega,by omega,by omega,by rw [h₆,h₇],?_⟩
  rw [onlyAt,h₇,h₆]
  exact ⟨dvd_mul_right _ _,fun _ hq => by
    rw [difference hp hv hq,show v.factorization p + 1 = e by omega]⟩

theorem all_high (hp : p.Prime) : ∃ E : ℕ, ∀ e ≥ E, ∀ N : ℕ,
    ∃ n m : ℕ, N ≤ n ∧ n + 2 ≤ m ∧ n + N ≤ m ∧
      lcmInterval m 2 = lcmInterval n 2 * p ∧ onlyAt p e n m := by
  obtain ⟨u,t,ht⟩ := seed hp
  exact ⟨t.factorization p + 1,fun _ he => fixed hp ht he⟩

theorem binary {e : ℕ} (he : 2 ≤ e) (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ n + 2 ≤ m ∧ n + N ≤ m ∧
      lcmInterval m 2 = lcmInterval n 2 * 2 ∧ onlyAt 2 e n m := by
  have h : Point 2 3 2 := ⟨by decide,by decide,by norm_num,dvd_rfl⟩
  apply fixed Nat.prime_two h _ N
  rw [Nat.prime_two.factorization_self]
  omega

end Erdos677.MirrorLayer
