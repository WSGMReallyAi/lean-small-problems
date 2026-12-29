module

public import LeanSmallProblems.Erdos677.ReadLift
public import LeanSmallProblems.Erdos677.ReadBudget

/-!
# 在共同整数的下一层检验。严格下降能保证到达何处
-/

@[expose] public section
namespace Erdos677.ReadStop
open ReadBase ReadLocal ReadMass ReadJoint ReadLift

variable {n t s q p d : ℕ}

def step (n t q p : ℕ) := single n t (p ^ (q.factorization p + 1))

lemma increase (hp : p.Prime) (hd : 0 < d) (hq : q ∣ d) :
    p ^ (q.factorization p + 1) ∣ d ↔ q * p ∣ d := by
  obtain ⟨r,rfl⟩ := hq
  have hy := Nat.pos_of_mul_pos_right hd
  have hz := Nat.pos_of_mul_pos_left hd
  rw [hp.pow_dvd_iff_le_factorization hd.ne',Nat.factorization_mul hy.ne' hz.ne',
    Finsupp.add_apply,Nat.add_le_add_iff_left,Nat.mul_dvd_mul_iff_left hy,
    hp.dvd_iff_one_le_factorization hz.ne']

theorem test (hn : 0 < n) (ht : n < t) (hq : q ∣ modulus n t) (hp : p.Prime) :
    step n t q p ↔ q * p ∣ modulus n t :=
  (one hn ht hp (Nat.succ_pos _)).trans (increase hp (pos ht) hq)

lemma bounded (hn : 0 < n) (ht : n < t) (hp : p.Prime) (h : step n t q p) : p ≤ t := by
  obtain ⟨i,hi,he⟩ := lift ht hp (Nat.succ_pos _) ((one hn ht hp (Nat.succ_pos _)).mp h)
  have hu := (dvd_pow_self p (Nat.succ_ne_zero (q.factorization p))).trans he
  exact (Nat.le_of_dvd (by omega : 0 < t-i) (hu.trans (Nat.div_dvd_of_dvd
    (Nat.gcd_dvd_left _ _)))).trans (Nat.sub_le _ _)

lemma strict (hd : 0 < d) (hp : p.Prime) (hu : q * p ∣ d) :
    d / (q * p) < d / q := by
  obtain ⟨r,hr⟩ := hu
  have hpq := Nat.pos_of_dvd_of_pos (show q * p ∣ d from ⟨r,hr⟩) hd
  have hx := Nat.pos_of_mul_pos_left (show 0 < q * p * r by omega)
  rw [hr,Nat.mul_div_cancel_left _ hpq,mul_assoc,Nat.mul_div_cancel_left _
    (Nat.pos_of_mul_pos_right hpq)]
  exact (one_mul r).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hx)

lemma larger (hd : 0 < d) (hq : q ∣ d) : q ≠ d ↔ ∃ p : ℕ, p.Prime ∧ q * p ∣ d := by
  constructor
  · intro he
    obtain ⟨r,hr⟩ := hq
    have hu : r ≠ 1 := by rintro rfl; simp [hr] at he
    obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd hu
    exact ⟨p,hp,by rw [hr]; exact Nat.mul_dvd_mul_left _ hp'⟩
  rintro ⟨p,hp,h⟩ he
  subst q
  have := Nat.le_of_dvd hd h
  exact (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hd : d < d * p).not_ge this

theorem both (hn : 0 < n) (ht : n < t) (hs : n < s) (hq : q ∣ common n t n s) :
    q ≠ common n t n s ↔ ∃ p : ℕ, p.Prime ∧ step n t q p ∧ step n s q p := by
  rw [larger (show 0 < common n t n s from Nat.gcd_pos_of_pos_left _ (pos ht)) hq]
  obtain ⟨h1,h2⟩ := Nat.dvd_gcd_iff.mp hq
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [test hn ht h1 hp,test hn hs h2 hp]
  exact Nat.dvd_gcd_iff

theorem finish (hn : 0 < n) (ht : n < t) (hs : n < s) :
    let G := common n t n s
    modulus n t ≠ modulus n s ↔
      ∃ p : ℕ, p.Prime ∧ (step n t G p ∨ step n s G p) := by
  intro G
  have h1 : G ∣ modulus n t := Nat.gcd_dvd_left _ _
  have h2 : G ∣ modulus n s := Nat.gcd_dvd_right _ _
  have aux (z) (hz : n < z) (h : G ∣ modulus n z) :
      G ≠ modulus n z ↔ ∃ p : ℕ, p.Prime ∧ step n z G p := by
    rw [larger (pos hz) h]
    exact exists_congr fun p => and_congr_right fun hp => (test hn hz h hp).symm
  constructor
  · intro he
    by_cases h : G = modulus n t
    · obtain ⟨p,hp,hp'⟩ := (aux s hs h2).mp (fun h' => he (h.symm.trans h'))
      exact ⟨p,hp,Or.inr hp'⟩
    obtain ⟨p,hp,hp'⟩ := (aux t ht h1).mp h
    exact ⟨p,hp,Or.inl hp'⟩
  rintro ⟨p,hp,h|h⟩ he
  · exact (aux t ht h1).mpr ⟨p,hp,h⟩ (by simp [G,common,he])
  exact (aux s hs h2).mpr ⟨p,hp,h⟩ (by simp [G,common,he])

theorem interval (hn : 0 < n) (x y : ℕ) :
    let t := x + n + 1
    let s := y + n + 1
    let G := common n t n s
    lcmInterval x (n + 1) ≠ lcmInterval y (n + 1) ↔
      ∃ p : ℕ, p.Prime ∧ (step n t G p ∨ step n s G p) := by
  intro t s _
  rw [← whole n x,← whole n y,ne_eq,Nat.mul_right_inj (Nat.lcmUpto_pos _).ne']
  exact finish hn (show n < t by unfold t; omega) (show n < s by unfold s; omega)

end Erdos677.ReadStop
