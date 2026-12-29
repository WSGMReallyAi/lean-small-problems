module

public import LeanSmallProblems.Erdos677.ReadBad
public import LeanSmallProblems.Erdos677.ReadJoint

/-!
# 每个素数幂上只有两种情形，单点或包含整个最长同余类
-/

@[expose] public section
namespace Erdos677.ReadLift
open Finset ReadBase ReadLocal ReadMass ReadCover ReadBlock ReadJoint

variable {n t u p a b i j : ℕ}

def exposed (n t q i : ℕ) := ¬ (q : ℤ) ∣ coeff n t i

def single (n t q : ℕ) := ∃ i ≤ n, ∀ j ≤ n, exposed n t q j ↔ j = i

def many (n t p q : ℕ) :=
  ∃ b ≤ n % p ^ (Nat.log p n), ∀ j ≤ n, j % p ^ (Nat.log p n) = b → exposed n t q j

lemma lift (ht : n < t) (hp : p.Prime) (ha : 0 < a) (hd : p ^ a ∣ modulus n t) :
    ∃ i ≤ n, p ^ a ∣ part n t i := by
  have hx : ∀ i ∈ range (n+1), part n t i ≠ 0 :=
    fun i hi => (positive ht (Nat.le_of_lt_succ (mem_range.mp hi))).ne'
  rw [modulus,hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hx),
    Finset.factorization_lcm hx,Finset.le_sup_iff (by simpa using ha)] at hd
  obtain ⟨i,hi,he⟩ := hd
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),(hp.pow_dvd_iff_le_factorization (hx i hi)).mpr he⟩

theorem one (hn : 0 < n) (ht : n < t) (hp : p.Prime) (ha : 0 < a) :
    single n t (p ^ a) ↔ p ^ a ∣ modulus n t := by
  constructor
  · rintro ⟨i,hi,h⟩
    apply dvd_trans _ (factor t hi)
    apply (off_iff hn ht hi).mp
    intro j hj hj'
    exact not_not.mp (fun h' => hj' ((h j hj).mp h').symm)
  intro hd
  obtain ⟨i,hi,he⟩ := lift ht hp ha hd
  refine ⟨i,hi,fun j hj => ⟨fun hf => ?_,fun hj' => ?_⟩⟩
  · by_contra h
    exact hf ((Int.natCast_dvd_natCast.mpr he).trans (vanish ht hi hj (Ne.symm h)))
  subst j
  intro hf
  have hh := forward hi ht he i
  rw [delta hi hi,ite_eq_left rfl] at hh
  have h := Int.modEq_zero_iff_dvd.mp (hh.symm.trans (Int.modEq_zero_iff_dvd.mpr hf))
  have hu : p ^ a ∣ 1 := by exact_mod_cast h
  exact (one_lt_pow₀ hp.one_lt ha.ne').ne' (Nat.eq_one_of_dvd_one hu)

lemma ends (hn : 0 < n) (hp : p.Prime) (hb : b ≤ n % p ^ (Nat.log p n)) :
    b < b + p ^ (Nat.log p n) ∧ b + p ^ (Nat.log p n) ≤ n ∧
    b % p ^ (Nat.log p n) = b ∧ (b + p ^ (Nat.log p n)) % p ^ (Nat.log p n) = b := by
  have hx := Nat.pow_log_le_self p hn.ne'
  have hl := pow_pos hp.pos (Nat.log p n)
  have he := hb.trans_lt (Nat.mod_lt _ hl)
  have := Nat.le_mul_of_pos_right (p ^ (Nat.log p n)) (Nat.div_pos hx hl)
  have := Nat.mod_add_div n (p ^ (Nat.log p n))
  rw [Nat.add_mod_right,Nat.mod_eq_of_lt he]
  omega

theorem wholeClass (hn : 0 < n) (ht : n < t) (hp : p.Prime) (ha : 0 < a) :
    many n t p (p ^ a) ↔ ¬ p ^ a ∣ modulus n t := by
  constructor
  · rintro ⟨b,hb,hb'⟩ hd
    obtain ⟨i,hi,he⟩ := (one hn ht hp ha).mpr hd
    obtain ⟨hl,hu,h1,h2⟩ := ends hn hp hb
    have h3 := (he _ (hl.le.trans hu)).mp (hb' _ (hl.le.trans hu) h1)
    have h4 := (he _ hu).mp (hb' _ hu h2)
    omega
  intro h
  let q := p ^ (Nat.log p n + a)
  have hr : n < t % q := by
    by_contra! hh
    apply h
    apply dvd_trans _ (factor t hh)
    apply ReadWindow.normal (by omega) hp
    rw [mul_comm,← pow_add]
    exact (Nat.modEq_iff_dvd' (Nat.mod_le t q)).mp (Nat.mod_mod t q)
  obtain ⟨b,hb,he⟩ := mark n t (Nat.log p n) hp
  exact ⟨b,hb,fun j hj hj' hd => bound hj ht hp ha
    (fun r h1 h2 => he j hj hj' r h1 h2 ht) hr (Int.natCast_dvd.mp hd)⟩

theorem separate (hn : 0 < n) (ht : n < t) (hu : n < u) :
    ¬ modulus n t ∣ modulus n u ↔ ∃ p a : ℕ, p.Prime ∧ 0 < a ∧
      single n t (p ^ a) ∧ many n u p (p ^ a) := by
  constructor
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    push Not
    rintro ⟨p,a,hp,h1,h2⟩
    have ha : 0 < a := by by_contra! h; simp [show a = 0 by omega] at h2
    exact ⟨p,a,hp,ha,(one hn ht hp ha).mpr h1,(wholeClass hn hu hp ha).mpr h2⟩
  rintro ⟨p,a,hp,ha,h1,h2⟩ hd
  exact (wholeClass hn hu hp ha).mp h2 (((one hn ht hp ha).mp h1).trans hd)

end Erdos677.ReadLift
