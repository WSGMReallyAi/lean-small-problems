module

public import LeanSmallProblems.Erdos677.ReadLift

/-!
# 先在每组内取最小公倍数、再取公因数的所有通用公式

每组至少两个不同位置。每个最长类要完整包含某一组。
-/

@[expose] public section
namespace Erdos677.ReadNet
open Finset ReadBase ReadMass ReadCover ReadLift

def output (n t : ℕ) (F : Finset (Finset ℕ)) :=
  F.gcd fun S => S.lcm fun i => (coeff n t i).natAbs

def covers (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ b ≤ n % p ^ (Nat.log p n),
    ∃ S ∈ F, ∀ i ∈ S, i % p ^ (Nat.log p n) = b

variable {n t a p : ℕ} {S : Finset ℕ} {F : Finset (Finset ℕ)}

lemma layer (ht : n < t) (hp : p.Prime) (ha : 0 < a) (hs : S ⊆ range (n + 1)) :
    p ^ a ∣ S.lcm (fun i => (coeff n t i).natAbs) ↔
      ∃ i ∈ S, ¬ exposed n t (p ^ a) i := by
  have hx : ∀ i ∈ S, (coeff n t i).natAbs ≠ 0 :=
    fun i hi => ReadDigit.nonzero (Nat.le_of_lt_succ (mem_range.mp (hs hi))) ht
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hx),
    Finset.factorization_lcm hx,Finset.le_sup_iff (by simpa using ha)]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  simp only [exposed,not_not,Int.natCast_dvd,hp.pow_dvd_iff_le_factorization (hx i hi)]

lemma sound (hn : 0 < n) (ht : n < t) (hs : ∀ S ∈ F, S ⊆ range (n + 1))
    (hf : ∀ S ∈ F, 1 < S.card) : modulus n t ∣ output n t F := by
  apply Finset.dvd_gcd
  intro S hS
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hd
  by_cases hz : a = 0
  · simp [hz]
  have ha := Nat.pos_of_ne_zero hz
  obtain ⟨i,hi,he⟩ := (one hn ht hp ha).mpr hd
  apply (layer ht hp ha (hs S hS)).mpr
  by_contra! hb
  apply (hf S hS).not_ge
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hh (j) (hj : j ∈ S) := (he j (Nat.le_of_lt_succ
    (mem_range.mp (hs _ hS hj)))).mp (hb j hj)
  exact (hh x hx).trans (hh y hy).symm

theorem recover (hn : 0 < n) (ht : n < t) (hs : ∀ S ∈ F, S ⊆ range (n + 1))
    (hf : ∀ S ∈ F, 1 < S.card) (hc : covers n F) : output n t F = modulus n t := by
  refine Nat.dvd_antisymm ?_ (sound hn ht hs hf)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p a hp hd
  by_cases hz : a = 0
  · simp [hz]
  have ha := Nat.pos_of_ne_zero hz
  by_contra hh
  obtain ⟨b,hb,he⟩ := (wholeClass hn ht hp ha).mpr hh
  obtain ⟨S,hS,hb'⟩ := hc p hp b hb
  obtain ⟨i,hi,hi'⟩ := (layer ht hp ha (hs S hS)).mp (hd.trans (gcd_dvd hS))
  exact hi' (he i (Nat.le_of_lt_succ (mem_range.mp (hs S hS hi))) (hb' i hi))

theorem forced (hn : 0 < n) (hs : ∀ S ∈ F, S ⊆ range (n + 1)) (H : ℕ)
    (hw : ∀ t, H < t → n < t → output n t F = modulus n t) : covers n F := by
  intro p hp b hb
  by_contra! hh
  let e := Nat.log p H + 1
  let t := p ^ (Nat.log p n + e) + b
  have hx : H < t := ((Nat.lt_pow_succ_log_self hp.one_lt H).trans_le
    (Nat.pow_le_pow_right hp.pos (Nat.le_add_left e (Nat.log p n)))).trans_le
      (Nat.le_add_right _ b)
  have he : 0 < e := Nat.succ_pos _
  have hz := (Nat.lt_pow_succ_log_self hp.one_lt n).trans_le
    (Nat.pow_le_pow_right hp.pos (show Nat.log p n + 1 ≤ Nat.log p n + e by omega))
  have ht : n < t := hz.trans_le (Nat.le_add_right _ b)
  have hd : p ^ (e + 1) ∣ output n t F := by
    apply Finset.dvd_gcd
    intro S hS
    obtain ⟨i,hi,hb'⟩ := hh S hS
    exact (ReadBad.miss hp hb (Nat.le_of_lt_succ (mem_range.mp (hs _ hS hi))) hb' ht).trans
      (dvd_lcm hi)
  rw [hw _ hx ht] at hd
  have hy := ReadBad.limit hn ht (Subset.refl (range (n + 1))) hp hd
  rw [← Nat.add_assoc,pow_succ] at hy
  have := Nat.mul_le_mul_left (p ^ (Nat.log p n + e)) hp.two_le
  have := hb.trans (Nat.mod_le _ _)
  unfold t at hy
  omega

theorem criterion (hn : 0 < n) (hs : ∀ S ∈ F, S ⊆ range (n + 1))
    (hf : ∀ S ∈ F, 1 < S.card) (H : ℕ) :
    (∀ t, H < t → n < t → output n t F = modulus n t) ↔ covers n F :=
  ⟨forced hn hs H,fun hc _ _ ht => recover hn ht hs hf hc⟩

end Erdos677.ReadNet
