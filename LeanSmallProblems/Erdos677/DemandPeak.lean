module

public import LeanSmallProblems.Erdos677.DemandOpt

/-!
# 每次删一个高层素因子都可行时的精确最优值
-/

@[expose] public section
namespace Erdos677.DemandPeak
open Finset DemandMix DemandOpt

variable {k d A Q C m : ℕ} {P : ℕ → Prop}

lemma down {n : ℕ} (hm : m ∣ n) (hn : feasible k d P n) : feasible k d P m := by
  obtain ⟨f,hf,he⟩ := hn
  exact ⟨f,hf,hm.trans he⟩

lemma missing (hm : m ∣ A) (hq : Q ∣ A) (h : ¬Q ∣ m) :
    ∃ p, p.Prime ∧ p ∣ Q ∧ m ∣ A / p := by
  have hc : ¬Q.Coprime (A / m) := by
    intro he
    exact h (he.dvd_of_dvd_mul_right (by rw [Nat.mul_div_cancel' hm]; exact hq))
  obtain ⟨p,hp,hq',hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  refine ⟨p,hp,hq',(Nat.dvd_div_iff_mul_dvd (hq'.trans hq)).mpr ?_⟩
  rw [mul_comm]
  exact (Nat.dvd_div_iff_mul_dvd hm).mp hr

theorem spectrum (he : A = C * Q) (hc : C.Coprime Q)
    (hl : ∀ f : ℕ → ℕ, (∀ i ∈ Ioc 0 k, P (f i)) → C ∣ ∏ i ∈ Ioc 0 k, price k d i (f i))
    (hn : ¬feasible k d P A)
    (h : ∀ p : ℕ, p.Prime → p ∣ Q → feasible k d P (A / p)) (hm : m ∣ A) :
    feasible k d P m ↔ ¬Q ∣ m := by
  constructor
  · rintro ⟨f,hf,hd⟩ hu
    apply hn
    exact ⟨f,hf,he.symm ▸ hc.mul_dvd_of_dvd_of_dvd (hl f hf) (hu.trans hd)⟩
  intro hu
  obtain ⟨p,hp,hq,hv⟩ := missing hm (by rw [he]; exact dvd_mul_left _ _) hu
  exact down hv (h p hp hq)

theorem drop (he : A = C * Q)
    (hl : ∀ f : ℕ → ℕ, (∀ i ∈ Ioc 0 k, P (f i)) → C ∣ ∏ i ∈ Ioc 0 k, price k d i (f i))
    (hn : ¬feasible k d P A) (hm : m ∣ A) (hh : feasible k d P m) :
    ∃ p, p.Prime ∧ p ∣ Q ∧ m ∣ A / p := by
  obtain ⟨f,hf,hd⟩ := hh
  obtain ⟨b,hb⟩ := hl f hf
  have ht : ¬Q ∣ b := fun h => hn ⟨f,hf,by rw [he,hb]; exact Nat.mul_dvd_mul_left _ h⟩
  have hu : ¬Q ∣ Q.gcd b := fun h => ht (h.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨p,hp,hq,hg⟩ := missing (Nat.gcd_dvd_left Q b) dvd_rfl hu
  have hw := Nat.dvd_gcd hm hd
  rw [he,hb,Nat.gcd_mul_left] at hw
  refine ⟨p,hp,hq,hw.trans ?_⟩
  rw [he,Nat.mul_div_assoc _ hq]
  exact Nat.mul_dvd_mul_left _ hg

theorem criterion (he : A = C * Q)
    (hl : ∀ f : ℕ → ℕ, (∀ i ∈ Ioc 0 k, P (f i)) → C ∣ ∏ i ∈ Ioc 0 k, price k d i (f i))
    (hn : ¬feasible k d P A)
    (h : ∀ p : ℕ, p.Prime → p ∣ Q → feasible k d P (A / p)) (hm : m ∣ A) :
    feasible k d P m ↔ ∃ p, p.Prime ∧ p ∣ Q ∧ m ∣ A / p := by
  refine ⟨drop he hl hn hm,?_⟩
  rintro ⟨p,hp,hq,hv⟩
  exact down hv (h p hp hq)

theorem peak (ha : 0 < A) (hq : 1 < Q) (hd : Q ∣ A)
    (hs : ∀ m, m ∣ A → (feasible k d P m ↔ ∃ p, p.Prime ∧ p ∣ Q ∧ m ∣ A / p)) :
    best k d A P = A / Q.minFac := by
  have hp := Nat.minFac_prime hq.ne'
  have hv := Nat.minFac_dvd Q
  have hb := hv.trans hd
  apply le_antisymm
  · apply upper
    intro m hm hf
    obtain ⟨p,he,hp',ht⟩ := (hs m hm).mp hf
    have hw : 0 < A / p := Nat.div_pos (Nat.le_of_dvd ha (hp'.trans hd)) he.pos
    exact (Nat.le_of_dvd hw ht).trans
      (Nat.div_le_div_left (Nat.minFac_le_of_dvd he.two_le hp') hp.pos)
  apply lower ha (Nat.div_dvd_of_dvd hb)
  exact (hs _ (Nat.div_dvd_of_dvd hb)).mpr ⟨_,hp,hv,dvd_rfl⟩

end Erdos677.DemandPeak
