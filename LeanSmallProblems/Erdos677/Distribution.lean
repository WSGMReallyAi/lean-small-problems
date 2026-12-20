module

public import LeanSmallProblems.Erdos677.Factors

/-!
# Erdős 677 任意位置和任意观测族的联合取值

每个最高素数幂须选同一位置同时满足所有观测。行、列和高维切片只改变权函数。
-/

@[expose] public section
namespace Erdos677.Distribution
open Finset Factors

variable {ι τ : Type*} {N : ℕ} {c u : ι → ℕ} {w : τ → ι → ℕ} {b : τ → ℕ}

def localTest (b : τ → ℕ) (w : τ → ι → ℕ) (i : ι) (q : ℕ) : Prop :=
  ∀ a, q.gcd (b a) = q.gcd (w a i)

lemma restrict {i : ι} {q d : ℕ} (h : localTest b w i q) (hd : d ∣ q) :
    localTest b w i d := by
  intro a
  have he := congrArg (Nat.gcd d) (h a)
  simpa only [← Nat.gcd_assoc,Nat.gcd_eq_left hd] using he

lemma gcd_product {α : Type*} {f : α → ℕ} {s : Finset α}
    (hc : (↑s : Set α).Pairwise (fun i j ↦ (f i).Coprime (f j))) (v : ℕ) :
    (∏ i ∈ s, f i).gcd v = ∏ i ∈ s, (f i).gcd v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : (f i).Coprime (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj ↦ hc (mem_insert_self _ _) (mem_insert_of_mem hj)
        (by rintro rfl; contradiction)
    rw [prod_insert hi,prod_insert hi,Nat.gcd_comm, h.gcd_mul, Nat.gcd_comm v,
      Nat.gcd_comm v, ih (fun _ ha _ hb he ↦ hc (mem_insert_of_mem ha) (mem_insert_of_mem hb) he)]

/-- 实现要求所有权函数读数在同一族 u 上同时成立。 -/
def joint (N : ℕ) (c : ι → ℕ) (w : τ → ι → ℕ) (b : τ → ℕ) : Prop :=
  ∃ u, Fits N c u ∧ (∏ᶠ i, u i) = N ∧ ∀ a, (∏ᶠ i, (u i).gcd (w a i)) = b a

private lemma observe (hn : 0 < N) (hf : Fits N c u) (he : (∏ᶠ i, u i) = N)
    (a : τ) : ((∏ᶠ i, (u i).gcd (w a i)) = b a) ↔
      b a ∣ N ∧ ∀ i, (u i).gcd (b a) = (u i).gcd (w a i) := by
  classical
  let s := (hf.finite hn).toFinset
  have hs : Function.mulSupport u ⊆ (↑s : Set ι) := fun _ hi ↦
    (hf.finite hn).mem_toFinset.mpr hi
  let f (i : ι) := (u i).gcd (w a i)
  have hsub : Function.mulSupport f ⊆ (↑s : Set ι) := by
    intro i hi
    exact hs (show u i ≠ 1 from fun h ↦ hi (by simp [f,h]))
  rw [finprod_eq_prod_of_mulSupport_subset f hsub]
  rw [finprod_eq_prod_of_mulSupport_subset u hs] at he
  constructor
  · intro ha
    rw [← ha]
    refine ⟨he ▸ prod_dvd_prod_of_dvd _ u (fun _ _ ↦ Nat.gcd_dvd_left _ _),?_⟩
    intro i
    by_cases hi : i ∈ s
    · have hc : (∏ j ∈ s.erase i, f j).Coprime (u i) := by
        apply Nat.Coprime.prod_left
        exact fun j hj ↦ Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _)
          (hf.cop (mem_erase.mp hj).1)
      rw [← prod_erase_mul _ _ hi,Nat.gcd_comm]
      exact Nat.gcd_mul_of_coprime_of_dvd hc (Nat.gcd_dvd_left _ _)
    · have h : u i = 1 := by by_contra hn'; exact hi (hs hn')
      simp [h]
  · rintro ⟨hd,hh⟩
    calc
      _ = ∏ i ∈ s, (u i).gcd (b a) := prod_congr rfl fun i _ ↦ (hh i).symm
      _ = (∏ i ∈ s, u i).gcd (b a) :=
        (gcd_product (fun _ _ _ _ hij ↦ hf.cop hij) _).symm
      _ = b a := by rw [he,Nat.gcd_eq_right hd]

private noncomputable def permitted (N : ℕ) (c : ι → ℕ) (w : τ → ι → ℕ) (b : τ → ℕ)
    (i : ι) : Finset ℕ := by
  classical
  exact N.divisors.filter fun q ↦ q ∣ c i ∧ localTest b w i q

private lemma permit_iff (hn : 0 < N) (i : ι) (q : ℕ) :
    q ∣ (permitted N c w b i).lcm id ↔ q ∣ N ∧ q ∣ c i ∧ localTest b w i q := by
  classical
  let S := permitted N c w b i
  have spec (z : ℕ) : z ∈ S ↔ z ∣ N ∧ z ∣ c i ∧ localTest b w i z := by
    simp [S,permitted,Nat.mem_divisors,hn.ne']
  have dn : S.lcm id ∣ N := lcm_dvd fun z hz ↦ ((spec z).mp hz).1
  have dc : S.lcm id ∣ c i := lcm_dvd fun z hz ↦ ((spec z).mp hz).2.1
  refine ⟨fun h ↦ ⟨h.trans dn,h.trans dc,restrict ?_ h⟩,fun h ↦ dvd_lcm ((spec q).mpr h)⟩
  intro a
  have key (v p e : ℕ) (hp : p.Prime) (he : e ≠ 0)
      (h : p ^ e ∣ (S.lcm id).gcd v) : ∃ z ∈ S, p ^ e ∣ z.gcd v := by
    obtain ⟨hd,hv⟩ := Nat.dvd_gcd_iff.mp h
    have hz (z : ℕ) (h : z ∈ S) : id z ≠ 0 :=
      (Nat.pos_of_dvd_of_pos ((spec z).mp h).1 hn).ne'
    rw [hp.pow_dvd_iff_le_factorization (Nat.pos_of_dvd_of_pos dn hn).ne',
      Finset.factorization_lcm hz, Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero he)] at hd
    obtain ⟨z,hz',hh⟩ := hd
    exact ⟨z,hz',Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization (hz z hz')).mpr hh) hv⟩
  apply Nat.dvd_antisymm <;> rw [Nat.dvd_iff_prime_pow_dvd_dvd] <;> intro p e hp hd <;>
    by_cases he : e = 0
  · simp [he]
  · obtain ⟨z,hz,hh⟩ := key _ p e hp he hd
    rw [((spec z).mp hz).2.2 a] at hh
    exact hh.trans (Nat.gcd_dvd_gcd_of_dvd_left _ (dvd_lcm hz))
  · simp [he]
  · obtain ⟨z,hz,hh⟩ := key _ p e hp he hd
    rw [← ((spec z).mp hz).2.2 a] at hh
    exact hh.trans (Nat.gcd_dvd_gcd_of_dvd_left _ (dvd_lcm hz))

theorem joint_iff (hn : 0 < N) :
    joint N c w b ↔ (∀ a, b a ∣ N) ∧
      ∀ p ∈ N.primeFactors, ∃ i, p ^ N.factorization p ∣ c i ∧
        localTest b w i (p ^ N.factorization p) := by
  let y := fun i ↦ (permitted N c w b i).lcm id
  constructor
  · rintro ⟨u,hf,he,ho⟩
    have hh := fun a ↦ (observe (w := w) (b := b) hn hf he a).mp (ho a)
    have hy : Fits N y u := ⟨hf.left,fun i ↦ (permit_iff hn i _).mpr
      ⟨hf.left i,hf.right i,fun a ↦ (hh a).2 i⟩,hf.cop⟩
    refine ⟨fun a ↦ (hh a).1,fun p hp ↦ ?_⟩
    obtain ⟨i,hi⟩ := ((range_iff hn).mp ⟨u,hy,he⟩).2 p hp
    exact ⟨i,((permit_iff hn i _).mp hi).2⟩
  · rintro ⟨hb,hp⟩
    obtain ⟨u,hu,he⟩ := (range_iff (y := y) (D := N) hn).mpr (by
      refine ⟨dvd_rfl,fun p h ↦ ?_⟩
      obtain ⟨i,hc,ht⟩ := hp p h
      exact ⟨i,(permit_iff hn i _).mpr ⟨((Nat.prime_of_mem_primeFactors h
        ).pow_dvd_iff_le_factorization hn.ne').mpr le_rfl,hc,ht⟩⟩)
    have hh (i : ι) := (permit_iff (c := c) (w := w) (b := b) hn i _).mp (hu.right i)
    have hf : Fits N c u := ⟨hu.left,fun i ↦ (hh i).2.1,hu.cop⟩
    exact ⟨u,hf,he,fun a ↦ (observe hn hf he a).mpr ⟨hb a,fun i ↦ (hh i).2.2 a⟩⟩

end Erdos677.Distribution
