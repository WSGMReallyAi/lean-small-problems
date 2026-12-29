module

public import LeanSmallProblems.Erdos677.RelayExit

/-!
# 判定整除与恢复实际终点需要的素数幂

固定补偿量 u，要求对 D 的任意因子 E 判定 E 是否整除 uB。
只需也必须命中每个素数在 uB 中缺少的第一层。
允许 u 改变就必须读到 D 的最高层。
-/

@[expose] public section
namespace Erdos677.RelayLayers
open RelaySweep RelayTerminal RelayRound

variable {D B E u p e b k : ℕ} {rs : List Rule} {r : Rule}

def tests (E u : ℕ) (rs : List Rule) :=
  ∀ r ∈ rs, E.gcd r.1 ∣ u * r.2

def decides (D B u : ℕ) (rs : List Rule) :=
  ∀ E, E ∣ D → (tests E u rs ↔ E ∣ u * B)

def hits (D B u : ℕ) (rs : List Rule) :=
  ∀ p : ℕ, p.Prime → p ^ ((u * B).factorization p + 1) ∣ D →
    ∃ r ∈ rs, p ^ ((u * B).factorization p + 1) ∣ r.1

theorem both (hk : 0 < k) (hb : k ≤ b)
    (hr : ∀ r ∈ rs, r ∈ points b k) :
    (∀ r ∈ rs, safe (lcmInterval b k) r) ∧
    (∀ r ∈ rs, r.1.gcd r.2 ∣ lcmInterval b k) := by
  refine ⟨fun r h => sound hb (full _ _) r (hr _ h),?_⟩
  intro r h
  obtain ⟨j,hj,rfl|rfl⟩ := (full _ _ _).mp (hr r h)
  · exact back hk hb hj (.inl rfl)
  exact back hk hb hj (.inr rfl)

theorem needed (hs : ∀ r ∈ rs, safe B r) (h : E ∣ u * B) : tests E u rs := by
  intro r hr
  apply dvd_trans _ (Nat.mul_dvd_mul_left u (hs r hr))
  rw [← Nat.gcd_mul_left]
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h)
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _))

theorem detection (hB : 0 < B) (hu : 0 < u) (hs : ∀ r ∈ rs, safe B r)
    (hb : ∀ r ∈ rs, r.1.gcd r.2 ∣ B) :
    decides D B u rs ↔ hits D B u rs := by
  have hz := (Nat.mul_pos hu hB).ne'
  constructor
  · intro h p hp hq
    by_contra! hn
    have h₁ := (h _ hq).mp (by
      intro r hr
      have hd : (p ^ ((u * B).factorization p + 1)).gcd r.1 ∣ u * B := by
        obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow hp).mp
          (Nat.gcd_dvd_left (p ^ ((u * B).factorization p + 1)) r.1)
        have ht : i ≠ (u * B).factorization p + 1 := by
          intro ht
          rw [ht] at he
          exact hn r hr (he ▸ Nat.gcd_dvd_right _ _)
        rw [he,hp.pow_dvd_iff_le_factorization hz]
        omega
      apply dvd_trans _ (Nat.mul_dvd_mul_left u (hs r hr))
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd hd ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)))
    rw [hp.pow_dvd_iff_le_factorization hz] at h₁
    omega
  intro h E he
  refine ⟨fun ht => ?_,needed hs⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p i hp hi
  rw [hp.pow_dvd_iff_le_factorization hz]
  by_contra! hn
  have hq := (pow_dvd_pow p hn).trans hi
  obtain ⟨r,hr,hx⟩ := h p hp (hq.trans he)
  have hv := (Nat.dvd_gcd (dvd_mul_of_dvd_right hx u)
    ((Nat.dvd_gcd hq hx).trans (ht r hr)))
  rw [Nat.gcd_mul_left] at hv
  have hz' := (hp.pow_dvd_iff_le_factorization hz).mp
    (hv.trans (Nat.mul_dvd_mul_left u (hb r hr)))
  omega

theorem rescale (hD : 0 < D) (hs : ∀ r ∈ rs, safe B r) :
    (∀ u, 0 < u → decides D B u rs) ↔ total D rs = D / D.gcd B := by
  have h (u : ℕ) : D / D.gcd B ∣ u ↔ D ∣ u * B := by
    rw [Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left D B)
      (Nat.gcd_pos_of_pos_left _ hD),mul_comm (D.gcd B)]
    refine ⟨fun hv => hv.trans (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)),fun hv => ?_⟩
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (dvd_mul_left _ _) hv
  constructor
  · intro he
    have h' (u : ℕ) : total D rs ∣ u ↔ D / D.gcd B ∣ u := by
      by_cases hu : 0 < u
      · rw [total_dvd hD,h]
        exact he u hu D dvd_rfl
      rw [show u = 0 by omega]
      simp
    exact Nat.dvd_antisymm ((h' _).mpr dvd_rfl) ((h' _).mp dvd_rfl)
  intro he u _ E ht
  refine ⟨fun hr => ?_,needed hs⟩
  obtain ⟨v,hv⟩ := ht
  rw [mul_comm] at hv
  have hv' : 0 < v := Nat.pos_of_dvd_of_pos (hv.symm ▸ dvd_mul_right v E) hD
  have h₁ : total D rs ∣ v * u :=
    (total_dvd hD).mpr (fun r hr' => scale hv (hr r hr'))
  rw [he,h,hv,mul_assoc] at h₁
  exact Nat.dvd_of_mul_dvd_mul_left hv' h₁

theorem every (hB : 0 < B) (hs : ∀ r ∈ rs, safe B r)
    (hb : ∀ r ∈ rs, r.1.gcd r.2 ∣ B) :
    (∀ u, 0 < u → decides D B u rs) ↔ covers D B rs := by
  constructor
  · intro hh p i hp hd hn
    rw [hp.pow_dvd_iff_le_factorization hB.ne'] at hn
    let u := p ^ (i - B.factorization p - 1)
    have hu : 0 < u := pow_pos hp.pos _
    have he : (u * B).factorization p + 1 = i := by
      rw [Nat.factorization_mul hu.ne' hB.ne',Finsupp.add_apply]
      unfold u
      rw [Nat.factorization_pow_self hp]
      omega
    have ht := (detection hB hu hs hb).mp (hh u hu) p hp
    rw [he] at ht
    obtain ⟨r,hr,hx⟩ := ht hd
    exact ⟨r,hr,hx,hb r hr⟩
  intro hc _ _ E he
  exact scale_iff hs (fun p i hp hi => hc p i hp (hi.trans he))

theorem recovery (hD : 0 < D) (hB : 0 < B) (hs : ∀ r ∈ rs, safe B r)
    (hb : ∀ r ∈ rs, r.1.gcd r.2 ∣ B) :
    total D rs = D / D.gcd B ↔ ∀ p : ℕ, p.Prime → B.factorization p < D.factorization p →
      ∃ r ∈ rs, p ^ D.factorization p ∣ r.1 := by
  rw [← rescale hD hs,every hB hs hb]
  constructor
  · intro hc p hp he
    obtain ⟨r,hr,hx,_⟩ := hc p _ hp ((hp.pow_dvd_iff_le_factorization hD.ne').mpr le_rfl)
      (fun ht => he.not_ge ((hp.pow_dvd_iff_le_factorization hB.ne').mp ht))
    exact ⟨r,hr,hx⟩
  intro hh p i hp hd hn
  rw [hp.pow_dvd_iff_le_factorization hD.ne'] at hd
  rw [hp.pow_dvd_iff_le_factorization hB.ne'] at hn
  obtain ⟨r,hr,hx⟩ := hh p hp (by omega)
  exact ⟨r,hr,(pow_dvd_pow p hd).trans hx,hb r hr⟩

end Erdos677.RelayLayers
