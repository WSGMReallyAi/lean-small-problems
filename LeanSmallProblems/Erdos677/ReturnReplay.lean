module

public import LeanSmallProblems.Erdos677.RelayRound

/-!
# 部分外侧点的动态重查

学案第 12 份的容量公式。只假设规则在该点允许的部分恰为目标整数
所含部分。无须覆盖全部外侧点，亦不需要预设检查次数。
-/

@[expose] public section
namespace Erdos677.ReturnReplay
open RelaySweep RelayRound

variable {E B D k b : ℕ} {r : Rule} {rs : List Rule}

def exactAt (B : ℕ) (r : Rule) :=
  0 < r.1 ∧ 0 < r.2 ∧ B.gcd r.1 = r.1.gcd r.2

def capacity (p : ℕ) (r : Rule) := r.1.factorization p - r.2.factorization p

theorem outer (hk : 0 < k) (hb : k ≤ b) (hr : r ∈ points b k) :
    exactAt (lcmInterval b k) r := by
  have hs := sound hb (full b k) r hr
  have ha : r.1.gcd r.2 ∣ lcmInterval b k := by
    obtain ⟨j,hj,rfl|rfl⟩ := (full b k _).mp hr
    · exact back hk hb hj (.inl rfl)
    exact back hk hb hj (.inr rfl)
  refine ⟨?_,?_,Nat.dvd_antisymm (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hs)
    (Nat.dvd_gcd ha (Nat.gcd_dvd_left _ _))⟩
  · obtain ⟨j,hj,rfl|rfl⟩ := (full b k _).mp hr <;> simp only [left,right] <;> omega
  obtain ⟨j,_,rfl|rfl⟩ := (full b k _).mp hr <;> exact Nat.lcmUpto_pos _

theorem single (hE : 0 < E) (hB : 0 < B) (hr : exactAt B r) (p : ℕ) :
    (trim E r).factorization p = min (E.factorization p) (B.factorization p) +
      (E.factorization p - B.factorization p - capacity p r) := by
  obtain ⟨hx,hl,he⟩ := hr
  have hg := congrArg (fun n : ℕ => n.factorization p) he
  simp only [Nat.factorization_gcd hB.ne' hx.ne',Nat.factorization_gcd hx.ne' hl.ne',
    Finsupp.inf_apply] at hg
  rw [trim,Nat.factorization_div (portion E r),Finsupp.tsub_apply,charge,
    Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd (Nat.gcd_pos_of_pos_left _ hE).ne' hl.ne',
    Nat.factorization_gcd hE.ne' hx.ne',capacity]
  simp only [Finsupp.inf_apply]
  omega

theorem accumulate (hE : 0 < E) (hB : 0 < B) (hs : ∀ r ∈ rs, exactAt B r) (p : ℕ) :
    (run E rs).factorization p = min (E.factorization p) (B.factorization p) +
      (E.factorization p - B.factorization p - (rs.map (capacity p)).sum) := by
  induction rs generalizing E with
  | nil => simp only [run,List.foldl_nil,List.map_nil,List.sum_nil]; omega
  | cons r rs ih =>
    have ht := single hE hB (hs r (by simp)) p
    have hu := Nat.pos_of_dvd_of_pos (down E r) hE
    rw [show run E (r :: rs) = run (trim E r) rs from rfl,
      ih hu (fun z hz => hs z (by simp [hz])),List.map_cons,List.sum_cons,ht]
    omega

theorem enough (hE : 0 < E) (hB : 0 < B) (hs : ∀ r ∈ rs, exactAt B r) :
    run E rs = E.gcd B ↔ ∀ p, Nat.Prime p →
      E.factorization p - B.factorization p ≤ (rs.map (capacity p)).sum := by
  constructor
  · intro he p _
    have ht := accumulate hE hB hs p
    rw [he,Nat.factorization_gcd hE.ne' hB.ne',Finsupp.inf_apply] at ht
    omega
  intro h
  obtain ⟨u,hu,_⟩ := accounting hE rs
  have hp := Nat.pos_of_dvd_of_pos (show run E rs ∣ E from ⟨u,hu.trans (mul_comm _ _)⟩) hE
  apply Nat.eq_of_factorization_eq hp.ne' (Nat.gcd_pos_of_pos_left _ hE).ne'
  intro p
  by_cases ht : Nat.Prime p
  · rw [accumulate hE hB hs,Nat.factorization_gcd hE.ne' hB.ne',Finsupp.inf_apply,
      Nat.sub_eq_zero_of_le (h p ht),add_zero]
  rw [Nat.factorization_eq_zero_of_not_prime _ ht,Nat.factorization_eq_zero_of_not_prime _ ht]

/-- 对任意执行记录，最难的输入就是 D。 -/
theorem worst (hD : 0 < D) (hB : 0 < B) (hs : ∀ r ∈ rs, exactAt B r) :
    (∀ E, E ∣ D → run E rs = E.gcd B) ↔ run D rs = D.gcd B := by
  refine ⟨fun h => h D dvd_rfl,fun h E he => ?_⟩
  have ht := Nat.pos_of_dvd_of_pos he hD
  apply (enough ht hB hs).mpr
  intro p hp
  have h₁ := (Nat.factorization_prime_le_iff_dvd ht.ne' hD.ne').mpr he p hp
  exact (Nat.sub_le_sub_right h₁ _).trans ((enough hD hB hs).mp h p hp)

end Erdos677.ReturnReplay
