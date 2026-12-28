module

public import LeanSmallProblems.Erdos677.ShiftBack

/-!
# 连接真实损耗、仅依赖间距的整除上限及按高层回推的上限
-/

@[expose] public section
namespace Erdos677.ShiftRatio
open Finset ShiftPulse ShiftTree ShiftPeak ShiftBack Period

variable {n m k d p : ℕ} {z : ℤ}

def amount (n k d p : ℕ) : ℤ :=
  ((loss (n + d) k).factorization p : ℤ) - (loss n k).factorization p

def allowance (k d : ℕ) :=
  Nat.lcmUpto k / (Nat.lcmUpto k).gcd (k.lcm d)

def limit (k d p : ℕ) := safe k d p (Nat.log p k)

theorem positive (k d : ℕ) : 0 < allowance k d :=
  Nat.div_pos (Nat.gcd_le_left _ (Nat.lcmUpto_pos k))
    (Nat.gcd_pos_of_pos_left _ (Nat.lcmUpto_pos k))

theorem read (n k d : ℕ) (hp : p.Prime) :
    amount n k d p = score n k d p (Nat.log p k) := by
  have hn := Nat.log_mono_right (b := p) (Nat.sub_le k 1)
  rw [amount,layers _ hp hn,layers _ hp hn,Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib,score]
  apply sum_congr rfl
  intro e he
  obtain ⟨he₁,he₂⟩ := mem_Ioc.mp he
  have hk : k ≠ 0 := fun ht => by simp [ht] at he₂; omega
  exact (loss_read _ _ (pow_pos hp.pos _) (Nat.pow_le_of_le_log hk he₂)).symm

theorem unchanged (hp : p.Prime) (h : m ≡ n [MOD p ^ Nat.log p k]) (d : ℕ) :
    amount m k d p = amount n k d p := by
  rw [read _ _ _ hp,read _ _ _ hp,transfer hp.pos h]

theorem exponent (hp : p.Prime) (hk : 0 < k) (hd : 0 < d) :
    (allowance k d).factorization p = cap k d p (Nat.log p k) := by
  have hm : 0 < k.lcm d := Nat.lcm_pos hk hd
  rw [allowance,Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd (Nat.lcmUpto_pos _).ne' hm.ne',Finsupp.inf_apply,
    Nat.factorization_lcmUpto k hp,cap,sum_boole]
  let b := (k.lcm d).factorization p
  have ht : {e ∈ Ioc 0 (Nat.log p k) | active k d (p^e)} = Ioc b (Nat.log p k) := by
    ext e
    have he : b < e ↔ active k d (p^e) := by
      unfold b active
      rw [Nat.factorization_lcm hk.ne' hd.ne',Finsupp.sup_apply,
        hp.pow_dvd_iff_le_factorization hk.ne',hp.pow_dvd_iff_le_factorization hd.ne']
      omega
    simp only [mem_filter,mem_Ioc,← he]
    omega
  rw [ht,Nat.card_Ioc]
  unfold b
  simp only [Nat.cast_id]
  omega

theorem distribution (hp : p.Prime) (ho : Odd p) (hk : 0 < k) (hd : 0 < d) :
    (∃ n, amount n k d p = z) ↔ |z| ≤ (allowance k d).factorization p := by
  simp only [read _ _ _ hp,exponent hp hk hd]
  exact ⟨fun ⟨n,hn⟩ => hn ▸ bound _ _ n _ hp.pos,fill _ _ _ hp.two_le ho⟩

theorem compatible (hp : p.Prime) (ho : Odd p) (hk : 0 < k) :
    (∃ n, amount n k d p = z ∧ agree n k d p) ↔ |z| ≤ limit k d p := by
  simp only [read _ _ _ hp,limit]
  exact ShiftBack.image hp ho (Nat.pow_le_of_le_log hk.ne' le_rfl)
    (Nat.lt_pow_succ_log_self hp.one_lt k)

theorem saturate (hp : p.Prime) (hk : 0 < k) (hd : 0 < d) (hz : z = 1 ∨ z = -1) :
    ∃ n, amount n k d p = z * (allowance k d).factorization p := by
  simp only [read _ _ _ hp,exponent hp hk hd]
  exact ends _ _ _ hp.pos hz

theorem squeeze (n k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    coef n (n + d) k * coef (n + d) n k ∣ allowance k d := by
  have hl := Nat.lcmUpto_pos k
  have hf := Period.squeeze (n := n) (m := n + d) rfl rfl hd hk
  refine hf.trans ?_
  unfold budget allowance
  have he : (Nat.lcmUpto k).gcd (k.lcm d) ∣
      (Nat.lcmUpto k).gcd (cover k d (n + d+n+k+1)) := by
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
      (Nat.lcm_dvd (dvd_lcm_left _ _) ((dvd_lcm_left _ _).trans (dvd_lcm_right _ _))))
  exact Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) he

end Erdos677.ShiftRatio
