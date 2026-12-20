module

public import LeanSmallProblems.Erdos677.Reconstruct

/-!
# 邻项的最优余因子

允许为每个素数幂指定不同的代价。普通余因子和原有大素数幂检验
对应两种不同的代价。指数零使邻项等于一时仍有定义。
-/

@[expose] public section
namespace Erdos677.Lift
noncomputable section

def feasible (w : ℕ → ℕ → ℕ) (N c : ℕ) :=
  ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ N ∧ N / p ^ e * w p e ≤ c

lemma available (w : ℕ → ℕ → ℕ) (N : ℕ) : ∃ c, feasible w N c :=
  ⟨_,2,0,Nat.prime_two,by simp,le_rfl⟩

open Classical in
def best (w : ℕ → ℕ → ℕ) (N : ℕ) := Nat.find (available w N)
def both (w : ℕ → ℕ → ℕ) (Y : ℕ) := max (best w (Y - 1)) (best w (Y + 1))
def unitCost (_ _ : ℕ) := 1
def penalty (k p e : ℕ) :=
  if e = 1 ∨ ceiling k < p then 1 else Nat.lcmUpto k * ceiling k

variable {N Y c k p e M : ℕ} {w : ℕ → ℕ → ℕ}

theorem best_iff : best w N ≤ c ↔ feasible w N c := by
  classical
  constructor
  · intro h
    obtain ⟨p,e,hp,hd,hl⟩ := Nat.find_spec (available w N)
    exact ⟨p,e,hp,hd,hl.trans h⟩
  · exact Nat.find_min' (available w N)

theorem both_iff : both w Y ≤ c ↔ feasible w (Y - 1) c ∧ feasible w (Y + 1) c := by
  rw [both,max_le_iff,best_iff,best_iff]

lemma unweighted (h : feasible unitCost N c) :
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ N ∧ N ≤ c * p ^ e := by
  obtain ⟨p,e,hp,hd,hl⟩ := h
  rw [unitCost,mul_one] at hl
  exact ⟨p,e,hp,hd,(Nat.div_mul_cancel hd).symm.le.trans (Nat.mul_le_mul_right _ hl)⟩

theorem optimal_height {m n d X : ℕ}
    (hx : X = m + n + k + 1) (hm : m = n + d) (hk : 2 ≤ k) (hd : k ≤ d)
    (hY : Y = d ∨ (Y = X ∧ Even k)) (he : lcmInterval m k = lcmInterval n k) :
    let Z := if Y = d then 2 * Nat.lcmUpto k * k else 1
    X ≤ 32 * Z ^ 2 * both unitCost Y ^ 2 * (Nat.lcmUpto k) ^ 9 := by
  obtain ⟨h₁,h₂⟩ := (both_iff (w := unitCost) (Y := Y)).mp le_rfl
  obtain ⟨p,e,hp,hp₁,hp₂⟩ := unweighted h₁
  obtain ⟨q,f,hq,hq₁,hq₂⟩ := unweighted h₂
  exact cofactor_height hx hm hk hd hY hp hq hp₁ hq₁ hp₂ hq₂ he

lemma charge : large k M p e ↔ penalty k p e ^ 2 * M < (p ^ e) ^ 2 := by
  have hl := Nat.lcmUpto_pos k
  have ht : 0 < Nat.lcmUpto k * ceiling k := by unfold ceiling; positivity
  unfold large penalty
  split
  · rename_i h
    simp only [one_pow,one_mul]
    tauto
  · rename_i h
    have hm := Nat.le_mul_of_pos_left M (pow_pos ht 2)
    constructor
    · rintro ⟨_,hh⟩
      exact hh.resolve_left (fun he ↦ h (.inl he)) |>.resolve_left (fun he ↦ h (.inr he))
    · exact fun hh ↦ ⟨hm.trans_lt hh,.inr (.inr hh)⟩

theorem trigger (hn : 0 < N) :
    best (penalty k) N ^ 2 * M < N ^ 2 ↔
    ∃ p e : ℕ, p.Prime ∧ p ^ e ∣ N ∧ large k M p e := by
  have key {p e : ℕ} (hd : p ^ e ∣ N) : large k M p e ↔
      (N / p ^ e * penalty k p e) ^ 2 * M < N ^ 2 := by
    have ht := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    rw [charge,← mul_lt_mul_iff_right₀ (pow_pos ht 2),← mul_pow, Nat.div_mul_cancel hd,
      mul_pow,mul_assoc]
  constructor
  · intro h
    obtain ⟨p,e,hp,hd,hl⟩ := (best_iff (w := penalty k) (N := N)).mp le_rfl
    exact ⟨p,e,hp,hd,(key hd).mpr
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hl 2)).trans_lt h)⟩
  · rintro ⟨p,e,hp,hd,h⟩
    have ht := (best_iff (w := penalty k) (N := N)).mpr ⟨p,e,hp,hd,le_rfl⟩
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)).trans_lt ((key hd).mp h)

theorem weighted_alternative {m n d X : ℕ}
    (hx : X = m + n + k + 1) (hm : m = n + d) (hk : 2 ≤ k) (hd : k ≤ d)
    (hY : Y = d ∨ (Y = X ∧ Even k)) (he : lcmInterval m k = lcmInterval n k) :
    (Y - 1) ^ 2 ≤ best (penalty k) (Y - 1) ^ 2 * H m n k ∨
    (Y + 1) ^ 2 ≤ best (penalty k) (Y + 1) ^ 2 * H m n k := by
  by_contra! h
  obtain ⟨p,e,hp,h₁,hu⟩ := (trigger (by omega)).mp h.1
  obtain ⟨q,f,hq,h₂,hv⟩ := (trigger (by omega)).mp h.2
  rcases hY with rfl|⟨rfl,hk'⟩
  · exact exclude_gap hm hk hd hp hq h₁ h₂ hu hv he
  · exact exclude_sum_power hx hk hk' (by omega) hp hq h₁ h₂ hu hv he

end
end Erdos677.Lift
