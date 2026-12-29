module

public import LeanSmallProblems.Erdos677.ReturnRate

/-!
# 固定间距与任意间距族的定位能力

读取所有非负平移处的增长位。一个起点与更晚的起点不可分，当且仅当
前者已完全进入周期部分，且两者的损耗保证表相同。
-/

@[expose] public section
namespace Erdos677.ReturnTrace
open Period RelayGrowth ShiftRatio

variable {x y r k d t W : ℕ}

theorem high (hk : 0 < k) (hd : k ≤ d) (hx : RelayGrowth.bound k d < x) :
    increases x k d = guaranteed x k d := by
  refine Set.Subset.antisymm (fun t ht => ?_) (inclusion hk hd _)
  exact le_of_not_gt fun h =>
    (RelayGrowth.reverse hk (by omega : RelayGrowth.bound k d < x + t) h).not_ge (le_of_lt ht)

theorem phase {Q : ℕ} (hq : Nat.lcmUpto (k - 1) ∣ Q) (hx : x ≡ y [MOD Q]) :
    guaranteed x k d = guaranteed y k d := by
  ext t
  have h := (hx.of_dvd hq).add_right t
  simp only [guaranteed,Set.mem_ofPred_eq,periodic (k := k) h,periodic (k := k) (h.add_right d)]

theorem later (h : increases x k d = guaranteed x k d) (r : ℕ) :
    increases (x + r) k d = guaranteed (x + r) k d := by
  ext t
  simpa only [increases,guaranteed,Set.mem_ofPred_eq,add_assoc] using
    (show r+t ∈ increases x k d ↔ r+t ∈ guaranteed x k d by rw [h])

theorem repeated (hk : 0 < k) (hd : k ≤ d) (hr : 0 < r)
    (h : increases x k d = increases (x + r) k d) :
    increases x k d = guaranteed x k d := by
  have step (n : ℕ) : increases x k d = increases (x + r*n) k d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← add_assoc,ih]
      ext t
      simpa only [increases,Set.mem_ofPred_eq,add_assoc,add_left_comm,add_comm] using
        (show r*n+t ∈ increases x k d ↔ r*n+t ∈ increases (x + r) k d by rw [← h])
  let T := Nat.lcmUpto (k-1)
  let n := T * (RelayGrowth.bound k d + 1)
  have hx : RelayGrowth.bound k d < x + r*n :=
    (Nat.le_mul_of_pos_left _ (show 0 < T from Nat.lcmUpto_pos _)).trans
      ((Nat.le_mul_of_pos_left n hr).trans (Nat.le_add_left _ _))
  have hm : x + r*n ≡ x [MOD T] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right (dvd_mul_right T (RelayGrowth.bound k d + 1)) r)).add_left x
  exact (step n).trans ((high hk hd hx).trans (phase dvd_rfl hm))

/-- 完整的相同读数判据，不要求间距只改变一个素数的损耗层。 -/
theorem indistinguishable (hk : 0 < k) (hd : k ≤ d) (hxy : x < y) :
    increases x k d = increases y k d ↔
      increases x k d = guaranteed x k d ∧ guaranteed x k d = guaranteed y k d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hxy.le
  constructor
  · intro h
    have ht := repeated hk hd (by omega : 0 < r) h
    exact ⟨ht,ht.symm.trans (h.trans (later ht r))⟩
  rintro ⟨ht,hg⟩
  exact ht.trans (hg.trans (later ht r).symm)

theorem inactive (hk : 0 < k) (hd : k ≤ d) (h : allowance k d ≤ 1) (x : ℕ) :
    increases x k d = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  apply inclusion hk hd x
  exact (ReturnRate.bound hk (hk.trans_le hd) (x+t)).trans
    (by simpa using Nat.mul_le_mul_right (loss (x+t) k) h)

/-- 分界选为整张表上第一次不增长，无须逐相位求根。 -/
theorem cut (hk : 0 < k) (hd : k ≤ d) (ha : 1 < allowance k d)
    (hw : 4 * (W + k) ≤ d) :
    ∃ z, W < z ∧ lcmInterval (z+d) k ≤ lcmInterval z k ∧
      ∀ x < z, lcmInterval x k < lcmInterval (x+d) k := by
  obtain ⟨n,hn,_,he⟩ := ReturnRate.peak hk (hk.trans_le hd) (RelayGrowth.bound k d + 1)
  have hf : loss n k < loss (n+d) k := by
    rw [he]
    simpa using Nat.mul_lt_mul_of_pos_right ha (loss_pos n k)
  have hh : ∃ z, lcmInterval (z+d) k ≤ lcmInterval z k :=
    ⟨n,(RelayGrowth.reverse hk hn hf).le⟩
  classical
  have hz := Nat.find_spec hh
  refine ⟨Nat.find hh,?_,hz,fun a ha => lt_of_not_ge (Nat.find_min hh ha)⟩
  by_contra! hl
  have ht := ReturnFirst.scaled (x := Nat.find hh) hk
    (show k ≤ Nat.find hh + d by omega) 1 (by omega)
  simp only [one_pow,one_mul] at ht
  exact hz.not_gt ht

theorem separate (hk : 0 < k) (hd : k ≤ d) (ha : 1 < allowance k d)
    (hw : 4 * (W + k) ≤ d) :
    ∃ z, W < z ∧ ∀ x y, x < y → y ≤ W →
      z - y ∈ increases x k d ∧ z - y ∉ increases y k d := by
  obtain ⟨z,hz,hl,hu⟩ := cut hk hd ha hw
  refine ⟨z,hz,fun x y hxy hy => ⟨hu _ (by omega),?_⟩⟩
  change ¬lcmInterval (y+(z - y)) k < lcmInterval (y+(z - y)+d) k
  rw [Nat.add_sub_of_le (by omega)]
  exact hl.not_gt

/-- 任意间距族，允许每个间距的全部非负平移。 -/
theorem family (hk : 0 < k) (S : Set ℕ) (hs : ∀ d ∈ S, k ≤ d) :
    (∀ x y, x < y → ∃ d ∈ S, increases x k d ≠ increases y k d) ↔
      ∀ H, ∃ d ∈ S, H ≤ d ∧ 1 < allowance k d := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨H,hH⟩ := hn
    let x := RelayGrowth.bound k H + 1
    let T := Nat.lcmUpto (k-1)
    obtain ⟨d,hd,he⟩ := h x (x+T) (Nat.lt_add_of_pos_right (Nat.lcmUpto_pos _))
    by_cases hl : H ≤ d
    · exact he ((inactive hk (hs _ hd) (hH _ hd hl) _).trans
        (inactive hk (hs _ hd) (hH _ hd hl) _).symm)
    have hx : RelayGrowth.bound k d < x :=
      Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by omega : 1+(d+k) ≤ 1+(H+k)) _))
    have ht := high hk (hs _ hd) hx
    have hm : x + T ≡ x [MOD T] := by simp
    exact he (ht.trans ((phase dvd_rfl hm).symm.trans (later ht T).symm))
  intro h x y hxy
  obtain ⟨d,hd,hw,ha⟩ := h (4*(y+k))
  obtain ⟨z,_,hz⟩ := separate hk (hs _ hd) ha hw
  obtain ⟨h₁,h₂⟩ := hz x y hxy le_rfl
  exact ⟨d,hd,fun he => h₂ (he ▸ h₁)⟩

end Erdos677.ReturnTrace
