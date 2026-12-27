module

public import LeanSmallProblems.Erdos677.RayBranches

/-!
# 整块覆盖与局部平方的充要条件

完整素数幂在两侧都可取时统一分入单位侧。平方根只需在两两互素的新增部分
逐步合并。最后得到的 t 是 T 的倍数，未要求它整除 G。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset

variable {ι : Type*} {S a b G T : ℕ} {R : ℤ} {P : ι → Polynomial ℤ}

private theorem block_coprime {F : ℕ → Prop} {z : ℕ}
    (h : ∀ d, d ∣ S → d.Coprime (S / d) → F d → d.Coprime z) :
    (blockMax S F).Coprime z := by
  classical
  unfold blockMax
  apply Nat.Coprime.of_dvd_left (lcm_dvd_prod _ _)
  apply Nat.Coprime.prod_left
  intro d hd
  obtain ⟨hm,hc,hf⟩ := mem_filter.mp hd
  exact h d (Nat.mem_divisors.mp hm).1 hc hf

/-- 对所有可选整块取最小公倍数后，所得约数仍是一整块。 -/
theorem blockMax_whole (F : ℕ → Prop) (hs : 0 < S) :
    (blockMax S F).Coprime (S / blockMax S F) := by
  apply block_coprime
  intro d hd hc hf
  have h : d ∣ blockMax S F := dvd_blockMax hs (Nat.mul_div_cancel' hd) hc hf
  exact hc.of_dvd_right (Nat.div_dvd_div_left (blockMax_dvd fun _ h _ _ ↦ h) h)

private theorem square_transfer {d t u : ℕ} (h : t ≡ u [MOD d])
    (hu : (d : ℤ) ∣ (u : ℤ) ^ 2 - R) : (d : ℤ) ∣ (t : ℤ) ^ 2 - R := by
  have hd := (h.symm.pow 2).dvd
  rw [Nat.cast_pow, Nat.cast_pow] at hd
  simpa only [sub_add_sub_cancel] using dvd_add hd hu

private theorem square_lcm (hs : 0 < S) (ha : a ∣ S) (hb : b ∣ S)
    (hc : a.Coprime (S / a))
    (hu : ∃ u : ℕ, (a : ℤ) ∣ (u : ℤ) ^ 2 - R)
    (hv : ∃ v : ℕ, (b : ℤ) ∣ (v : ℤ) ^ 2 - R) :
    ∃ t : ℕ, (↑(a.lcm b) : ℤ) ∣ (t : ℤ) ^ 2 - R := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  let c := a.lcm b / a
  have h : a * c = a.lcm b := Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)
  have hp := Nat.pos_of_dvd_of_pos ha hs
  have hcb : c ∣ b := Nat.dvd_of_mul_dvd_mul_left hp (h.dvd.trans (Nat.lcm_dvd_mul _ _))
  have hac : a.Coprime c := hc.of_dvd_right (Nat.dvd_of_mul_dvd_mul_left hp
    (h.dvd.trans ((Nat.lcm_dvd ha hb).trans (Nat.mul_div_cancel' ha).symm.dvd)))
  obtain ⟨t,ht,ht'⟩ := Nat.chineseRemainder hac u v
  refine ⟨t, ?_⟩
  rw [← h, Nat.cast_mul]
  exact hac.isCoprime.mul_dvd (square_transfer ht hu)
    (square_transfer ht' ((Int.natCast_dvd_natCast.mpr hcb).trans hv))

private theorem block_square {F : ℕ → Prop} (hs : 0 < S)
    (hf : ∀ d, F d → ∃ u : ℕ, (d : ℤ) ∣ (u : ℤ) ^ 2 - R) :
    ∃ u : ℕ, (↑(blockMax S F) : ℤ) ∣ (u : ℤ) ^ 2 - R := by
  classical
  have aux (I : Finset ℕ) (h : ∀ d ∈ I, d ∣ S ∧ d.Coprime (S / d) ∧
      ∃ u : ℕ, (d : ℤ) ∣ (u : ℤ) ^ 2 - R) :
      ∃ u : ℕ, (↑(I.lcm id) : ℤ) ∣ (u : ℤ) ^ 2 - R := by
    induction I using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert d I _ ih =>
      obtain ⟨hd,hc,hu⟩ := h d (mem_insert_self _ _)
      have hI := fun i (hi : i ∈ I) ↦ h i (mem_insert_of_mem hi)
      rw [Finset.lcm_insert]
      exact square_lcm hs hd (Finset.lcm_dvd fun i hi ↦ (hI i hi).1) hc hu (ih hI)
  unfold blockMax
  apply aux
  intro d hd
  obtain ⟨hm,hc,hu⟩ := mem_filter.mp hd
  exact ⟨(Nat.mem_divisors.mp hm).1,hc,hf d hu⟩

/-- 每个可选整块上存在平方根，便能在单位侧的整个模数上选取一个平方根。 -/
theorem unitSide_square (hs : 0 < S) :
    ∃ u : ℕ, (↑(unitSide S T R P) : ℤ) ∣ (u : ℤ) ^ 2 - R :=
  block_square hs fun _ hf ↦ hf.2.1

/-- 只要求零侧整除 G²，单位侧与 T 互素。覆盖充分给出一个共同的平方及其分解。 -/
theorem local_square_of_cover (hs : 0 < S)
    (he : (zeroSide S G P).lcm (unitSide S T R P) = S) :
    ∃ t a b : ℕ, rootSplit S R (t ^ 2) a b ∧ a ∣ G ^ 2 ∧ b.Coprime T ∧ T ∣ t ∧
      ∀ i, (S : ℤ) ∣ (P i).eval (↑(t ^ 2 : ℕ) : ℤ) := by
  let b := unitSide S T R P
  let a := S / b
  have hb : b ∣ S := (Nat.dvd_lcm_right _ _).trans he.dvd
  have hab : a * b = S := (mul_comm _ _).trans (Nat.mul_div_cancel' hb)
  have hc : a.Coprime b := (blockMax_whole _ hs).symm
  have ha : a ∣ zeroSide S G P := hc.dvd_of_dvd_mul_right
    ((dvd_mul_right _ _).trans (hab.dvd.trans (he.symm.dvd.trans (Nat.lcm_dvd_mul _ _))))
  have hbt : b.Coprime (R.natAbs * T) := block_coprime fun _ _ _ hf ↦ hf.1
  obtain ⟨hr,ht⟩ := Nat.coprime_mul_iff_right.mp hbt
  obtain ⟨u,hu⟩ := unitSide_square (P := P) (R := R) (T := T) hs
  obtain ⟨t,ht₀,ht₁⟩ := Nat.chineseRemainder (hc.mul_left ht.symm) 0 u
  have h₀ := Nat.modEq_zero_iff_dvd.mp ht₀
  have h₁ : (b : ℤ) ∣ (↑(t ^ 2 : ℕ) : ℤ) - R := by
    rw [Nat.cast_pow]
    exact square_transfer ht₁ hu
  have hx : rootSplit S R (t ^ 2) a b := by
    refine ⟨hab,hc,(dvd_mul_right _ _).trans (h₀.trans (dvd_pow_self _ (by decide : 2 ≠ 0))),
      h₁,?_⟩
    apply Nat.coprime_of_dvd
    intro l hl hlb hlt
    have hd := dvd_sub (Int.natCast_dvd_natCast.mpr hlt)
      ((Int.natCast_dvd_natCast.mpr hlb).trans h₁)
    rw [sub_sub_cancel] at hd
    exact hl.not_dvd_one ((Nat.dvd_gcd hlb (Int.natCast_dvd.mp hd)).trans hr.gcd_eq_one.dvd)
  refine ⟨t,a,b,hx,ha.trans (blockMax_dvd fun _ _ _ hf ↦ hf.1),
    ht,(dvd_mul_left _ _).trans h₀,fun i ↦ (hx.eval_iff _).mpr ?_⟩
  exact ⟨Int.natCast_dvd.mpr (ha.trans (blockMax_dvd fun _ _ _ hf ↦ Int.natCast_dvd.mp (hf.2 i))),
    Int.natCast_dvd.mpr (blockMax_dvd fun _ _ _ hf ↦ Int.natCast_dvd.mp (hf.2.2 i))⟩

/-- 局部充要条件。右边的平方候选保留已知因子 T，尚未限制它的大小或要求 t ∣ G。 -/
theorem local_square_iff (hs : 0 < S) :
    (zeroSide S G P).lcm (unitSide S T R P) = S ↔
      ∃ t a b : ℕ, rootSplit S R (t ^ 2) a b ∧ a ∣ G ^ 2 ∧ T ∣ t ∧
        ∀ i, (S : ℤ) ∣ (P i).eval (↑(t ^ 2 : ℕ) : ℤ) := by
  constructor
  · intro he
    obtain ⟨t,a,b,hx,ha,_,ht,hp⟩ := local_square_of_cover hs he
    exact ⟨t,a,b,hx,ha,ht,hp⟩
  rintro ⟨t,a,b,hx,ha,ht,hp⟩
  have hb := hx.2.2.2.2.of_dvd_right (ht.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  have h₀ : a ∣ zeroSide S G P := dvd_blockMax hs hx.1 hx.2.1
    ⟨ha,fun i ↦ ((hx.eval_iff _).mp (hp i)).1⟩
  have h₁ : b ∣ unitSide S T R P := by
    refine dvd_blockMax hs ((mul_comm _ _).trans hx.1) hx.2.1.symm
      ⟨hx.coprime_root.mul_right hb,⟨t,?_⟩,fun i ↦ ((hx.eval_iff _).mp (hp i)).2⟩
    simpa only [Nat.cast_pow] using hx.2.2.2.1
  exact (hx.cover hs h₀ h₁ (blockMax_dvd fun _ h _ _ ↦ h) (blockMax_dvd fun _ h _ _ ↦ h)).1

end Erdos677.Ray
