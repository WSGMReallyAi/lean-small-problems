module

public import LeanSmallProblems.Erdos677.RaySplit

/-!
# 同一模数上的任意多项式族

只需要两个固定整数。它们只接收完整素数幂，单位一侧还要通过平方检验。
-/

@[expose] public section
namespace Erdos677.Ray
open Finset

variable {ι : Type*} {S a b x y G t T U : ℕ} {R : ℤ} {P : ι → Polynomial ℤ}

/-- 只允许整块取用 S 的素数幂。F 可以含任意多个条件。 -/
noncomputable def blockMax (S : ℕ) (F : ℕ → Prop) : ℕ := by
  classical
  exact (S.divisors.filter fun d ↦ d.Coprime (S / d) ∧ F d).lcm id

theorem blockMax_dvd {F : ℕ → Prop} {z : ℕ}
    (h : ∀ d, d ∣ S → d.Coprime (S / d) → F d → d ∣ z) : blockMax S F ∣ z := by
  classical
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hm,hc,hf⟩ := mem_filter.mp hd
  exact h d (Nat.mem_divisors.mp hm).1 hc hf

theorem dvd_blockMax {F : ℕ → Prop} (hs : 0 < S) (ha : a * b = S) (hc : a.Coprime b)
    (hf : F a) : a ∣ blockMax S F := by
  classical
  have h₁ := (dvd_mul_right a b).trans ha.dvd
  have h₂ := Nat.div_eq_of_eq_mul_left (Nat.pos_of_dvd_of_pos h₁ hs) (ha.symm.trans (mul_comm _ _))
  apply Finset.dvd_lcm (f := id)
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h₁,hs.ne'⟩, h₂.symm ▸ hc, hf⟩

/-- 周期、窗口等条件只要已写成共同模数下的整系数多项式，即可在这里同时处理。 -/
noncomputable def zeroSide (S G : ℕ) (P : ι → Polynomial ℤ) : ℕ :=
  blockMax S fun d ↦ d ∣ G ^ 2 ∧ ∀ i, (d : ℤ) ∣ (P i).eval 0

/-- T 是 t 的任意已知因子。单位分支需要与之互素。 -/
noncomputable def unitSide (S T : ℕ) (R : ℤ) (P : ι → Polynomial ℤ) : ℕ :=
  blockMax S fun d ↦ d.Coprime (R.natAbs * T) ∧ (∃ u : ℕ, (d : ℤ) ∣ (u : ℤ) ^ 2 - R) ∧
    ∀ i, (d : ℤ) ∣ (P i).eval R

theorem rootSplit.eval_iff (h : rootSplit S R x a b) (F : Polynomial ℤ) :
    (S : ℤ) ∣ F.eval (x : ℤ) ↔ (a : ℤ) ∣ F.eval 0 ∧ (b : ℤ) ∣ F.eval R := by
  have ha : (a : ℤ) ∣ (x : ℤ) - 0 := by
    rw [sub_zero]
    exact Int.natCast_dvd_natCast.mpr h.2.2.1
  have h₁ := (Int.modEq_iff_dvd.mpr (ha.trans (Polynomial.sub_dvd_eval_sub _ _ F))).dvd_iff
  have h₂ := (Int.modEq_iff_dvd.mpr
    (h.2.2.2.1.trans (Polynomial.sub_dvd_eval_sub _ _ F))).dvd_iff
  rw [h₁, h₂, ← h.1, Nat.cast_mul]
  exact ⟨fun hd ↦ ⟨(dvd_mul_right _ _).trans hd,(dvd_mul_left _ _).trans hd⟩,
    fun ⟨h₃,h₄⟩ ↦ h.2.1.isCoprime.mul_dvd h₃ h₄⟩

/-- 无有限性假设。对给定平方候选，两个整除条件保留整族模 S 检验的全部信息。 -/
theorem rootSplit.family_iff (hs : 0 < S) (h : rootSplit S R (t ^ 2) a b)
    (hg : t ∣ G) (ht : T ∣ t) :
    (∀ i, (S : ℤ) ∣ (P i).eval (↑(t ^ 2 : ℕ) : ℤ)) ↔
      a ∣ zeroSide S G P ∧ b ∣ unitSide S T R P := by
  constructor
  · intro hp
    have hc := h.2.2.2.2.of_dvd_right (ht.trans (dvd_pow_self t (by decide : 2 ≠ 0)))
    refine ⟨dvd_blockMax hs h.1 h.2.1 ⟨h.2.2.1.trans (pow_dvd_pow_of_dvd hg 2),
      fun i ↦ ((h.eval_iff _).mp (hp i)).1⟩,
      dvd_blockMax hs ((mul_comm b a).trans h.1) h.2.1.symm
        ⟨h.coprime_root.mul_right hc, ⟨t, ?_⟩, fun i ↦ ((h.eval_iff _).mp (hp i)).2⟩⟩
    simpa only [Nat.cast_pow] using h.2.2.2.1
  · rintro ⟨ha,hb⟩ i
    apply (h.eval_iff _).mpr
    constructor
    · apply Int.natCast_dvd.mpr
      exact ha.trans (blockMax_dvd fun _ _ _ hf ↦ Int.natCast_dvd.mp (hf.2 i))
    · apply Int.natCast_dvd.mpr
      exact hb.trans (blockMax_dvd fun _ _ _ hf ↦ Int.natCast_dvd.mp (hf.2.2 i))

/-- 整个模数必须被覆盖。两侧各自遗漏的部分强迫相反一侧的同余。 -/
theorem rootSplit.cover {A B : ℕ} (hs : 0 < S) (h : rootSplit S R x a b)
    (ha : a ∣ A) (hb : b ∣ B) (hA : A ∣ S) (hB : B ∣ S) :
    A.lcm B = S ∧ S / B ∣ x ∧ (↑(S / A : ℕ) : ℤ) ∣ (x : ℤ) - R := by
  have h₁ : S / b = a := Nat.div_eq_of_eq_mul_left
    (Nat.pos_of_dvd_of_pos (hb.trans hB) hs) h.1.symm
  have h₂ : S / a = b := Nat.div_eq_of_eq_mul_left
    (Nat.pos_of_dvd_of_pos (ha.trans hA) hs) (h.1.symm.trans (mul_comm _ _))
  refine ⟨Nat.dvd_antisymm (Nat.lcm_dvd hA hB) ?_, ?_, ?_⟩
  · rw [← h.1]
    exact h.2.1.mul_dvd_of_dvd_of_dvd (ha.trans (Nat.dvd_lcm_left _ _))
      (hb.trans (Nat.dvd_lcm_right _ _))
  · exact (Nat.div_dvd_div_left hB hb).trans (h₁.dvd.trans h.2.2.1)
  · exact (Int.natCast_dvd_natCast.mpr
      ((Nat.div_dvd_div_left hA ha).trans h₂.dvd)).trans h.2.2.2.1

/-- 无穷族在一个固定点的失败总有有限见证，每个被排除的约数只需一项。 -/
theorem finite_at (S : ℕ) (P : ι → Polynomial ℤ) (z : ℤ) :
    ∃ I : Finset ι, I.card ≤ S.divisors.card ∧
      ∀ d ∈ S.divisors, (∀ i ∈ I, (d : ℤ) ∣ (P i).eval z) → ∀ i, (d : ℤ) ∣ (P i).eval z := by
  classical
  let D := S.divisors.filter fun (d : ℕ) ↦ ∃ i, ¬ (d : ℤ) ∣ (P i).eval z
  have h (d : D) : ∃ i, ¬ (d.val : ℤ) ∣ (P i).eval z := (mem_filter.mp d.property).2
  choose f hf using h
  refine ⟨D.attach.image f, card_image_le.trans ?_, ?_⟩
  · rw [card_attach]
    exact card_le_card (show D ⊆ S.divisors from fun _ h ↦ (mem_filter.mp h).1)
  · intro d hd hi i
    by_contra hn
    let j : D := ⟨d, mem_filter.mpr ⟨hd,i,hn⟩⟩
    exact hf j (hi (f j) (mem_image_of_mem f (mem_attach _ j)))

/-- 同一个有限子族对所有具有上述分解的 x 有效，包含空指标族。 -/
theorem finite_family (S : ℕ) (R : ℤ) (P : ι → Polynomial ℤ) (hs : 0 < S) :
    ∃ I : Finset ι, I.card ≤ 2 * S.divisors.card ∧
      ∀ x a b, rootSplit S R x a b →
        ((∀ i ∈ I, (S : ℤ) ∣ (P i).eval (x : ℤ)) ↔ ∀ i, (S : ℤ) ∣ (P i).eval (x : ℤ)) := by
  classical
  obtain ⟨I,hI,hi⟩ := finite_at S P 0
  obtain ⟨J,hJ,hj⟩ := finite_at S P R
  refine ⟨I ∪ J, (card_union_le _ _).trans (by omega), ?_⟩
  intro x a b h
  refine ⟨?_, fun h i _ ↦ h i⟩
  intro hp i
  apply (h.eval_iff _).mpr
  exact ⟨hi a (Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans h.1.dvd,hs.ne'⟩)
    (fun j hj ↦ ((h.eval_iff _).mp (hp j (mem_union_left _ hj))).1) i,
    hj b (Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans h.1.dvd,hs.ne'⟩)
    (fun j hj ↦ ((h.eval_iff _).mp (hp j (mem_union_right _ hj))).2) i⟩

end Erdos677.Ray
