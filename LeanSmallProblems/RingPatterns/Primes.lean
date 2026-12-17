module
public import LeanSmallProblems.RingPatterns.Cases
import Mathlib.Tactic.FinCases

/-! §5 末尾：奇素数平方阶的两个环。 -/
@[expose] public section
namespace RingPatterns
variable {p : ℕ} [hp : Fact p.Prime]

private theorem four_mul {T : Type} [CommRing T] {a : T} (d : ZD a)
    (h : ∀ i j : ℕ, i < 4 → j < 4 → a * i = a * j → i = j) :
    LargeImage T := by
  have ne (i j : ℕ) (hi : i < 4) (hj : j < 4) (e : i ≠ j) : a * i ≠ a * j :=
    mt (h i j hi hj) e
  refine ⟨a, (↑(1 : ℕ) : T), (↑(2 : ℕ) : T), (↑(3 : ℕ) : T), d, ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using ne 1 0 (by decide) (by decide) (by decide)
  · simpa using ne 2 0 (by decide) (by decide) (by decide)
  · simpa using ne 3 0 (by decide) (by decide) (by decide)
  all_goals apply ne <;> decide

theorem large_Rp (h : 5 ≤ p) : LargeImage (Rp p) := by
  have hn : (p : Rp p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun e => (not_lt_of_ge (Nat.le_of_dvd hp.out.pos e)) (by
      rw [pow_two]; exact lt_mul_self hp.out.one_lt)
  have d : ZD (p : Rp p) :=
    ⟨p,hn,by rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]⟩
  apply four_mul d
  intro i j hi hj e
  have bound (k : ℕ) (hk : k < 4) : p*k < p^2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.out.pos
  rw [← Nat.cast_mul, ← Nat.cast_mul] at e
  have u := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (bound i hi), ZMod.val_natCast_of_lt (bound j hj)] at u
  exact Nat.eq_of_mul_eq_mul_left hp.out.pos u

theorem large_Sp (h : 5 ≤ p) : LargeImage (Sp p) := by
  have d : ZD ((1,0) : Sp p) := ⟨(0,1),by simp,by simp⟩
  apply four_mul d
  intro i j hi hj e
  have u : (i : ZMod p) = (j : ZMod p) := by simpa using congrArg Prod.fst e
  have v := congrArg ZMod.val u
  rwa [ZMod.val_natCast_of_lt (by omega : i < p),
    ZMod.val_natCast_of_lt (by omega : j < p)] at v

theorem prime_flags (h : p ≠ 2) :
    Describes (Rp p) (cases5 (if p = 3 then 2 else 4)) ∧
    Describes (Sp p) (cases5 (if p = 3 then 0 else 1)) := by
  by_cases e : p = 3
  · subst p
    have r : Nine (Rp 3) := ⟨Fintype.equivOfCardEq (by simp [Rp,ZMod.card])⟩
    have s : Nine (Sp 3) := ⟨Fintype.equivOfCardEq (by simp [Sp,ZMod.card])⟩
    have u := (nine_iff (regular_Rp h)).mp r
    have v := (nine_iff (regular_Sp h)).mp s
    constructor <;> constructor <;>
      simp [cases5, u, v, mt image_ann u, mt image_ann v, square_Rp,
        no_square_Sp, no_product_Rp, product_Sp]
  · have k : 5 ≤ p := by
      have := hp.out.two_le
      have := hp.out.odd_of_ne_two h
      obtain ⟨m,hm⟩ := this
      omega
    constructor <;> constructor <;>
      simp [e, cases5, large_Rp k, large_Sp k, image_ann (large_Rp k), image_ann (large_Sp k),
        square_Rp, no_square_Sp, no_product_Rp, product_Sp]

open Cert

theorem prime_only_Rp (h : p ≠ 2) (q : Pattern 5) :
    Occurs (Rp p) q ∧ ¬ Occurs (Sp p) q ↔ Equivalent q testA := by
  obtain ⟨r,s⟩ := prime_flags h
  constructor
  · rintro ⟨a,b⟩
    rcases theorem4 q with all | ⟨i,g⟩
    · exact (b (all _ (regular_Sp h))).elim
    have u := g.occurs.mp a
    have v := mt g.occurs.mpr b
    fin_cases i
    · exact g
    · exact (no_product_Rp (lemma2_B₁.mp u)).elim
    · exact (no_product_Rp (lemma2_B₂.mp u)).elim
    · exact (v (criterion_U.mpr (s.ann.mpr (by
        have t := r.ann.mp (criterion_U.mp u)
        split at t <;> simp_all [cases5])))).elim
    · exact (v (criterion_V.mpr (s.image.mpr (by
        have t := r.image.mp (criterion_V.mp u)
        split at t <;> simp_all [cases5])))).elim
  · intro g
    exact ⟨g.occurs.mpr (lemma2_A.mpr square_Rp),mt g.occurs.mp (mt lemma2_A.mp no_square_Sp)⟩

theorem prime_only_Sp (h : p ≠ 2) (q : Pattern 5) :
    Occurs (Sp p) q ∧ ¬ Occurs (Rp p) q ↔ Equivalent q testB₁ ∨ Equivalent q testB₂ := by
  obtain ⟨r,s⟩ := prime_flags h
  constructor
  · rintro ⟨a,b⟩
    rcases theorem4 q with all | ⟨i,g⟩
    · exact (b (all _ (regular_Rp h))).elim
    have u := g.occurs.mp a
    have v := mt g.occurs.mpr b
    fin_cases i
    · exact (no_square_Sp (lemma2_A.mp u)).elim
    · exact .inl g
    · exact .inr g
    · exact (v (criterion_U.mpr (r.ann.mpr (by
        have t := s.ann.mp (criterion_U.mp u)
        split at t <;> simp_all [cases5])))).elim
    · exact (v (criterion_V.mpr (r.image.mpr (by
        have t := s.image.mp (criterion_V.mp u)
        split at t <;> simp_all [cases5])))).elim
  · rintro (g | g)
    · exact ⟨g.occurs.mpr (lemma2_B₁.mpr product_Sp),
        mt g.occurs.mp (mt lemma2_B₁.mp no_product_Rp)⟩
    · exact ⟨g.occurs.mpr (lemma2_B₂.mpr product_Sp),
        mt g.occurs.mp (mt lemma2_B₂.mp no_product_Rp)⟩

end RingPatterns
