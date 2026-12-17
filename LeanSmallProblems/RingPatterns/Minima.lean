module
public import LeanSmallProblems.RingPatterns.Coverage

/-! 用五格分类推出引理 3，再用两个代数判据证明定理 1。 -/
@[expose] public section
namespace RingPatterns
open Cert

variable {n : ℕ} {T : Type} [CommRing T]

-- 原标签变为偶数，补入的格子用各自的奇数标签。
private def pad (f : Fin n → ℕ) (i : Fin 5) : ℕ :=
  if h : i.val < n then 2 * f ⟨i.val,h⟩ else 2 * i.val + 1

private def extend (p : Pattern n) : Pattern 5 where
  row := pad p.row
  col := pad p.col
  sym := pad p.sym
  distinct := by
    intro i j r c
    unfold pad at r c
    split at r <;> rename_i hi <;> split at r <;> rename_i hj
    · simp only [hi, hj, ↓reduceDIte] at c
      have e := p.distinct ⟨i.val,hi⟩ ⟨j.val,hj⟩ (by omega) (by omega)
      exact Fin.ext (congrArg (Fin.val (n := n)) e)
    all_goals omega

private theorem isolated (f : Fin n → ℕ) (hn : n ≤ 4) (j : Fin 5)
    (h : pad f 4 = pad f j) : j = 4 := by
  unfold pad at h
  split at h <;> split at h <;> omega

-- 五种例外都没有孤立边。
private theorem touches : ∀ k i : Fin 5, ∃ j, j ≠ i ∧
    ((exceptional k).row i = (exceptional k).row j ∨
     (exceptional k).col i = (exceptional k).col j) := by decide +kernel

theorem lemma3 (h : RegularPair T) (p : Pattern n) (hn : n ≤ 4) : Occurs T p := by
  rcases theorem4 (extend p) with all | ⟨k,e,s,rc⟩
  · obtain ⟨x,y,r,c,v⟩ := all T h
    let f : Fin n → Fin 5 := Fin.castLE (by omega)
    have down {a : Fin n → ℕ} {b : Fin 5 → T} (hb : Same (pad a) b) :
        Same a (b ∘ f) := by
      intro i j
      simpa [pad, f] using hb (f i) (f j)
    exact ⟨x ∘ f,y ∘ f,down r,down c,down v⟩
  · obtain ⟨j,ne,hj⟩ := touches k (e 4)
    obtain ⟨i,rfl⟩ := e.surjective j
    exfalso
    apply ne
    apply congrArg e
    rcases rc with ⟨r,c⟩ | ⟨r,c⟩ <;> rcases hj with hr | hc
    · exact isolated _ hn i ((r 4 i).mpr hr)
    · exact isolated _ hn i ((c 4 i).mpr hc)
    · exact isolated _ hn i ((c 4 i).mpr hr)
    · exact isolated _ hn i ((r 4 i).mpr hc)

theorem least_five {U : Type} [CommRing U] (h : RegularPair U)
    {q : Pattern 5} (a : Occurs T q) (b : ¬ Occurs U q) : IsLeast (sizes T U) 5 := by
  refine ⟨⟨q,a,b⟩, ?_⟩
  rintro k ⟨p, _, g⟩
  by_contra hlt
  exact g (lemma3 h p (by omega))

abbrev Rp (p : ℕ) := ZMod (p^2)
abbrev Sp (p : ℕ) := ZMod p × ZMod p

variable {p : ℕ} [hp : Fact p.Prime]

theorem square_Rp : SquareZero (Rp p) := by
  have h := hp.out
  refine ⟨p, ?_, ?_⟩
  · rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun e => (not_lt_of_ge (Nat.le_of_dvd h.pos e)) (by
      rw [pow_two]; exact lt_mul_self h.one_lt)
  · rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, pow_two]

theorem no_product_Rp : ¬ ZProduct (Rp p) := by
  have div (a : Rp p) (h : ZD a) : p ∣ a.val := by
    obtain ⟨b,hb,e⟩ := h
    by_contra nd
    have u : IsUnit a := by
      simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (d := 2) (by decide)).mpr nd
    exact hb (u.mul_right_eq_zero.mp e)
  rintro ⟨a,c,ha,hc,ne⟩
  apply ne
  have h : p^2 ∣ a.val * c.val :=
    dvd_trans (dvd_of_eq (pow_two p)) (Nat.mul_dvd_mul (div a ha) (div c hc))
  simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr h

theorem product_Sp : ZProduct (Sp p) := by
  refine ⟨(1,0),(1,0),⟨(0,1),by simp,by simp⟩,⟨(0,1),by simp,by simp⟩,by simp⟩

theorem no_square_Sp : ¬ SquareZero (Sp p) := by
  rintro ⟨⟨a,b⟩,ne,e⟩
  apply ne
  have u : a*a = 0 := congrArg Prod.fst e
  have v : b*b = 0 := congrArg Prod.snd e
  simp_all

theorem regular_Rp (h : p ≠ 2) : RegularPair (Rp p) := by
  obtain ⟨a,ha,e⟩ := square_Rp (p := p)
  refine ⟨fun x hx => ?_,a,a,ha,ha,e⟩
  have u : IsUnit (2 : Rp p) := by
    have nd : ¬ p ∣ 2 := fun d => by
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      have := hp.out.two_le
      omega
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp.out (d := 2) (by decide)).mpr nd
  exact u.mul_right_eq_zero.mp hx

theorem regular_Sp (h : p ≠ 2) : RegularPair (Sp p) := by
  refine ⟨?_,(1,0),(0,1),by simp,by simp,by simp⟩
  have u : (2 : ZMod p) ≠ 0 := by
    have nd : ¬ p ∣ 2 := fun d => by
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      have := hp.out.two_le
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp nd
  rintro ⟨a,b⟩ e
  have x : (2 : ZMod p) * a = 0 := congrArg Prod.fst e
  have y : (2 : ZMod p) * b = 0 := congrArg Prod.snd e
  simp_all

theorem theorem_1_odd (h : p ≠ 2) :
    IsLeast (sizes (Rp p) (Sp p)) 5 ∧ IsLeast (sizes (Sp p) (Rp p)) 5 :=
  ⟨least_five (regular_Sp h) (lemma2_A.mpr square_Rp) (mt lemma2_A.mp no_square_Sp),
   least_five (regular_Rp h) (lemma2_B₁.mpr product_Sp) (mt lemma2_B₁.mp no_product_Rp)⟩

theorem theorem_1 :
    IsLeast (sizes (Rp p) (Sp p)) (if p = 2 then 4 else 5) ∧
    IsLeast (sizes (Sp p) (Rp p)) (if p = 2 then 4 else 5) := by
  by_cases h : p = 2
  · subst p
    exact theorem_1_p_two
  · simpa [h] using theorem_1_odd h

end RingPatterns
