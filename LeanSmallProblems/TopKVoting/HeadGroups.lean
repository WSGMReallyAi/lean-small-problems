module

public import LeanSmallProblems.TopKVoting.ReportFraction
public import LeanSmallProblems.TopKVoting.Farthest

/-! # One special name per ballot and a balanced ordinary suffix -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.HeadGroups
open Blocks Ballots Paper Biased Mixed Polar TwoOmissions

variable {h v k : ℕ} [NeZero v]

def vote (hk : k ≤ v) (i : Fin h × Fin v) : Report (k+1) (h + v) where
  toFun := Fin.cases (left i.1) (fun j => right (cyclic hk i.2 j))
  inj' := by
    intro a b he
    cases a using Fin.cases <;> cases b using Fin.cases
    · rfl
    · simp [left,right,Fin.ext_iff] at he; omega
    · simp [left,right,Fin.ext_iff] at he; omega
    · simp only [Fin.cases_succ] at he
      apply congrArg Fin.succ
      apply (cyclic hk i.2).injective
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

lemma noEarlier (hk : k ≤ v) (i : Fin h × Fin v) (a : Fin (h + v)) :
    ¬ Above (vote hk i) a (left i.1) := by
  rintro ⟨j,_,hj⟩
  have he : vote hk i 0 = left i.1 := rfl
  obtain ⟨l,hl,hjl⟩ := hj.resolve_right (not_not.mpr ⟨0,he⟩)
  have := (vote hk i).injective (hl.trans he.symm)
  subst l
  exact (Nat.not_lt_zero j.val hjl)

lemma only (hk : k ≤ v) (i : Fin h × Fin v) (a : Fin h) (ha : a ≠ i.1) :
    ¬ ∃ j, vote hk i j = left a := by
  rintro ⟨j,hj⟩
  cases j using Fin.cases
  · exact ha (Fin.ext (show a.val = i.1.val from congrArg (@Fin.val (h + v)) hj.symm))
  · simp [vote,Fin.ext_iff,right,left] at hj; omega

lemma head (hk : k ≤ v) (i : Fin h × Fin v) (a : Fin h) :
    (if a = i.1 then 0 else (h:ℝ)-1) ≤ ∑ o : Fin h, g (vote hk i) o (left a) := by
  split
  · exact sum_nonneg fun o _ => zero _ _ _
  next ha =>
    have h1 (o : Fin h) : 1 - (if a = o then (1:ℝ) else 0) ≤ g (vote hk i) o (left a) := by
      split
      · simpa using (zero (vote hk i) o (left a))
      next hn =>
        rw [one _ _ _ (fun he => hn (Fin.ext (congrArg (@Fin.val (h + v)) he))) (by
          rintro ⟨j,hj,_⟩; exact only hk i a ha ⟨j,hj⟩)]
        norm_num
    simpa [sum_sub_distrib] using sum_le_sum (s := univ) (fun o _ => h1 o)

lemma ordinary (hk : k ≤ v) (i : Fin h × Fin v) (a : Fin v) :
    (h:ℝ) - ((h:ℝ)-1)*hit (ballot hk) a i.2 ≤
      ∑ o : Fin h, g (vote hk i) o (right a) := by
  have ha (o : Fin h) : (right a : Fin (h + v)) ≠ left o := by
    simp [right,left,Fin.ext_iff]; omega
  unfold hit
  split
  · have he := single_le_sum (f := fun o => g (vote hk i) o (right a))
      (fun _ _ => zero _ _ _) (mem_univ i.1)
    rw [one _ _ _ (ha _) (noEarlier hk i _)] at he
    linarith
  next hn =>
    have hg (o : Fin h) : g (vote hk i) o (right a) = 1 := by
      apply one _ _ _ (ha _)
      rintro ⟨j,hj,_⟩
      cases j using Fin.cases with
      | zero => exact ha i.1 hj.symm
      | succ j =>
        apply hn
        apply mem_map.mpr
        refine ⟨j,mem_univ _,?_⟩
        simp only [vote,Function.Embedding.coeFn_mk,Fin.cases_succ] at hj
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hj))
    simp [hg]

lemma total_gain (hk : k ≤ v) (a : Fin (h + v))
    (cond : ((h : ℝ) - 1) * k * h ≤ (2 * h - 1 : ℝ) * v) :
    ((h:ℝ)-1)^2*v ≤
      ∑ o : Fin h, ∑ i : Fin h × Fin v, g (vote hk i) o a := by
  rw [sum_comm,Fintype.sum_prod_type]
  by_cases hh : a.val < h
  · let j : Fin h := ⟨a.val,hh⟩
    have hja : a = (left j : Fin (h + v)) := Fin.ext rfl
    rw [hja]
    apply le_trans _ (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun l _ => head hk (i,l) j)
    simp_rw [show ∀ i, (if j = i then 0 else (h:ℝ)-1) = ((h:ℝ)-1) - (if j = i then (h:ℝ)-1 else 0)
      from fun i => by split <;> ring]
    simp [sum_sub_distrib]
    linarith
  · let j : Fin v := ⟨a.val-h,by omega⟩
    have hja : a = (right j : Fin (h + v)) := by simp [right,j,Fin.ext_iff]; omega
    rw [hja]
    apply le_trans _ (sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun l _ => ordinary hk (i,l) j)
    have he := balanced hk j
    unfold TopKVoting.votes at he
    simp only [sum_sub_distrib,← mul_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith

lemma total_base (hk : k ≤ v) (o : Fin h) :
    (∑ i : Fin h × Fin v, base (vote hk i) (fun a => a = left o)) ≤ ((h:ℝ)-1)*v := by
  have he (i : Fin h × Fin v) : base (vote hk i) (fun a => a = left o) ≤
      1 - if i.1 = o then 1 else 0 := by
    unfold base
    split
    next hh =>
      obtain ⟨a,b,hab,_,rfl⟩ := hh
      rw [ite_eq_right (show i.1 ≠ o from fun e => noEarlier hk i a (by rwa [e]))]
      norm_num
    · split <;> norm_num
  rw [Fintype.sum_prod_type]
  apply le_trans (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ)
    fun l _ => he (i,l))
  rw [sum_comm]
  simp [sum_sub_distrib]
  linarith

theorem necessary (hh : 2 ≤ h) (hk : k ≤ v)
    (cond : ((h : ℝ) - 1) * k * h ≤ (2 * h - 1 : ℝ) * v)
    {D : ℝ} (hd : 1 ≤ D)
    (hsafe : solves (vote (h := h) hk) (fun _ => 1) D) :
    3 - 2/(h:ℝ) ≤ D := by
  obtain ⟨p,hp,hs,ht⟩ := (tests _ _ (fun _ => zero_le_one) hd).mp hsafe
  let L := (D-1)/2
  have hL : 0 ≤ L := by unfold L; linarith
  have he (o : Fin h) :
      ∑ a, p a * ∑ i : Fin h × Fin v, g (vote hk i) o a ≤ L * (((h:ℝ)-1)*v) := by
    let S (a : Fin (h + v)) := a = left o
    have hx (a) : 0 ≤ binary S a := by unfold binary; split <;> norm_num
    have hz : binary S (left o) = 0 := by simp [binary,S]
    have ha := ht (⟨binary S,hx,left o,hz⟩ : Attack (h + v))
    simp only [test,suffix_binary,inversion_binary,one_mul,sum_sub_distrib,mul_sub,
      ← mul_sum,← sum_mul,hs] at ha
    apply le_trans _ (mul_le_mul_of_nonneg_left (total_base hk o) hL)
    simpa only [g,L,S,one_mul] using sub_nonpos.mp ha
  have ht' := sum_le_sum (s := univ) fun o _ => he o
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht'
  simp_rw [← mul_sum] at ht'
  have hu := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (total_gain hk a cond) (hp a)
  rw [← sum_mul,hs,one_mul] at hu
  have hn : 1 < (h:ℝ) := by exact_mod_cast hh
  have hl := le_of_mul_le_mul_right (show
    ((h:ℝ)-1)*(((h:ℝ)-1)*v) ≤ (h*L)*(((h:ℝ)-1)*v) by
      linarith only [hu.trans ht']) (mul_pos (sub_pos.mpr hn)
      (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne v)) : 0 < ((h:ℝ)-1)*v)
  unfold L at hl
  rw [sub_le_comm,le_div_iff₀ (by linarith : 0 < (h:ℝ))]
  linarith

theorem finite (hh : 2 ≤ h) (hk : k ≤ v)
    (cond : ((h : ℝ) - 1) * k * h ≤ (2 * h - 1 : ℝ) * v) :
    3 - 2/(h:ℝ) ≤ optimal (k+1) (h + v) := by
  obtain ⟨hd,hg⟩ := (attained (Nat.succ_pos k) (show k+1 ≤ h+v by omega)).1
  exact necessary hh hk cond hd ((weighted_iff hd).mpr hg _ _ _ (fun _ => zero_le_one))

/-- The upper direction on this profile is random dictatorship. -/
theorem sufficient (hh : 2 ≤ h) (hk : k ≤ v) :
    solves (vote (h := h) hk) (fun _ => 1) (3 - 2/(h:ℝ)) := by
  have hn : 1 < (h:ℝ) := by exact_mod_cast hh
  have hn' : 0 < (h:ℝ) := by linarith
  let L := (3 - 2/(h:ℝ)-1)/2
  have hd : 1 ≤ 3 - 2/(h:ℝ) := by
    rw [le_sub_comm,div_le_iff₀ hn']
    linarith
  have hL : 0 ≤ L := by unfold L;linarith
  let q (_ : Fin h) := 1/(h:ℝ)
  have hq : q ∈ Decision.simplex (Fin h) := by
    refine ⟨fun _ => by unfold q; positivity,?_⟩
    simp [q,hn'.ne']
  let f : Fin h → Fin (h + v) := left
  have hp := Farthest.push_mem f hq
  apply (tests _ _ (fun _ => zero_le_one) hd).mpr
  refine ⟨_,hp.1,hp.2,?_⟩
  intro x
  rw [Farthest.avg f q]
  let X := ∑ a : Fin h, x.val (f a)
  have bound (i : Fin h × Fin v) :
      (∑ a, suffix (vote hk i) x.val (f a)) ≤ X - x.val (f i.1) := by
    have he := sum_le_sum (s := univ) (fun a _ => show suffix (vote hk i) x.val (f a) ≤
      x.val (f a) - (if a = i.1 then x.val (f a) else 0) from by
        split
        next ha =>
          subst a
          rw [sub_self]
          obtain ⟨o,ho⟩ := x.property.2
          apply le_trans _ ho.le
          apply suffix_le
          by_cases he : f i.1 = o
          · exact Or.inl he
          exact Or.inr (first_above (r := vote hk) (i := i) (c := o)
            (Nat.succ_pos k) (by simpa [first,vote,f] using he))
        · rw [sub_zero]; exact suffix_le (Or.inl rfl))
    simpa only [X,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true] using he
  have per (i : Fin h × Fin v) : (∑ a, test (3-2/(h:ℝ)) x (vote hk i) (f a)) ≤
      X - (h:ℝ)*x.val (f i.1) := by
    have hi : x.val (f i.1) ≤ inversion (vote hk i) x.val := by
      obtain ⟨o,ho⟩ := x.property.2
      by_cases he : f i.1 = o
      · rw [he,ho]; exact le_max_left _ _
      simpa [ho] using inversion_ge (x := x.val) (b := vote hk i)
        (u := f i.1) (v := o) (first_above (r := vote hk) (i := i) (c := o)
            (Nat.succ_pos k) (by simpa [first,vote,f] using he))
    have hm := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hn.le)
    have hq' : (h:ℝ)*L = h-1 := by unfold L; field_simp;ring
    simp only [test,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (∑ a, suffix (vote hk i) x.val (f a)) - (h:ℝ)*(L*_) ≤ _
    rw [← mul_assoc,hq']
    linarith [bound i]
  simp only [q,one_mul,← mul_sum]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  rw [sum_comm]
  apply le_trans (sum_le_sum fun i _ => per i)
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,X]
  exact le_of_eq (by ring)

/-- h³ names, 2h² reported. -/
theorem cube (hh : 3 ≤ h) {y : ℝ} (hy : y ≤ 2 / (h : ℝ)) :
    3 - 2/(h:ℝ) ≤ ReportFraction.F (1-y) := by
  let k := 2*h^2-1
  let v := h^3-h
  have hh' : 3 ≤ (h:ℝ) := by exact_mod_cast hh
  have hsq : 0 < h^2 := by positivity
  have hb : h+2*h^2 ≤ h^3 := by
    nlinarith [Nat.mul_le_mul_right (h^2) hh]
  have hk : k+1 = 2*h^2 := by unfold k; omega
  have hv : h+v = h^3 := by unfold v; omega
  have hv' : k ≤ v := by omega
  let : NeZero v := ⟨by omega⟩
  have he : ((h : ℝ) - 1) * k * h ≤ (2 * h - 1 : ℝ) * v := by
    have ha : (k:ℝ)+1 = 2*(h:ℝ)^2 := by exact_mod_cast hk
    have hb' : (h:ℝ)+v = (h:ℝ)^3 := by exact_mod_cast hv
    rw [show (k:ℝ) = 2*(h:ℝ)^2-1 by linarith,
      show (v:ℝ) = (h:ℝ)^3-h by linarith]
    nlinarith
  have hj : y ≤ ((k+1:ℕ):ℝ)/(h+v:ℕ) := by
    rw [hk,hv]
    push_cast
    apply hy.trans
    have hn : 0 < (h:ℝ) := by linarith
    exact le_of_eq (by field_simp)
  apply (finite (by omega : 2 ≤ h) hv' he).trans
  unfold ReportFraction.F
  rw [sub_sub_cancel]
  exact le_csSup (ReportFraction.bounded y) ⟨k+1,h+v,inferInstance,by omega,by omega,hj,rfl⟩

theorem sparse {y : ℝ} (hy : 0 < y) (hy' : y ≤ 2 / 3) :
    3 - ReportFraction.F (1-y) ≤ 2*y/(2-y) := by
  let m := ⌊2/y⌋₊
  have h3 : 3 ≤ m := Nat.le_floor (by norm_num; rw [le_div_iff₀ hy]; linarith)
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h1 : (m:ℝ) ≤ 2/y := Nat.floor_le (by positivity)
  have h2 : 2/y < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hc := cube h3 ((le_div_iff₀ hm).mpr (by linarith [(le_div_iff₀ hy).mp h1]) :
    y ≤ 2/(m:ℝ))
  have hd : 2/(m:ℝ) ≤ 2*y/(2-y) := by
    rw [div_le_div_iff₀ hm (by linarith)]
    linarith [(div_lt_iff₀ hy).mp h2]
  linarith

end TopKVoting.HeadGroups
