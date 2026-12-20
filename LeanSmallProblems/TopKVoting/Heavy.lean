module

public import LeanSmallProblems.TopKVoting.Blocks

/-! # A positive atom in the distribution of single-core attacks -/

@[expose] public section
noncomputable section
open Finset
open scoped ENNReal
namespace TopKVoting.Heavy
open Blocks Ballots Paper Biased Mixed Polar

variable {h k v : ℕ} [NeZero v]

def atom (h : ℕ) : Fin (h + 1) := Fin.last h

def light (o : Fin h) : Fin (h + 1) := o.castSucc

/-- Reverse just the first h places, leaving the atom at position h. -/
def extra (hk : k ≤ v) (rev : Bool) : Report k (h + 1 + v) where
  toFun i := ⟨if rev ∧ i.val < h then h - 1 - i.val else i.val,by split <;> omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    simp only [Fin.mk.injEq] at he
    split_ifs at he <;> grind

omit [NeZero v] in
lemma extra_order (hh : h + 1 ≤ k) (hk : k ≤ v) (r : Bool) (o : Fin h)
    (a : Fin (h + 1 + v)) (ha : Above (extra hk r) a (left (light o))) :
    a.val < h ∧ (if r then o.val < a.val else a.val < o.val) := by
  have he : ∃ j : Fin k, extra (h := h) hk r j = left (light o) := by
    refine ⟨⟨if r then h - 1 - o.val else o.val,by split <;> omega⟩,?_⟩
    simp only [extra,Function.Embedding.coeFn_mk,left,light,Fin.val_castSucc,Fin.mk.injEq]
    split_ifs <;> grind
  obtain ⟨i,hi,hj⟩ := ha
  obtain ⟨j,hj,hij⟩ := hj.resolve_right (not_not.mpr he)
  simp only [extra,Function.Embedding.coeFn_mk,Fin.ext_iff,left,light,Fin.val_castSucc] at hi hj
  split_ifs at hi hj ⊢ <;> grind [Fin.lt_def]

omit [NeZero v] in
lemma extra_last (hh : h + 1 ≤ k) (hk : k ≤ v) (r : Bool) (a : Fin (h + 1 + v))
    (ha : Above (extra hk r) a (left (atom h))) : a.val < h := by
  let j : Fin k := ⟨h,hh⟩
  have he : extra (h := h) hk r j = left (atom h) := by
    simp [extra,j,left,atom]
  obtain ⟨i,hi,hj⟩ := ha
  obtain ⟨l,hl,hil⟩ := hj.resolve_right (not_not.mpr ⟨j,he⟩)
  have := (extra (h := h) hk r).injective (hl.trans he.symm)
  simp only [extra,Function.Embedding.coeFn_mk,Fin.ext_iff] at hi
  subst l
  change i.val < h at hil
  split_ifs at hi <;> omega

abbrev Rows (v : ℕ) := (Bool ⊕ Bool) ⊕ Fin v

def profile (hk : k ≤ v) : Rows v → Report k (h + 1 + v) :=
  Sum.elim (Sum.elim (front hk) (extra hk)) (back hk)

def weights (p e r : ℝ) : Rows v → ℝ :=
  Sum.elim (Sum.elim (fun _ => p * v) (fun _ => e * v)) (fun _ => r)

def gainSum (hk : k ≤ v) (p e r : ℝ) (o : Fin (h + 1)) (a : Fin (h + 1 + v)) :=
  ∑ i : Rows v, weights p e r i * g (profile hk i) o a

lemma expand (hk : k ≤ v) (p e r : ℝ) (o : Fin (h + 1)) (a : Fin (h + 1 + v)) :
    gainSum hk p e r o a =
      p * v * (g (front hk true) o a + g (front hk false) o a) +
      e * v * (g (extra hk true) o a + g (extra hk false) o a) +
      r * (∑ i : Fin v, g (back hk i) o a) := by
  simp [gainSum,Fintype.sum_sum_type,profile,weights,mul_add,mul_sum]

lemma outside (hk : k ≤ v) (o : Fin (h + 1)) (a : Fin (h + 1 + v)) (ha : a.val ≤ h)
    (hne : a ≠ left o) : ∑ i : Fin v, g (back hk i) o a = v := by
  have eq (i : Fin v) : g (back hk i) o a = 1 := by
    apply one _ _ _ hne
    rintro ⟨j,hj,_⟩
    simp only [back,Function.Embedding.coeFn_mk,right,Fin.ext_iff] at hj
    omega
  simp [eq]

variable {p e r z : ℝ}

lemma light_score (hh : h + 1 ≤ k) (hk : k ≤ v) (hp : 0 ≤ p) (he : 0 ≤ e)
    (r : ℝ) (o : Fin h) (a : Fin (h + 1 + v)) (ha : a.val ≤ h) (hne : a ≠ left (light o)) :
    (p + e + r) * v + (if a.val = h then e * v else 0) ≤ gainSum hk p e r (light o) a := by
  have hf : 1 ≤ g (front hk true) (light o) a + g (front hk false) (light o) a := by
    by_cases hb : Above (front hk false) a (left (light o))
    · have hn : ¬ Above (front hk true) a (left (light o)) := by
        intro hc
        have h₁ := (order hh hk false (light o) a hb).2
        have h₂ := (order hh hk true (light o) a hc).2
        simp at h₁ h₂
        omega
      rw [one _ _ _ hne hn]
      linarith [zero (front hk false) (light o) a]
    rw [one _ _ _ hne hb]
    linarith [zero (front hk true) (light o) a]
  have hx : 1 + (if a.val = h then (1:ℝ) else 0) ≤
      g (extra hk true) (light o) a + g (extra hk false) (light o) a := by
    split
    · have hn (b) : ¬ Above (extra hk b) a (left (light o)) :=
        fun hb => by have := (extra_order hh hk b o a hb).1; omega
      rw [one _ _ _ hne (hn true),one _ _ _ hne (hn false)]
    by_cases hb : Above (extra hk false) a (left (light o))
    · have hn : ¬ Above (extra hk true) a (left (light o)) := by
        intro hc
        have h₁ := (extra_order hh hk false o a hb).2
        have h₂ := (extra_order hh hk true o a hc).2
        simp at h₁ h₂
        omega
      rw [one _ _ _ hne hn]
      linarith [zero (extra hk false) (light o) a]
    rw [one _ _ _ hne hb]
    linarith [zero (extra hk true) (light o) a]
  rw [expand,outside hk _ a ha hne]
  have h₁ := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ p * v)
  have h₂ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ e * v)
  split_ifs at h₂ ⊢ <;> linarith

lemma atom_score (hh : h + 1 ≤ k) (hk : k ≤ v) (hp : 0 ≤ p) (he : 0 ≤ e)
    (r : ℝ) (a : Fin (h + 1 + v)) (ha : a.val < h) :
    (p + r) * v ≤ gainSum hk p e r (atom h) a := by
  have hn : a ≠ left (atom h) := by simp [Fin.ext_iff,left,atom]; omega
  have hd : ¬ Above (front hk true) a (left (atom h)) := by
    intro hc
    have ht := (order hh hk true (atom h) a hc).2
    simp [atom] at ht
    omega
  rw [expand,outside hk _ a ha.le hn,one _ _ _ hn hd]
  linarith only [mul_nonneg (by positivity : 0 ≤ p * v) (zero (front hk false) (atom h) a),
    mul_nonneg (by positivity : 0 ≤ e * v)
      (add_nonneg (zero (extra hk true) (atom h) a) (zero (extra hk false) (atom h) a))]

lemma ordinary (hh : h + 1 ≤ k) (hk : k ≤ v) (p e : ℝ) (hr : 0 ≤ r)
    (o : Fin (h + 1)) (a : Fin (h + 1 + v)) (ha : h < a.val) :
    (2 * p + 2 * e + r) * v - r * k ≤ gainSum hk p e r o a := by
  have hn : a ≠ left o := by simp [Fin.ext_iff,left]; omega
  have hf (b) : g (front hk b) o a = 1 :=
    one _ _ _ hn fun hb => by have := (order hh hk b o a hb).1; omega
  have hx (b) : g (extra hk b) o a = 1 := by
    apply one _ _ _ hn
    intro hb
    by_cases ho : o.val < h
    · have eq : o = light ⟨o,ho⟩ := rfl
      rw [eq] at hb
      have := (extra_order hh hk b _ a hb).1
      omega
    have eq : o = atom h := by simp [atom,Fin.ext_iff]; omega
    rw [eq] at hb
    have := extra_last hh hk b a hb
    omega
  let w : Fin v := ⟨a.val - (h + 1),by omega⟩
  have he (i : Fin v) : 1 - hit (ballot hk) w i ≤ g (back hk i) o a := by
    unfold hit
    split
    · simpa using zero (back hk i) o a
    next hi =>
      have hg : ¬ Above (back hk i) a (left o) := by
        rintro ⟨j,hj,_⟩
        apply hi
        apply mem_map.mpr
        refine ⟨j,mem_univ _,?_⟩
        simp only [back,Function.Embedding.coeFn_mk,right,Fin.ext_iff] at hj
        apply Fin.ext
        dsimp [w]
        omega
      rw [one _ _ _ hn hg]
      norm_num
  have ht := sum_le_sum (s := univ) fun i _ => he i
  have hc := balanced hk w
  unfold TopKVoting.votes at hc
  simp only [sum_sub_distrib,hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht
  rw [expand,hf true,hf false,hx true,hx false]
  linarith only [mul_le_mul_of_nonneg_left ht hr]

omit [NeZero v] in
lemma pos (hp : 0 ≤ p) (he : 0 ≤ e) (hr : 0 ≤ r) (i : Rows v) :
    0 ≤ weights p e r i := by
  rcases i with (i|i)|i <;> simp [weights,hr,mul_nonneg hp (Nat.cast_nonneg _),
    mul_nonneg he (Nat.cast_nonneg _)]

lemma nonneg (hk : k ≤ v) (hp : 0 ≤ p) (he : 0 ≤ e) (hr : 0 ≤ r)
    (o : Fin (h + 1)) (a : Fin (h + 1 + v)) : 0 ≤ gainSum hk p e r o a :=
  sum_nonneg fun i _ => mul_nonneg (pos hp he hr i) (zero _ _ _)

lemma combine (hh : h + 1 ≤ k) (hk : k ≤ v) (hp : 0 ≤ p) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hs : 2 * p + 2 * e + r = 1)
    {G : ℝ} (hA : G = (1 - z) * (p + 2 * e + r)) (hB : G = z * (p + r) + (1 - z) * (p + e + r))
    (a : Fin (h + 1 + v)) :
    min (h * (G * v) - v) (h * ((v:ℝ) - r * k)) ≤
      h * z * gainSum hk p e r (atom h) a +
        (1 - z)*∑ o : Fin h, gainSum hk p e r (light o) a := by
  have hv := Nat.cast_nonneg (α := ℝ) v
  have hzz := sub_nonneg.mpr hz'
  rcases lt_trichotomy a.val h with hl|hl|hl
  · apply (min_le_left _ _).trans
    let j : Fin h := ⟨a,hl⟩
    have hs' (o : Fin h) : (p + e + r) * v - (if j = o then (p + e + r) * v else 0) ≤
        gainSum hk p e r (light o) a := by
      split
      · rw [sub_self]; exact nonneg hk hp he hr _ _
      next hn =>
        have hn' : a ≠ left (light o) := by simpa [Fin.ext_iff,left,light,j] using hn
        simpa only [ite_eq_right hl.ne,add_zero,sub_zero] using
          light_score hh hk hp he r o a hl.le hn'
    have hu := sum_le_sum (s := univ) fun o _ => hs' o
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq,mem_univ,ite_true] at hu
    have hc : (1 - z) * ((p + e + r) * v) ≤ (v:ℝ) :=
      mul_le_of_le_one_left (by positivity) (by linarith) |>.trans
        (mul_le_of_le_one_left hv (by linarith))
    rw [hB]
    linarith only [mul_le_mul_of_nonneg_left hu hzz,hc,
      mul_le_mul_of_nonneg_left (atom_score hh hk hp he r a hl) (by positivity : 0 ≤ h * z)]
  · apply (min_le_left _ _).trans
    have hs' (o : Fin h) : (p + e + r) * v + e * v ≤ gainSum hk p e r (light o) a := by
      have hn : a ≠ left (light o) := by simp [Fin.ext_iff,left,light]; omega
      simpa only [ite_eq_left hl] using light_score hh hk hp he r o a hl.le hn
    have hu := sum_le_sum (s := univ) fun o _ => hs' o
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    rw [hA]
    linarith only [mul_le_mul_of_nonneg_left hu hzz,hv,
      mul_nonneg (by positivity : 0 ≤ h * z) (nonneg hk hp he hr (atom h) a)]
  · apply (min_le_right _ _).trans
    have ht (o) := ordinary hh hk p e hr o a hl
    simp only [hs,one_mul] at ht
    have hu := sum_le_sum (s := univ) fun o _ => ht (light o)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
    linarith only [mul_le_mul_of_nonneg_left hu hzz,
      mul_le_mul_of_nonneg_left (ht (atom h)) (by positivity : 0 ≤ h * z)]

omit [NeZero v] in
lemma hit_atom (hh : h + 1 ≤ k) (hk : k ≤ v) :
    base (front hk true) (fun a => a = (left (atom h) : Fin (h + 1 + v))) = 0 := by
  unfold base
  split
  next he =>
    obtain ⟨a,b,hb,ha,rfl⟩ := he
    have ht := (order hh hk true (atom h) a hb).2
    simp [atom] at ht
    have := (order hh hk true (atom h) a hb).1
    omega
  rfl

theorem finite (hh : h + 1 ≤ k) (hk : k ≤ v) (hp : 0 ≤ p) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hs : 2 * p + 2 * e + r = 1)
    {G : ℝ} (hA : G = (1 - z) * (p + 2 * e + r)) (hB : G = z * (p + r) + (1 - z) * (p + e + r)) :
    min (h * (G * v) - v) (h * ((v:ℝ) - r * k)) ≤
      h * ((optimal k (h + 1 + v) - 1)/2) * ((1 - z * p) * v) := by
  have hm (i : Rows v) : 0 ≤ weights p e r i := pos hp he hr i
  obtain ⟨hd,hg⟩ := (attained (by omega : 1 ≤ k) (show k ≤ h + 1 + v by omega)).1
  obtain ⟨u,hu,hsu,ht⟩ := (tests (profile (h := h) hk) (weights p e r) hm hd).mp
    ((weighted_iff hd).mpr hg _ _ _ hm)
  let L := (optimal k (h + 1 + v) - 1)/2
  have hL : 0 ≤ L := by unfold L; linarith
  let J (o : Fin (h + 1)) := ∑ i : Rows v, weights p e r i *
    base (profile hk i) (fun a => a = (left o : Fin (h + 1 + v)))
  have he' (o : Fin (h + 1)) : ∑ a, u a * gainSum hk p e r o a ≤ L * J o := by
    let S (a : Fin (h + 1 + v)) := a = left o
    have hx (a) : 0 ≤ binary S a := by unfold binary; split <;> norm_num
    have hz0 : binary S (left o) = 0 := by simp [binary,S]
    have test' := ht (⟨binary S,hx,left o,hz0⟩ : Attack (h + 1 + v))
    simp only [test,suffix_binary,inversion_binary,mul_sub,sum_sub_distrib,
      ← sum_mul,hsu,one_mul] at test'
    apply (sub_nonpos.mp test').trans
    unfold J
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  have hsum : ∑ i : Rows v, weights p e r i = v := by
    simp [weights,Fintype.sum_sum_type]
    linarith [congrArg (fun x : ℝ => x * v) hs]
  have hb (o : Fin (h + 1)) (i : Rows v) : weights p e r i *
      base (profile hk i) (fun a => a = (left o : Fin (h + 1 + v))) ≤ weights p e r i := by
    apply mul_le_of_le_one_right (hm i)
    unfold base
    split <;> norm_num
  let j : Rows v := .inl (.inl true)
  have hja : J (atom h) ≤ (1 - p) * v := by
    have haux (i : Rows v) : weights p e r i *
        base (profile hk i) (fun a => a = (left (atom h) : Fin (h + 1 + v))) ≤
        weights p e r i - (if i = j then p * v else 0) := by
      split
      next hj =>
        rw [hj]
        change p * v * base (front hk true) _ ≤ p * v - p * v
        rw [hit_atom hh hk,mul_zero,sub_self]
      rw [sub_zero]
      exact hb _ _
    have htot := sum_le_sum (s := univ) fun i _ => haux i
    rw [sum_sub_distrib,hsum,sum_ite_eq',ite_eq_left (mem_univ _)] at htot
    unfold J
    linarith only [htot]
  have ha := (he' (atom h)).trans (mul_le_mul_of_nonneg_left hja hL)
  have hlt (o : Fin h) : ∑ a, u a * gainSum hk p e r (light o) a ≤ L * v :=
    (he' (light o)).trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum (s := univ) fun i _ => hb (light o) i).trans_eq hsum) hL)
  have hls := sum_le_sum (s := univ) fun o _ => hlt o
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hls
  simp_rw [← mul_sum] at hls
  have hl := sum_le_sum (s := univ) fun a _ => mul_le_mul_of_nonneg_left
    (combine hh hk hp he hr hz hz' hs hA hB a) (hu a)
  rw [← sum_mul,hsu,one_mul] at hl
  simp only [mul_add,sum_add_distrib,mul_left_comm (u _) (h * z),mul_left_comm (u _) (1 - z),
    ← mul_sum] at hl
  change _ ≤ h * L * _
  linarith only [hl,mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ h * z),
    mul_le_mul_of_nonneg_left hls (sub_nonneg.mpr hz')]

variable {n : ℕ} [NeZero n]

theorem envelope (hk : 1 ≤ k) (hkn : k < n) (hp : 0 ≤ p) (he : 0 ≤ e) (hr : 0 ≤ r)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hs : 2 * p + 2 * e + r = 1)
    {G : ℝ} (hA : G = (1 - z) * (p + 2 * e + r)) (hB : G = z * (p + r) + (1 - z) * (p + e + r))
    (hC : G = 1 - r * ((k : ℝ) / n)) :
    ENNReal.ofReal (1 + 2 * G/(1 - z * p)) ≤ Scale.envelope true k n := by
  by_cases ht : Scale.envelope true k n = ⊤
  · simp [ht]
  let D := (Scale.envelope true k n).toReal
  have hpz : 0 < 1 - z * p := by nlinarith
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  change 1 + 2 * G/(1 - z * p) ≤ D
  rw [← le_sub_iff_add_le',div_le_iff₀ hpz]
  by_contra! h
  have hgap : 0 < G - (D - 1)/2 * (1 - z * p) := by linarith
  obtain ⟨t,hgt⟩ := exists_nat_gt (1/(G - (D - 1)/2 * (1 - z * p)))
  rw [div_lt_iff₀ hgap] at hgt
  let s := (t + 1) * (t + 1)
  have : NeZero s := ⟨by unfold s; positivity⟩
  have h₁ : t + 1 ≤ k * s := le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < t + 1))
    (Nat.le_mul_of_pos_left _ hk)
  have h₂ : k * s + s ≤ n * s := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right s hkn
  let v := n * s - (t + 1)
  have hv : k * s ≤ v := by
    dsimp [v]
    have : t + 1 ≤ s := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have : NeZero v := ⟨by omega⟩
  have h₃ : t + 1 + v = n * s := by dsimp [v]; omega
  have h₄ : (v:ℝ) = n * (s:ℝ) - (t + 1) := by
    have hh : (t:ℝ) + 1 + v = (n:ℝ) * s := by exact_mod_cast h₃
    linarith
  have hv' : (t:ℝ) * (t + 1) ≤ v := by
    rw [h₄]
    have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    have hs' : (s:ℝ) = (t + 1:ℝ) * (t + 1) := by simp [s]
    rw [hs']
    linarith only [mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (t + 1:ℝ) * (t + 1))]
  have hb := finite h₁ hv hp he hr hz hz' hs hA hB
  have hu : optimal (k * s) (t + 1 + v) ≤ D := by
    have hm : Scale.multiple true k n s ≤ Scale.envelope true k n :=
      le_iSup (fun i => Scale.multiple true k n i) _
    rw [Scale.multiple,dite_eq_right (NeZero.ne s)] at hm
    have move {a b : ℕ} [NeZero a] [NeZero b] (e : a = b) :
        optimal (k * s) a = optimal (k * s) b := by subst b; rfl
    exact (move h₃).le.trans ((ENNReal.ofReal_le_iff_le_toReal ht).mp hm)
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hvp : (0:ℝ) < v := Nat.cast_pos.mpr (by omega)
  have hy : (k : ℝ) / n * n = k := div_mul_cancel₀ _ (by positivity)
  have hq : r * ((k : ℝ) / n) ≤ 1 := by
    have : (k : ℝ) / n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkn.le)
    nlinarith
  have hj : (t:ℝ) * (G * v) - v ≤ t * ((v:ℝ) - r * (↑(k * s):ℝ)) := by
    rw [hC,Nat.cast_mul,h₄]
    rw [h₄] at hv'
    linarith only [hv',mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (t:ℝ) * (t + 1)),
      congrArg (fun a : ℝ => (t:ℝ) * r * s * a) hy]
  rw [min_eq_left hj] at hb
  have hh := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show (optimal (k * s) (t + 1 + v) - 1)/2 ≤ (D - 1)/2 by linarith)
      (Nat.cast_nonneg t)) (by positivity))
  linarith only [hh,mul_lt_mul_of_pos_right hgt (by positivity : 0 < (v:ℝ))]

def bound (y z : ℝ) := 1 + 2 * ((1 + y) * (1 - z ^ 2))/(1 + 2 * y - y * z + y * z ^ 2 + z ^ 3)

theorem curve (hk : 1 ≤ k) (hkn : k < n) (y z : ℝ) (hy : y = (k : ℝ) / n)
    (hz : 0 ≤ z) (ha : z ^ 2 + (1 + y) * z ≤ y) :
    ENNReal.ofReal (bound y z) ≤ Scale.envelope true k n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hy0 : 0 < y := hy.symm ▸ div_pos (Nat.cast_pos.mpr hk) hn
  have hz' : z ≤ 1 := by nlinarith
  let d := 1 + 2 * y - z ^ 2
  have hd : 0 < d := by unfold d; nlinarith
  let p := (y - (1 + y) * z - z ^ 2)/d
  let e := ((1 + y) * z)/d
  let r := (1 + z ^ 2)/d
  let G := (1 + y) * (1 - z ^ 2)/d
  have hp : 0 ≤ p := div_nonneg (by linarith) hd.le
  have he : 0 ≤ e := by unfold e; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 2 * p + 2 * e + r = 1 := by unfold p e r; field_simp; unfold d; ring
  have hA : G = (1 - z) * (p + 2 * e + r) := by unfold G p e r; field_simp; ring
  have hB : G = z * (p + r) + (1 - z) * (p + e + r) := by unfold G p e r; field_simp; ring
  have hC : G = 1 - r * ((k : ℝ) / n) := by rw [← hy]; unfold G r; field_simp; unfold d; ring
  have eq : bound y z = 1 + 2 * G/(1 - z * p) := by
    have ht : 0 < 1 + 2 * y - y * z + y * z ^ 2 + z ^ 3 := by
      linarith [mul_le_mul_of_nonneg_left hz' hy0.le,
        mul_nonneg hy0.le (sq_nonneg z),pow_nonneg hz 3]
    have hpz : 0 < 1 - z * p := by nlinarith
    unfold bound
    congr 1
    rw [div_eq_div_iff ht.ne' hpz.ne']
    unfold G p
    field_simp
    unfold d
    ring
  rw [eq]
  exact envelope hk hkn hp he hr hz hz' hs hA hB hC

theorem eighth (hk : 1 ≤ k) (hkn : k < n) :
    ENNReal.ofReal (bound ((k : ℝ) / n) ((k : ℝ) / n/8)) ≤ Scale.envelope true k n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have h₁ : (k : ℝ) / n ≤ 1 := (div_le_one hn).mpr (by exact_mod_cast hkn.le)
  have h₀ : 0 ≤ (k : ℝ) / n := by positivity
  apply curve hk hkn _ _ rfl (by positivity)
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

lemma compare (y : ℝ) (hl : 0 ≤ y) (hh : y ≤ 1) :
    3497/1481 ≤ bound y (y/8) := by
  have ht : 0 < 1 + 2 * y - y * (y/8) + y * (y/8)^2 + (y/8)^3 := by
    nlinarith [pow_nonneg hl 3]
  unfold bound
  rw [← sub_le_iff_le_add',le_div_iff₀ ht]
  nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hh)]

theorem right_lower (hk : 1 ≤ k) (hkn : k < n) :
    ENNReal.ofReal (3497/1481) ≤ Scale.envelope true k n := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  exact le_trans (ENNReal.ofReal_le_ofReal (compare _ (by positivity)
    ((div_le_one hn).mpr (by exact_mod_cast hkn.le)))) (eighth hk hkn)

end TopKVoting.Heavy
