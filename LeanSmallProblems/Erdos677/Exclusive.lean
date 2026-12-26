module

public import LeanSmallProblems.Erdos677.LocalSample
public import LeanSmallProblems.Erdos677.Matrix

/-!
# 逐格独占层和匹配删除的精确分解

一个素数幂若同时整除两段中的若干项，承载它的格子组成矩形。
其中只出现在一格的层由四个偏移上界决定。删去任意匹配后，每个非单格矩形仍有格子留下。
-/

@[expose] public section
namespace Erdos677.Exclusive
open Finset Packets

variable {m n k : ℕ} {S : Finset (ℕ × ℕ)} {z w : ℕ × ℕ}

def low (m n k : ℕ) (z : ℕ × ℕ) := (cell m n z).gcd (Nat.lcmUpto (radius k z))

def D (m n k : ℕ) := (grid k).lcm (low m n k)

def matching (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ z ∈ S, ∀ w ∈ S, z ≠ w → z.1 ≠ w.1 ∧ z.2 ≠ w.2

private lemma locate {α : Type*} {f : α → ℕ} {s : Finset α} {p e : ℕ} (hp : p.Prime)
    (he : e ≠ 0) (hf : ∀ i ∈ s, f i ≠ 0) (hd : p ^ e ∣ s.lcm f) :
    ∃ i ∈ s, p ^ e ∣ f i := by
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr hf), Finset.factorization_lcm hf,
    Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero he)] at hd
  obtain ⟨i,hi,h⟩ := hd
  exact ⟨i,hi,(hp.pow_dvd_iff_le_factorization (hf i hi)).mpr h⟩

private lemma cell_pos (m n : ℕ) (hz : z ∈ grid k) : 0 < cell m n z := by
  have hi := (mem_Ioc.mp (mem_product.mp hz).1).1
  exact Nat.gcd_pos_of_pos_left _ (by omega)

private lemma rigid {a i j d : ℕ} (hi : i ∈ Ioc 0 k) (hj : j ∈ Ioc 0 k)
    (hv : max (i - 1) (k - i) < d) (hd : d ∣ a + i) (he : d ∣ a + j) : i = j := by
  simp only [mem_Ioc] at hi hj
  rcases lt_trichotomy i j with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < a + j - (a + i)) (Nat.dvd_sub he hd)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < a + i - (a + j)) (Nat.dvd_sub hd he)
    omega

/-- 两个不同格的公因数全部保留在重复层中。 -/
theorem pair_dvd (m n : ℕ) (hz : z ∈ grid k) (hw : w ∈ grid k) (hne : z ≠ w) :
    (cell m n z).gcd (cell m n w) ∣ low m n k z := by
  let d := (cell m n z).gcd (cell m n w)
  have hd : d ∣ cell m n z := Nat.gcd_dvd_left _ _
  have he : d ∣ cell m n w := Nat.gcd_dvd_right _ _
  apply Nat.dvd_gcd hd
  apply Cross.upto (Nat.gcd_pos_of_pos_left _ (cell_pos m n hz))
  by_contra! h
  obtain ⟨hu,hv⟩ := max_lt_iff.mp (show radius k z < d from h)
  exact hne (Prod.ext
    (rigid (mem_product.mp hz).1 (mem_product.mp hw).1 hu
      (hd.trans (Nat.gcd_dvd_left _ _)) (he.trans (Nat.gcd_dvd_left _ _)))
    (rigid (mem_product.mp hz).2 (mem_product.mp hw).2 hv
      (hd.trans (Nat.gcd_dvd_right _ _)) (he.trans (Nat.gcd_dvd_right _ _))))

theorem coprime (m n : ℕ) (hz : z ∈ grid k) (hw : w ∈ grid k) (hne : z ≠ w) :
    (part m n k z).Coprime (part m n k w) := by
  have hd := pair_dvd m n hz hw hne
  have he := pair_dvd m n hw hz hne.symm
  rw [Nat.gcd_comm (cell m n w)] at he
  exact Nat.Coprime.of_dvd
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) hd)
    (Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) he)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (cell_pos m n hz)))

private lemma shift {a i q : ℕ} (hi : i ∈ Ioc 0 k) (hq : 0 < q)
    (hr : q ≤ max (i - 1) (k - i)) (hd : q ∣ a + i) :
    ∃ j ∈ Ioc 0 k, i ≠ j ∧ q ∣ a + j := by
  rw [mem_Ioc] at hi
  rcases le_max_iff.mp hr with h | h
  · refine ⟨i-q, mem_Ioc.mpr (by omega), by omega, ?_⟩
    rw [show a+(i-q) = a+i-q by omega]
    exact Nat.dvd_sub hd dvd_rfl
  · refine ⟨i+q, mem_Ioc.mpr (by omega), by omega, ?_⟩
    rw [← add_assoc]
    exact dvd_add hd dvd_rfl

/-- 逐个素数幂找出同一行或同一列的另一个承载格。 -/
theorem repeated {p e : ℕ} (hz : z ∈ grid k) (hp : p.Prime) (he : e ≠ 0)
    (hd : p ^ e ∣ low m n k z) :
    ∃ w ∈ grid k, z ≠ w ∧ (z.1 = w.1 ∨ z.2 = w.2) ∧ p ^ e ∣ low m n k w := by
  obtain ⟨hc,hu⟩ := Nat.dvd_gcd_iff.mp hd
  rw [← lcmInterval_zero_eq_lcmUpto] at hu
  obtain ⟨u,hu,hp'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp (Nat.pos_of_ne_zero he) hu
  have hle : p ^ e ≤ radius k z := by
    have := Nat.le_of_dvd (mem_Ioc.mp hu).1 hp'
    rw [mem_Ioc] at hu
    omega
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  obtain ⟨hx,hy⟩ := Nat.dvd_gcd_iff.mp hc
  have witness : ∃ w ∈ grid k, z ≠ w ∧ (z.1 = w.1 ∨ z.2 = w.2) ∧ p ^ e ∣ cell m n w := by
    rcases le_max_iff.mp hle with h | h
    · obtain ⟨i,hi',hne,hd'⟩ := shift hi (pow_pos hp.pos e) h hx
      exact ⟨(i,z.2),mem_product.mpr ⟨hi',hj⟩,fun h ↦ hne (congrArg Prod.fst h),
        Or.inr rfl,Nat.dvd_gcd hd' hy⟩
    · obtain ⟨j,hj',hne,hd'⟩ := shift hj (pow_pos hp.pos e) h hy
      exact ⟨(z.1,j),mem_product.mpr ⟨hi,hj'⟩,fun h ↦ hne (congrArg Prod.snd h),
        Or.inl rfl,Nat.dvd_gcd hx hd'⟩
  obtain ⟨w,hw,hne,hrow,hw'⟩ := witness
  exact ⟨w,hw,hne,hrow,(Nat.dvd_gcd hw' hc).trans (pair_dvd m n hw hz hne.symm)⟩

theorem low_gcd (m n : ℕ) (hs : S ⊆ grid k) (hz : z ∈ S) :
    (cell m n z).gcd (S.lcm (low m n k)) = low m n k z := by
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_lcm (f := low m n k) hz))
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨hc,hu⟩ := Nat.dvd_gcd_iff.mp hd
  obtain ⟨w,hw,h⟩ := locate hp he (fun _ _ ↦
    (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)).ne') hu
  by_cases hne : z = w
  · exact hne.symm ▸ h
  exact (Nat.dvd_gcd hc (h.trans (Nat.gcd_dvd_left _ _))).trans
    (pair_dvd m n (hs hz) (hs hw) hne)

/-- 每格与其余格分别取公因数，再取最小公倍数，恰好得到该格的重复层。 -/
theorem low_eq (m n : ℕ) (hz : z ∈ grid k) :
    low m n k z = ((grid k).erase z).lcm (fun w ↦ (cell m n z).gcd (cell m n w)) := by
  apply Nat.dvd_antisymm _ (Finset.lcm_dvd fun _ hw ↦
    pair_dvd m n hz (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hd
  by_cases he : e = 0
  · simp [he]
  obtain ⟨w,hw,hne,_,hw'⟩ := repeated hz hp he hd
  exact (Nat.dvd_gcd (hd.trans (Nat.gcd_dvd_left _ _))
    (hw'.trans (Nat.gcd_dvd_left _ _))).trans
    (dvd_lcm (f := fun w ↦ (cell m n z).gcd (cell m n w)) (mem_erase.mpr ⟨hne.symm,hw⟩))

/-- 重复层用全表的定义，分解本身适用于任意格集。 -/
theorem split (m n : ℕ) (hs : S ⊆ grid k) :
    S.lcm (cell m n) = S.lcm (low m n k) * ∏ z ∈ S, part m n k z := by
  let L := S.lcm (low m n k)
  let G := S.lcm (cell m n)
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ ↦
    (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)).ne')
  have hd : L ∣ G := Finset.lcm_dvd fun _ hz ↦
    (Nat.gcd_dvd_left _ _).trans (dvd_lcm (f := cell m n) hz)
  have h (z) (hz : z ∈ S) : part m n k z = cell m n z / (cell m n z).gcd L := by
    rw [show (cell m n z).gcd L = low m n k z from low_gcd m n hs hz]
    rfl
  have hq : (∏ z ∈ S, part m n k z) = G / G.gcd L := by
    apply Nat.dvd_antisymm
    · apply prod_dvd_of_isRelPrime (fun _ hz _ hw hne ↦ Nat.coprime_iff_isRelPrime.mp
        (coprime m n (hs hz) (hs hw) hne))
      intro z hz
      rw [h z hz]
      exact (outside_iff hL).mpr ((dvd_lcm (f := cell m n) hz).trans
        ((outside_iff hL).mp dvd_rfl))
    · apply (outside_iff hL).mpr
      apply Finset.lcm_dvd
      intro z hz
      apply (outside_iff hL).mp
      rw [← h z hz]
      exact dvd_prod_of_mem _ hz
  rw [hq,Nat.gcd_eq_right hd]
  exact (Nat.mul_div_cancel' hd).symm

/-- 只要删去的是匹配，所有重复层都仍有承载格。 -/
theorem stable (m n : ℕ) (k : ℕ) (hm : matching S) :
    (grid k \ S).lcm (low m n k) = D m n k := by
  apply Nat.dvd_antisymm (Finset.lcm_dvd fun _ hz ↦ dvd_lcm (mem_sdiff.mp hz).1)
  apply Finset.lcm_dvd
  intro z hz
  by_cases h : z ∈ S
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp hd
    by_cases he : e = 0
    · simp [he]
    obtain ⟨w,hw,hne,hline,hw'⟩ := repeated hz hp he hd
    have hn : w ∉ S := fun hv ↦ hline.elim (hm z h w hv hne).1 (hm z h w hv hne).2
    exact hw'.trans (dvd_lcm (f := low m n k) (mem_sdiff.mpr ⟨hw,hn⟩))
  · exact dvd_lcm (mem_sdiff.mpr ⟨hz,h⟩)

theorem full (m n k : ℕ) :
    D m n k * (∏ z ∈ grid k, part m n k z) = (lcmInterval m k).gcd (lcmInterval n k) := by
  rw [D, ← split m n (Subset.refl (grid k)), grid, MatrixLaw.rectangle m n
    (Subset.refl (Ioc 0 k)) (Subset.refl (Ioc 0 k)), MatrixLaw.full, MatrixLaw.full]

/-- 删去任意匹配时，最小公倍数精确除以所删各格的独占因子之积。 -/
theorem remove (m n : ℕ) (hs : S ⊆ grid k) (hm : matching S) :
    (grid k \ S).lcm (cell m n) * (∏ z ∈ S, part m n k z) =
      (lcmInterval m k).gcd (lcmInterval n k) := by
  rw [split m n (sdiff_subset : grid k \ S ⊆ grid k),stable m n k hm,mul_assoc,
    prod_sdiff hs,full]

/-- 用同一个 Q 约去各格的公因数后，恰当且仅当 D 整除 Q 时各商两两互素。 -/
theorem optimal (m n k : ℕ) {Q : ℕ} (hq : 0 < Q) :
    (∀ z ∈ grid k, ∀ w ∈ grid k, z ≠ w →
      (cell m n z / (cell m n z).gcd Q).Coprime (cell m n w / (cell m n w).gcd Q)) ↔
    D m n k ∣ Q := by
  constructor
  · intro h
    apply Finset.lcm_dvd
    intro z hz
    rw [low_eq m n hz]
    apply Finset.lcm_dvd
    intro w hw
    obtain ⟨hne,hw⟩ := mem_erase.mp hw
    have hd := Nat.dvd_gcd
      ((Nat.gcd_dvd_left (cell m n z) (cell m n w)).trans ((outside_iff hq).mp dvd_rfl))
      ((Nat.gcd_dvd_right (cell m n z) (cell m n w)).trans ((outside_iff hq).mp dvd_rfl))
    rwa [Nat.gcd_mul_left,(h z hz w hw hne.symm).gcd_eq_one,mul_one] at hd
  · intro hd z hz w hw hne
    have h (v) (hv : v ∈ grid k) : cell m n v / (cell m n v).gcd Q ∣ part m n k v := by
      apply Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _)
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((dvd_lcm (f := low m n k) hv).trans hd)
    exact Nat.Coprime.of_dvd (h z hz) (h w hw) (coprime m n hz hw hne)

theorem D_pos (m n k : ℕ) : 0 < D m n k :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun _ _ ↦
    (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)).ne')

theorem D_dvd (m n k : ℕ) : D m n k ∣ Nat.lcmUpto (k - 1) := by
  apply Finset.lcm_dvd
  intro z hz
  obtain ⟨hi,hj⟩ := mem_product.mp hz
  simp only [mem_Ioc] at hi hj
  exact (Nat.gcd_dvd_right _ (Nat.lcmUpto (radius k z))).trans
    (Nat.lcmUpto_dvd_lcmUpto (by unfold radius; omega))

theorem dvd_D (m n k : ℕ) : Nat.lcmUpto (k / 2) ∣ D m n k := by
  rw [← lcmInterval_zero_eq_lcmUpto]
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨hp,hle⟩ := mem_Ioc.mp hq
  have first (a : ℕ) : ∃ i ∈ Ioc 0 k, i ≤ q ∧ q ∣ a+i := by
    have := Nat.mod_lt a hp
    have := Nat.mod_add_div a q
    refine ⟨q - a % q,mem_Ioc.mpr (by omega),by omega,?_⟩
    rw [show a + (q - a % q) = q * (a / q + 1) by rw [mul_add,mul_one]; omega]
    exact dvd_mul_right _ _
  obtain ⟨i,hi,hi',hx⟩ := first m
  obtain ⟨j,hj,_,hy⟩ := first n
  have hz : (i,j) ∈ grid k := mem_product.mpr ⟨hi,hj⟩
  have hr : q ≤ radius k (i,j) := by simp only [radius]; omega
  exact (Nat.dvd_gcd (Nat.dvd_gcd hx hy) (Cross.upto hp hr)).trans
    (dvd_lcm (f := low m n k) hz)

theorem D_iff {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p ^ e ∣ D m n k ↔
      ∃ z ∈ grid k, ∃ w ∈ grid k, z ≠ w ∧ p ^ e ∣ cell m n z ∧ p ^ e ∣ cell m n w := by
  constructor
  · intro hd
    obtain ⟨z,hz,h⟩ := locate hp he.ne' (fun _ _ ↦
      (Nat.gcd_pos_of_pos_right _ (Nat.lcmUpto_pos _)).ne') hd
    obtain ⟨w,hw,hne,_,hw'⟩ := repeated hz hp he.ne' h
    exact ⟨z,hz,w,hw,hne,h.trans (Nat.gcd_dvd_left _ _),hw'.trans (Nat.gcd_dvd_left _ _)⟩
  · rintro ⟨z,hz,w,hw,hne,hx,hy⟩
    exact ((Nat.dvd_gcd hx hy).trans (pair_dvd m n hz hw hne)).trans (dvd_lcm hz)

private lemma gain_dvd (m n k : ℕ) : D m n k ∣ Nat.lcmUpto k :=
  (D_dvd m n k).trans (Nat.lcmUpto_dvd_lcmUpto (Nat.sub_le _ _))

/-- 用逐格半径取代 k 时，全表模数精确放大 L_k / D 倍。 -/
theorem gain (m n k : ℕ) :
    (∏ z ∈ grid k, part m n k z) =
      Nat.lcmUpto k / D m n k * Overlap.mass m n k (grid k) := by
  apply Nat.eq_of_mul_eq_mul_left (D_pos m n k)
  rw [full,← mul_assoc,Nat.mul_div_cancel' (gain_dvd m n k),Signal.full_mass]

def aligned (m n k s t : ℕ) :=
  (grid k).filter (fun z ↦ t * (m + z.1) = s * (n + z.2))

def N (m n k s t : ℕ) := (grid k \ aligned m n k s t).lcm (cell m n)

variable {s t : ℕ}

theorem aligned_matching (m n k : ℕ) (hs : 0 < s) (ht : 0 < t) :
    matching (aligned m n k s t) := by
  intro z hz w hw hne
  have ha := (mem_filter.mp hz).2
  have hb := (mem_filter.mp hw).2
  constructor
  · intro he
    rw [he,hb] at ha
    exact hne (Prod.ext he (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hs ha.symm)))
  · intro he
    rw [he,← hb] at ha
    exact hne (Prod.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left ht ha)) he)

/-- 精确的非对齐格最小公倍数适用于任意正方向，无须互素。 -/
theorem direction (m n k : ℕ) (hs : 0 < s) (ht : 0 < t) :
    N m n k s t * (∏ z ∈ aligned m n k s t, part m n k z) =
      (lcmInterval m k).gcd (lcmInterval n k) :=
  remove m n (filter_subset _ _) (aligned_matching m n k hs ht)

theorem N_iff {Q : ℕ} :
    N m n k s t ∣ Q ↔
      ∀ x ∈ Ioc m (m + k), ∀ y ∈ Ioc n (n + k), t * x ≠ s * y → x.gcd y ∣ Q := by
  constructor
  · intro h x hx y hy hne
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hx
    obtain ⟨hc,hd⟩ := mem_Ioc.mp hy
    have hz : (x-m,y-n) ∈ grid k \ aligned m n k s t := by
      refine mem_sdiff.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr (by omega),mem_Ioc.mpr (by omega)⟩,
        fun hn ↦ hne ?_⟩
      simpa only [Nat.add_sub_of_le ha.le,Nat.add_sub_of_le hc.le] using (mem_filter.mp hn).2
    simpa only [cell,Nat.add_sub_of_le ha.le,Nat.add_sub_of_le hc.le] using
      (dvd_lcm (f := cell m n) hz).trans h
  · intro h
    apply Finset.lcm_dvd
    intro z hz
    obtain ⟨hg,ha⟩ := mem_sdiff.mp hz
    obtain ⟨hi,hj⟩ := mem_product.mp hg
    simp only [mem_Ioc] at hi hj
    exact h (m+z.1) (mem_Ioc.mpr (by omega)) (n+z.2) (mem_Ioc.mpr (by omega))
      (fun he ↦ ha (mem_filter.mpr ⟨hg,he⟩))

private lemma gain_pos (m n k : ℕ) : 0 < Nat.lcmUpto k / D m n k :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos k) (gain_dvd m n k)) (D_pos m n k)

/-- 由逐格半径恢复的额外因子中，每个素数至多出现一次。 -/
theorem gain_squarefree (m n k : ℕ) : Squarefree (Nat.lcmUpto k / D m n k) := by
  apply (Nat.squarefree_iff_factorization_le_one (gain_pos m n k).ne').mpr
  intro p
  by_cases hp : p.Prime
  · have h := (Nat.factorization_le_iff_dvd (Nat.lcmUpto_pos (k / 2)).ne'
      (D_pos m n k).ne').mpr (dvd_D m n k) p
    rw [Nat.factorization_lcmUpto _ hp] at h
    have hl := Nat.log_mono_right (b := p) (show k / p ≤ k / 2 from
      Nat.div_le_div_left hp.two_le (by decide))
    rw [Nat.log_div_base] at hl
    rw [Nat.factorization_div (gain_dvd m n k), Finsupp.tsub_apply,
      Nat.factorization_lcmUpto _ hp]
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

/-- 增益中的素数恰由不超过 k 的最高素数幂是否只在一格出现决定。 -/
theorem gain_prime {p : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcmUpto k / D m n k ↔ ¬ p ^ Nat.log p k ∣ D m n k := by
  rw [hp.dvd_iff_one_le_factorization (gain_pos m n k).ne',
    Nat.factorization_div (gain_dvd m n k),Finsupp.tsub_apply,
    Nat.factorization_lcmUpto k hp,hp.pow_dvd_iff_le_factorization (D_pos m n k).ne']
  omega

open Period

private lemma first_hit (a : ℕ) {q : ℕ} (hq : 0 < q) (hk : q ≤ k) :
    ∃ i ∈ Ioc 0 k, q ∣ a+i ∧ (0 < extra a k q → q ≤ k-i) := by
  have h := Nat.mod_lt a hq
  have ha := Nat.mod_add_div a q
  refine ⟨q - a % q, mem_Ioc.mpr (by omega), ?_, ?_⟩
  · rw [show a + (q - a % q) = q * (a / q + 1) by rw [mul_add,mul_one]; omega]
    exact dvd_mul_right _ _
  · intro hh
    unfold Period.extra at hh
    have hle := (Nat.le_div_iff_mul_le hq).mp (show a / q + 2 ≤ (a + k) / q by omega)
    rw [add_mul,mul_comm (a / q)] at hle
    omega

/-- 任一段在该层有多余命中时，该层必计入 D。 -/
theorem extra_dvd {q : ℕ} (hq : 0 < q) (hk : q ≤ k)
    (he : 0 < extra m k q ∨ 0 < extra n k q) : q ∣ D m n k := by
  obtain ⟨i,hi,hx,h₁⟩ := first_hit m hq hk
  obtain ⟨j,hj,hy,h₂⟩ := first_hit n hq hk
  have hr : q ≤ radius k (i,j) := by simp only [radius]; omega
  exact (Nat.dvd_gcd (Nat.dvd_gcd hx hy) (Cross.upto hq hr)).trans
    (dvd_lcm (f := low m n k) (show (i,j) ∈ grid k from mem_product.mpr ⟨hi,hj⟩))

private lemma tally {r b : ℕ} (hr : r ≤ b) :
    (∑ e ∈ Ioc 0 b, if e ≤ r then 1 else 0 : ℕ) = r := by
  rw [sum_boole,show {e ∈ Ioc 0 b | e ≤ r} = Ioc 0 r by
    ext e; simp only [mem_filter,mem_Ioc]; omega,Nat.card_Ioc]
  simp

private lemma diff {a b p t : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hs : ∀ e, p ^ e ∣ t → extra a k (p ^ e) = extra b k (p ^ e)) (ht : 0 < t)
    (hd : ∀ e, p ^ e ≤ k → 0 < extra a k (p ^ e) ∨ 0 < extra b k (p ^ e) →
      p ^ e ∣ D m n k) :
    (loss a k).factorization p + min ((D m n k).factorization p) (t.factorization p) ≤
      (loss b k).factorization p + (D m n k).factorization p := by
  let r := (D m n k).factorization p
  have hr : r ≤ Nat.log p k := by
    have := (Nat.factorization_le_iff_dvd (D_pos m n k).ne' (Nat.lcmUpto_pos k).ne').mpr
      (gain_dvd m n k) p
    rwa [Nat.factorization_lcmUpto _ hp] at this
  have hn : Nat.log p (k - 1) ≤ Nat.log p k := Nat.log_mono_right (Nat.sub_le _ _)
  change _ + min r _ ≤ _ + r
  rw [layers a hp hn,layers b hp hn,
    ← tally ((min_le_left r (t.factorization p)).trans hr), ← sum_add_distrib]
  conv_rhs => rhs; rw [← tally hr]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e he
  by_cases hh : e ≤ min r (t.factorization p)
  · rw [ite_eq_left hh,ite_eq_left (le_min_iff.mp hh).1,
      hs e ((hp.pow_dvd_iff_le_factorization ht.ne').mpr (le_min_iff.mp hh).2)]
  rw [ite_eq_right hh]
  by_cases hl : e ≤ r
  · rw [ite_eq_left hl]
    unfold Period.extra
    rw [Nat.add_div (a := a) (pow_pos hp.pos e),Nat.add_div (a := b) (pow_pos hp.pos e)]
    split_ifs <;> omega
  have hu := (Nat.le_log_iff_pow_le hp.one_lt hk.ne').mp (mem_Ioc.mp he).2
  have hv : ¬ (0 < extra a k (p ^ e) ∨ 0 < extra b k (p ^ e)) :=
    fun h ↦ hl ((hp.pow_dvd_iff_le_factorization (D_pos m n k).ne').mp (hd e hu h))
  omega

/-- 周期系数对只需要在重复层中分配，并可再扣除平移、反射和长度固定的层。 -/
theorem squeeze {d X : ℕ} (hm : m = n + d) (hx : X = m + n + k + 1)
    (hd : 0 < d) (hk : 0 < k) :
    coef n m k * coef m n k ∣ D m n k / (D m n k).gcd (cover k d X) := by
  have ht : 0 < cover k d X := Nat.lcm_pos hk (Nat.lcm_pos hd (by omega))
  have hl := D_pos m n k
  have hb : 0 < D m n k / (D m n k).gcd (cover k d X) :=
    Nat.div_pos (Nat.gcd_le_left _ hl) (Nat.gcd_pos_of_pos_left _ hl)
  rw [← Nat.factorization_prime_le_iff_dvd
    (Nat.mul_pos (coef_pos _ _ _) (coef_pos _ _ _)).ne' hb.ne']
  intro p hp
  have hs := fun e ↦ fixed_layer hm hx hd hk hp (e := e)
  have h₁ := diff (m := m) (n := n) hp hk hs ht
    (fun e he h ↦ extra_dvd (pow_pos hp.pos e) he h)
  have h₂ := diff (m := m) (n := n) hp hk (fun e h ↦ (hs e h).symm) ht
    (fun e he h ↦ extra_dvd (pow_pos hp.pos e) he h.symm)
  rw [Nat.factorization_mul (coef_pos _ _ _).ne' (coef_pos _ _ _).ne',Finsupp.add_apply]
  unfold coef
  simp only [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd (loss_pos _ _).ne' (loss_pos _ _).ne',
    Nat.factorization_gcd hl.ne' ht.ne',Finsupp.inf_apply]
  omega

end Erdos677.Exclusive
