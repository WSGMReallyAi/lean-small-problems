module

public import LeanSmallProblems.Erdos677.LocalRead
public import LeanSmallProblems.Erdos677.StopBudget

/-!
# 在指定位置按不同分母各支付一次

每个总数 h 指定若干位置。需求覆盖、局部可读性和总量三个性质分开处理。
-/

@[expose] public section
namespace Erdos677.LocalFund
open Finset LocalRead
variable {k g a b x y h : ℕ} {R : ℕ → ℕ → Prop} {S : Finset ℕ}

def serves (k : ℕ) (R : ℕ → ℕ → Prop) :=
  ∀ a, ∃ x ∈ Ioc a (a + k), R (lcmInterval a k) x

def single (R : ℕ → ℕ → Prop) :=
  ∀ h, 0 < h → ∀ x y, R h x → R h y → x = y

open Classical in
noncomputable def accounts (R : ℕ → ℕ → Prop) (g x : ℕ) :=
  (Ioc 0 g).filter fun h => h ∣ g ∧ R h x

noncomputable def pay (R : ℕ → ℕ → Prop) : Pay :=
  fun g x => ∑ h ∈ accounts R g x, (h : ℚ) ^ 2

lemma account (hg : 0 < g) :
    h ∈ accounts R g x ↔ 0 < h ∧ h ∣ g ∧ R h x := by
  simp only [accounts,mem_filter,mem_Ioc]
  exact ⟨fun ha => ⟨ha.1.1,ha.2⟩,fun ha => ⟨⟨ha.1,Nat.le_of_dvd hg ha.2.1⟩,ha.2⟩⟩

lemma positive (R : ℕ → ℕ → Prop) (g x : ℕ) : 0 ≤ pay R g x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma paid (hg : 0 < g) (hh : 0 < h) (hd : h ∣ g) (hx : R h x) :
    (h : ℚ) ^ 2 ≤ pay R g x :=
  single_le_sum (f := fun n : ℕ => (n : ℚ) ^ 2) (fun _ _ => sq_nonneg _)
    ((account hg).mpr ⟨hh,hd,hx⟩)

theorem supply (hs : serves k R) : covers k (pay R) := by
  intro g hg a hd
  obtain ⟨x,hx,hr⟩ := hs a
  exact (paid hg (lcmInterval_pos a k) hd hr).trans
    (single_le_sum (f := pay R g) (fun _ _ => positive ..) hx)

lemma transfer {v : ℕ} (he : ∀ z ∈ S, z.gcd g = z.gcd v) (hd : h ∣ g)
    (hs : h ∣ S.lcm id) : h ∣ v := by
  by_cases hZ : 0 ∈ S
  · exact hd.trans (show g ∣ v by simpa using (he 0 hZ).dvd)
  have h₀ (z : ℕ) (hz : z ∈ S) : id z ≠ 0 := ne_of_mem_of_not_mem hz hZ
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hw
  by_cases h0 : e = 0
  · simp [h0]
  have h₂ := hw.trans hs
  rw [hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr h₀), Finset.factorization_lcm h₀,
    Finset.le_sup_iff (by simpa using Nat.pos_of_ne_zero h0)] at h₂
  obtain ⟨z,hz,h₃⟩ := h₂
  have ha := Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization (h₀ z hz)).mpr h₃) (hw.trans hd)
  exact ha.trans ((he z hz).dvd.trans (Nat.gcd_dvd_right ..))

theorem visible (hg : 0 < g) (hs : ∀ h, R h x → h ∣ S.lcm id) :
    reads (pay R) g x S := by
  intro v hv he
  have eq : accounts R g x = accounts R v x := by
    ext h
    rw [account hg,account hv]
    constructor
    · rintro ⟨h₀,hd,hr⟩
      exact ⟨h₀,transfer he hd (hs _ hr),hr⟩
    rintro ⟨h₀,hd,hr⟩
    exact ⟨h₀,transfer (fun z hz => (he z hz).symm) hd (hs _ hr),hr⟩
  rw [pay,pay,eq]

theorem allowance (hg : 0 < g) (hd : ∀ h ∈ S, h ∣ g) :
    ∑ h ∈ S, (h : ℚ) ^ 2 ≤ (7 / 4) * (g : ℚ) ^ 2 := by
  let f (d : ℕ) := g / d
  have he (d) (h : d ∈ S) : f d * d = g := Nat.div_mul_cancel (hd d h)
  have hp (d) (h : d ∈ S) : 0 < f d := Nat.div_pos (Nat.le_of_dvd hg (hd d h))
    (Nat.pos_of_dvd_of_pos (hd d h) hg)
  have hi : Set.InjOn f ↑S := by
    intro a ha b hb hab
    apply Nat.eq_of_mul_eq_mul_left (hp a ha)
    exact (he a ha).trans ((he b hb).symm.trans (by rw [hab]))
  have hs : S.image f ⊆ Ioc 0 g := by
    intro d h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_Ioc.mpr ⟨hp a ha,Nat.div_le_self ..⟩
  have hh : ∑ d ∈ S.image f, StopBudget.weight d ≤ 7 / 4 :=
    (sum_le_sum_of_subset_of_nonneg hs (by intros; unfold StopBudget.weight; positivity)).trans
      (StopBudget.sum_bound g)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  rw [sum_image hi,sum_mul]
  apply sum_le_sum
  intro d h
  have hc : (0 : ℚ) < f d := by exact_mod_cast hp d h
  have hv : (g : ℚ) = (f d : ℚ) * d := by exact_mod_cast (he d h).symm
  rw [hv,StopBudget.weight]
  apply le_of_eq
  field_simp

theorem cap (hu : single R) (hg : 0 < g) (T : Finset ℕ) :
    ∑ x ∈ T, pay R g x ≤ (7 / 4) * (g : ℚ) ^ 2 := by
  have hdis : (↑T : Set ℕ).PairwiseDisjoint (accounts R g) := by
    intro a _ b _ hab
    rw [Function.onFun,Finset.disjoint_left]
    intro h h₁ h₂
    obtain ⟨hp,_,ha⟩ := (account hg).mp h₁
    exact hab (hu h hp a b ha ((account hg).mp h₂).2.2)
  unfold pay
  rw [← sum_biUnion hdis]
  refine allowance hg ?_
  intro h hh
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hh
  exact ((account hg).mp hx).2.1

theorem criterion : bounded (pay R) ↔ single R := by
  constructor
  · intro hb h hp x y hx hy
    by_contra hn
    have hd := hb.2 h hp {x,y}
    rw [sum_insert (by simp [hn]),sum_singleton] at hd
    linarith [paid hp hp dvd_rfl hx,paid hp hp dvd_rfl hy]
  intro hu
  refine ⟨positive R,fun g hg T => (cap hu hg T).trans_lt ?_⟩
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

theorem necessary (hs : serves k R) (hb : bounded (pay R)) (hm : a + k ≤ b) :
    lcmInterval b k ≠ lcmInterval a k := by
  intro he
  obtain ⟨x,hx,hr⟩ := hs a
  obtain ⟨y,hy,ht⟩ := hs b
  rw [he] at ht
  have := criterion.mp hb _ (lcmInterval_pos a k) x y hr ht
  simp only [mem_Ioc] at hx hy
  omega

end Erdos677.LocalFund
