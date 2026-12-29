module

public import LeanSmallProblems.Erdos677.LeadBand

/-!
# 取整数斜率后，如何保留各方向的准确同余

模数比斜率区间长时，对每个右侧项 j，用命中项 i 和第几次经过
同一剩余类编码斜率。公因数大于等于区间长度时另作处理。
-/

@[expose] public section
namespace Erdos677.SlopeCode
open Finset

variable {x y k q r i j p e : ℕ}

def hit (x y k q r : ℕ) : Prop :=
  ∃ i ∈ Ioc x (x + k), ∃ j ∈ Ioc y (y + k), i ≡ r * j [MOD q]

def small (x y k q r : ℕ) : Prop :=
  ∃ i ∈ Ioc x (x + k), ∃ j ∈ Ioc y (y + k), q.gcd j < k ∧ i ≡ r * j [MOD q]

lemma same {a b g : ℕ} (ha : a ∈ Ioc x (x + k)) (hb : b ∈ Ioc x (x + k))
    (hg : k ≤ g) (h₁ : g ∣ a) (h₂ : g ∣ b) : a = b := by
  have hh₁ := mem_Ioc.mp ha
  have hh₂ := mem_Ioc.mp hb
  exact (h₁.modEq_zero_nat.trans h₂.zero_modEq_nat).eq_of_abs_lt (by rw [abs_lt]; omega)

lemma shared {j' : ℕ} (hp : p.Prime) (hj : j ∈ Ioc y (y + k))
    (hj' : j' ∈ Ioc y (y + k)) (hg : k ≤ (p ^ e).gcd j) (hg' : k ≤ (p ^ e).gcd j') :
    j = j' := by
  obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow (m := e) hp).mp (Nat.gcd_dvd_left (p ^ e) j)
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow (m := e) hp).mp (Nat.gcd_dvd_left (p ^ e) j')
  rcases le_total a b with h|h
  · exact same hj hj' hg (Nat.gcd_dvd_right _ _)
      ((show (p ^ e).gcd j ∣ (p ^ e).gcd j' by rw [ha,hb]; exact Nat.pow_dvd_pow _ h).trans
        (Nat.gcd_dvd_right _ _))
  exact same hj hj' hg' ((show (p ^ e).gcd j' ∣ (p ^ e).gcd j by
    rw [ha,hb]; exact Nat.pow_dvd_pow _ h).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _)

lemma left_dvd (h : i ≡ r * j [MOD q]) : q.gcd j ∣ i :=
  (h.dvd_iff (Nat.gcd_dvd_left _ _)).mpr (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)

lemma two (hp : p.Prime) (hn : ¬ p ^ e ∣ (lcmInterval x k).gcd (lcmInterval y k))
    (h : hit x y k (p ^ e) r) (h' : hit x y k (p ^ e) (r + 1)) :
    small x y k (p ^ e) r ∨ small x y k (p ^ e) (r + 1) := by
  obtain ⟨a,ha,b,hb,hd⟩ := h
  obtain ⟨c,hc,d,hd',hf⟩ := h'
  by_cases h₁ : (p ^ e).gcd b < k
  · exact Or.inl ⟨a,ha,b,hb,h₁,hd⟩
  by_cases h₂ : (p ^ e).gcd d < k
  · exact Or.inr ⟨c,hc,d,hd',h₂,hf⟩
  have he := shared hp hb hd' (le_of_not_gt h₁) (le_of_not_gt h₂)
  subst d
  have he := same ha hc (le_of_not_gt h₁) (left_dvd hd) (left_dvd hf)
  subst c
  have he := hd.symm.trans hf
  rw [add_mul,one_mul] at he
  have hb' : p ^ e ∣ b := Nat.modEq_zero_iff_dvd.mp
    (Nat.ModEq.add_left_cancel' (r * b) (by simpa using he.symm))
  have ha' := (hd.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right hb' r)
  exact (hn (Nat.dvd_gcd (ha'.trans (dvd_lcmInterval (mem_Ioc.mp ha).1 (mem_Ioc.mp ha).2))
    (hb'.trans (dvd_lcmInterval (mem_Ioc.mp hb).1 (mem_Ioc.mp hb).2)))).elim

def code (q j i r : ℕ) := i + (r - 1) / (q / q.gcd j)

lemma digit (hq : 0 < q) (hr : r ≤ q) : (r - 1) / (q / q.gcd j) < q.gcd j := by
  have hl := Nat.div_pos (Nat.gcd_le_left j hq) (Nat.gcd_pos_of_pos_left j hq)
  rw [Nat.div_lt_iff_lt_mul hl,mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  omega

lemma inject {s i' : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ q) (hs' : s ≤ q)
    (h : i ≡ r * j [MOD q]) (h' : i' ≡ s * j [MOD q])
    (he : code q j i r = code q j i' s) : r = s := by
  have hi := left_dvd h
  have hi' := left_dvd h'
  have hr₁ := digit (j := j) hq hr'
  have hs₁ := digit (j := j) hq hs'
  unfold code at he
  have hnn := Nat.zero_le ((r - 1) / (q / q.gcd j))
  have hnn' := Nat.zero_le ((s - 1) / (q / q.gcd j))
  have ih : i = i' := (hi.modEq_zero_nat.trans hi'.zero_modEq_nat).eq_of_abs_lt (by
    rw [abs_lt]; omega)
  subst i'
  have hdiv := Nat.add_left_cancel he
  have hm := (h.symm.trans h').cancel_right_div_gcd hq
  have hm' : r - 1 ≡ s - 1 [MOD q / q.gcd j] :=
    Nat.ModEq.add_right_cancel' 1 (by simpa only [Nat.sub_add_cancel hr, Nat.sub_add_cancel hs])
  have ha := Nat.div_add_mod (r - 1) (q / q.gcd j)
  rw [hdiv,show (r - 1) % (q / q.gcd j) = (s - 1) % (q / q.gcd j) from hm',
    Nat.div_add_mod] at ha
  omega

/-- 从每个下标选一个互不相同的小公因数命中，就有统一的容量上界。 -/
theorem capacity (hq : 0 < q) {N : ℕ} (f : ℕ → ℕ)
    (hr : ∀ a ∈ range N, 0 < f a ∧ f a ≤ q)
    (hin : Set.InjOn f ↑(range N)) (hs : ∀ a ∈ range N, small x y k q (f a)) :
    N ≤ k * (2 * k - 1) := by
  classical
  choose! i hi j hj hg he using hs
  let F (a : ℕ) := (j a, code q (j a) (i a) (f a))
  have hm : Set.MapsTo F ↑(range N) ↑(Ioc y (y + k) ×ˢ Ioc x (x + (2 * k - 1))) := by
    intro a ha
    have hd := digit (j := j a) hq (hr a ha).2
    have hnn := Nat.zero_le ((f a - 1) / (q / q.gcd (j a)))
    have hia := mem_Ioc.mp (hi a ha)
    have hga := hg a ha
    exact mem_product.mpr ⟨hj a ha, mem_Ioc.mpr (by simp only [F,code]; omega)⟩
  have hf : Set.InjOn F ↑(range N) := by
    intro a ha b hb h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have he' := he b hb
    rw [← h₁] at he' h₂
    exact hin ha hb (inject hq (hr a ha).1 (hr b hb).1 (hr a ha).2 (hr b hb).2
      (he a ha) he' h₂)
  simpa only [card_range,card_product,Nat.card_Ioc,Nat.add_sub_cancel_left] using
    (card_le_card_of_injOn F hm hf)

/-- 一个大于斜率数的素数幂只需检查一个朝向。 -/
theorem recoverLarge (hk : 0 < k) (hp : p.Prime) (hq : 4 * k ^ 2 ≤ p ^ e)
    (h : ∀ r, 0 < r → r ≤ 4 * k ^ 2 → hit x y k (p ^ e) r) :
    p ^ e ∣ (lcmInterval x k).gcd (lcmInterval y k) := by
  by_contra hn
  have hex : ∀ a ∈ range (2 * k ^ 2), ∃ r, 2 * a < r ∧ r ≤ 2 * a + 2 ∧
      small x y k (p ^ e) r := by
    intro a ha
    have ha' := mem_range.mp ha
    rcases two hp hn (h (2 * a + 1) (by omega) (by omega))
      (h _ (by omega) (by omega)) with hu|hu
    · exact ⟨_,by omega,by omega,hu⟩
    exact ⟨_,by omega,by omega,hu⟩
  choose! f hl hu he using hex
  have hr : ∀ a ∈ range (2 * k ^ 2), 0 < f a ∧ f a ≤ p ^ e := by
    intro a ha
    have h₁ := hl a ha
    have h₂ := hu a ha
    have h₃ := mem_range.mp ha
    omega
  have hin : Set.InjOn f ↑(range (2 * k ^ 2)) := by
    intro a ha b hb hab
    have h₁ := hl a ha
    have h₂ := hu a ha
    have h₃ := hl b hb
    have h₄ := hu b hb
    omega
  have hcap := capacity (pow_pos hp.pos e) f hr hin he
  nlinarith [Nat.sub_add_cancel (show 1 ≤ 2 * k by omega)]

lemma axis (h : hit x y k q q) : q ∣ lcmInterval x k := by
  obtain ⟨a,ha,b,_,hd⟩ := h
  exact ((hd.dvd_iff (dvd_refl _)).mpr (dvd_mul_right q b)).trans
    (dvd_lcmInterval (mem_Ioc.mp ha).1 (mem_Ioc.mp ha).2)

/-- 双向检查，全部斜率与两起点无关。 -/
theorem recover (hk : 0 < k) (hp : p.Prime)
    (h : ∀ r, 0 < r → r ≤ 4 * k ^ 2 → hit x y k (p ^ e) r ∧ hit y x k (p ^ e) r) :
    p ^ e ∣ (lcmInterval x k).gcd (lcmInterval y k) := by
  rcases le_total (p ^ e) (4 * k ^ 2) with hq|hq
  · obtain ⟨h₁,h₂⟩ := h _ (pow_pos hp.pos _) hq
    exact Nat.dvd_gcd (axis h₁) (axis h₂)
  exact recoverLarge hk hp hq (fun r hr hu => (h r hr hu).1)

/-- 模数已在第二段命中时，用半数斜率、一个朝向即可。 -/
theorem recoverGiven (hk : 0 < k) (hp : p.Prime) (he : 0 < e)
    (hy : p ^ e ∣ lcmInterval y k)
    (h : ∀ r, 0 < r → r ≤ 2 * k ^ 2 → hit x y k (p ^ e) r) :
    p ^ e ∣ lcmInterval x k := by
  have hp' := pow_pos hp.pos e
  rcases le_total (p ^ e) (2 * k ^ 2) with hq|hq
  · exact axis (h _ hp' hq)
  by_contra hn
  obtain ⟨j,hj,hj'⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp he hy
  have hg : k ≤ (p ^ e).gcd j := by rw [Nat.gcd_eq_left hj']; nlinarith
  have hs : ∀ a ∈ range (2 * k ^ 2), small x y k (p ^ e) (a + 1) := by
    intro a ha
    obtain ⟨i,hi,b,hb,hd⟩ := h (a + 1) (by omega) (mem_range.mp ha)
    refine ⟨i,hi,b,hb,?_,hd⟩
    by_contra! h₁
    have h₂ := shared hp hb hj h₁ hg
    subst b
    exact hn (((hd.dvd_iff (dvd_refl _)).mpr (dvd_mul_of_dvd_right hj' _)).trans
      (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2))
  have hcap := capacity hp' (fun a => a + 1)
    (fun _ ha => ⟨by omega,(mem_range.mp ha).trans_le hq⟩)
    (fun _ _ _ _ hf => Nat.add_right_cancel hf) hs
  nlinarith [Nat.sub_add_cancel (show 1 ≤ 2 * k by omega)]

end Erdos677.SlopeCode
