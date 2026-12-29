module

public import LeanSmallProblems.Erdos677.RationalRead

/-!
# 只用同格两次命中时的行列式条件，控制大素数幂

公因数较小的一侧决定编码方向。公因数都大时，命中格至多一个。
-/

@[expose] public section
namespace Erdos677.RationalCapacity
open Finset RationalRead
open SlopeCode (digit shared)

variable {x y k q r i j p e : ℕ} {R : ℕ → ℕ → ℕ → Prop}

def small (x y k q : ℕ) (R : ℕ → ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ i ∈ Ioc x (x + k), ∃ j ∈ Ioc y (y + k), q.gcd j < k ∧ q.gcd j ∣ i ∧ R n i j

lemma inject {s i' : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hr' : r ≤ q) (hs' : s ≤ q)
    (hi : q.gcd j ∣ i) (hi' : q.gcd j ∣ i') (h : i = i' → r * j ≡ s * j [MOD q])
    (he : SlopeCode.code q j i r = SlopeCode.code q j i' s) : r = s := by
  have hr₁ := digit (j := j) hq hr'
  have hs₁ := digit (j := j) hq hs'
  unfold SlopeCode.code at he
  have hnn := Nat.zero_le ((r - 1) / (q / q.gcd j))
  have hnn' := Nat.zero_le ((s - 1) / (q / q.gcd j))
  have ih : i = i' := (hi.modEq_zero_nat.trans hi'.zero_modEq_nat).eq_of_abs_lt (by
    rw [abs_lt]; omega)
  subst i'
  have hdiv := Nat.add_left_cancel he
  have hm := (h rfl).cancel_right_div_gcd hq
  have hm' : r - 1 ≡ s - 1 [MOD q / q.gcd j] :=
    Nat.ModEq.add_right_cancel' 1 (by simpa only [Nat.sub_add_cancel hr, Nat.sub_add_cancel hs])
  have ha := Nat.div_add_mod (r - 1) (q / q.gcd j)
  rw [hdiv,show (r - 1) % (q / q.gcd j) = (s - 1) % (q / q.gcd j) from hm',
    Nat.div_add_mod] at ha
  omega

/-- 从每个下标选一个互不相同的小公因数命中，就有统一的容量上界。 -/
theorem capacity (hq : 0 < q) (sep : separates q R) (S : Finset ℕ)
    (hr : ∀ a ∈ S, 0 < a ∧ a ≤ q) (hs : ∀ a ∈ S, small x y k q R a) :
    S.card ≤ k * (2 * k - 1) := by
  classical
  choose! i hi j hj hg hd he using hs
  let F (a : ℕ) := (j a, SlopeCode.code q (j a) (i a) a)
  have hm : Set.MapsTo F ↑S ↑(Ioc y (y + k) ×ˢ Ioc x (x + (2 * k - 1))) := by
    intro a ha
    have hd := digit (j := j a) hq (hr a ha).2
    have hnn := Nat.zero_le ((a - 1) / (q / q.gcd (j a)))
    have hia := mem_Ioc.mp (hi a ha)
    have hga := hg a ha
    exact mem_product.mpr ⟨hj a ha, mem_Ioc.mpr (by simp only [F,SlopeCode.code]; omega)⟩
  have hf : Set.InjOn F ↑S := by
    intro a ha b hb h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have he' := he b hb
    have hd' := hd b hb
    rw [← h₁] at he' h₂ hd'
    refine inject hq (hr a ha).1 (hr b hb).1 (hr a ha).2 (hr b hb).2
      (hd a ha) hd' ?_ h₂
    intro heq
    rw [← heq] at he'
    exact (sep (he a ha) he').2
  simpa only [card_product,Nat.card_Ioc,Nat.add_sub_cancel_left] using
    (card_le_card_of_injOn F hm hf)

lemma classify (hp : p.Prime) (hi : i ∈ Ioc x (x + k)) (hj : j ∈ Ioc y (y + k))
    (hh : R r i j) (hx : ¬ small x y k (p ^ e) R r)
    (hy : ¬ small y x k (p ^ e) (fun n a b => R n b a) r) :
    k ≤ (p ^ e).gcd i ∧ k ≤ (p ^ e).gcd j := by
  rcases SlopePair.nested hp (Nat.gcd_dvd_left (p ^ e) i) (Nat.gcd_dvd_left (p ^ e) j)
    with h|h
  · have he : k ≤ (p ^ e).gcd i := le_of_not_gt fun hn =>
      hy ⟨j,hj,i,hi,hn,h.trans (Nat.gcd_dvd_right _ _),hh⟩
    exact ⟨he,he.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left j (pow_pos hp.pos _)) h)⟩
  have he : k ≤ (p ^ e).gcd j := le_of_not_gt fun hn =>
    hx ⟨i,hi,j,hj,hn,h.trans (Nat.gcd_dvd_right _ _),hh⟩
  exact ⟨he.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left i (pow_pos hp.pos _)) h),he⟩

lemma next (h : r * i ≡ (r + 1) * i [MOD q]) : q ∣ i := by
  rw [add_mul,one_mul] at h
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (r * i) (by simpa using h.symm))

theorem large (hk : 0 < k) (hp : p.Prime) (hq : 8 * k ^ 2 ≤ p ^ e)
    (sep : separates (p ^ e) R)
    (hits : ∀ r, 0 < r → r ≤ 8 * k ^ 2 →
      ∃ i ∈ Ioc x (x + k), ∃ j ∈ Ioc y (y + k), R r i j) :
    p ^ e ∣ (lcmInterval x k).gcd (lcmInterval y k) := by
  classical
  by_contra hn
  let S := Ioc 0 (8 * k ^ 2)
  let R' := fun n a b => R n b a
  let A := S.filter (small x y k (p ^ e) R)
  let B := S.filter (small y x k (p ^ e) R')
  have sep' : separates (p ^ e) R' := fun _ _ _ _ h h' => (sep h h').symm
  have bound : ∀ r ∈ S, 0 < r ∧ r ≤ p ^ e :=
    fun _ h => ⟨(mem_Ioc.mp h).1,(mem_Ioc.mp h).2.trans hq⟩
  have hA := capacity (x := x) (y := y) (k := k) (pow_pos hp.pos _) sep A
    (fun _ h => bound _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hB := capacity (x := y) (y := x) (k := k) (pow_pos hp.pos _) sep' B
    (fun _ h => bound _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have high : ∀ r ∈ S, r ∉ A ∪ B →
      ∃ i ∈ Ioc x (x + k), ∃ j ∈ Ioc y (y + k),
        R r i j ∧ k ≤ (p ^ e).gcd i ∧ k ≤ (p ^ e).gcd j := by
    intro r hr ht
    obtain ⟨i,hi,j,hj,hh⟩ := hits _ (mem_Ioc.mp hr).1 (mem_Ioc.mp hr).2
    exact ⟨i,hi,j,hj,hh,classify hp hi hj hh
      (fun h => ht (mem_union.mpr (.inl (mem_filter.mpr ⟨hr,h⟩))))
      (fun h => ht (mem_union.mpr (.inr (mem_filter.mpr ⟨hr,h⟩))))⟩
  have hex : ∀ a ∈ range (4 * k ^ 2), ∃ r, 2 * a < r ∧ r ≤ 2 * a + 2 ∧ r ∈ A ∪ B := by
    intro a ha
    have ha' := mem_range.mp ha
    let r := 2 * a + 1
    by_cases h : r ∈ A ∪ B
    · exact ⟨r,by omega,by omega,h⟩
    by_cases h' : r + 1 ∈ A ∪ B
    · exact ⟨r + 1,by omega,by omega,h'⟩
    obtain ⟨i,hi,j,hj,hh,hi',hj'⟩ := high r (mem_Ioc.mpr (by omega)) h
    obtain ⟨u,hu,v,hv,hw,hu',hv'⟩ := high (r + 1) (mem_Ioc.mpr (by omega)) h'
    have hiu := shared hp hi hu hi' hu'
    have hjv := shared hp hj hv hj' hv'
    subst u v
    obtain ⟨hl,hr⟩ := sep hh hw
    exact (hn (Nat.dvd_gcd ((next hl).trans (dvd_lcmInterval (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2))
      ((next hr).trans (dvd_lcmInterval (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2)))).elim
  choose! f hl hu hf using hex
  have hin : Set.InjOn f ↑(range (4 * k ^ 2)) := by
    intro a ha b hb hab
    have h₁ := hl a ha
    have h₂ := hu a ha
    have h₃ := hl b hb
    have h₄ := hu b hb
    omega
  have hc := (card_le_card_of_injOn f hf hin).trans (card_union_le A B)
  rw [card_range] at hc
  nlinarith [Nat.sub_add_cancel (show 1 ≤ 2 * k by omega)]

end Erdos677.RationalCapacity
