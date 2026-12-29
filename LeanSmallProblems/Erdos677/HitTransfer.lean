module

public import LeanSmallProblems.Erdos677.HitDefect

/-!
# 从稀疏长段到同一长度的短窗

P 可以是任意标记。统计时把所有长度放入同一个集合。
-/

@[expose] public section
namespace Erdos677.HitTransfer
open Finset HitCount HitDefect

variable {a x y k Q D H w R M : ℕ} {P : ℕ → Prop}

open Classical in
noncomputable def window (P : ℕ → Prop) (a w : ℕ) := (Ioc a (a + w)).filter P

lemma incidence (P : ℕ → Prop) (a w H : ℕ) :
    ∑ z ∈ Ico a (a + w - H), (window P z H).card ≤ H * (window P a w).card := by
  classical
  have hr (z : ℕ) (hz : z ∈ Ico a (a + w - H)) :
      (window P z H).card =
        ∑ i ∈ window P a w, if z < i ∧ i ≤ z + H then 1 else (0 : ℕ) := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    rw [mem_Ico] at hz
    ext i
    simp only [window, mem_filter, mem_Ioc]
    grind
  rw [sum_congr rfl hr, sum_comm, mul_comm H, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i _
  rw [sum_boole, Nat.cast_id]
  have hs : (Ico a (a + w - H)).filter (fun z => z < i ∧ i ≤ z + H) ⊆ Ico (i - H) i := by
    intro z hz
    have := (mem_filter.mp hz).2
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hh := card_le_card hs
  rw [Nat.card_Ico] at hh
  omega

def bad (P : ℕ → Prop) (H M z : ℕ) := M * (window P z H).card < H

open Classical in
theorem scarce (hH : 0 < H) (hw : 2 * H ≤ w)
    (hs : 4 * M * (window P a w).card < w) :
    w ≤ 4 * ((Ico a (a + w - H)).filter (bad P H M)).card := by
  let I := Ico a (a + w - H)
  let G := I.filter fun z => ¬bad P H M z
  have hh : G.card * H ≤ M * (H * (window P a w).card) := calc
    _ = ∑ _z ∈ G, H := by simp
    _ ≤ ∑ z ∈ G, M * (window P z H).card := sum_le_sum fun z hz =>
      not_lt.mp (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ I, M * (window P z H).card := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left M (incidence P a w H)
  have hu : G.card ≤ M * (window P a w).card :=
    Nat.le_of_mul_le_mul_right (by rw [mul_assoc, mul_comm (window P a w).card H]; exact hh) hH
  have hj : (I.filter (bad P H M)).card + G.card = w - H := by
    change (I.filter (bad P H M)).card + (I.filter fun z => ¬bad P H M z).card = _
    rw [card_filter_add_card_filter_not]
    unfold I
    rw [Nat.card_Ico]
    omega
  change w ≤ 4 * (I.filter (bad P H M)).card
  rw [mul_assoc] at hs
  omega

open Classical in
/-- 各起点自选长度 k 及稀疏的子段，子段至少占 1/R 即够。 -/
theorem transfer (F J : Finset ℕ) (hH : 0 < H)
    (h : ∀ x ∈ F, ∃ k a w, x ≤ a ∧ a + w ≤ x + k ∧ k ≤ R * w ∧
      2 * H ≤ w ∧ Ico x (x + k) ⊆ J ∧ 4 * M * (window P a w).card < w) :
    F.card ≤ (4 * R) * (J.filter (bad P H M)).card := by
  apply packing
  intro x hx
  obtain ⟨k,a,w,ha,hb,hk,hw,hj,hs⟩ := h x hx
  refine ⟨x + k,by omega,?_⟩
  rw [Nat.add_sub_cancel_left]
  have hl := hk.trans (Nat.mul_le_mul_left _ (scarce hH hw hs))
  rw [← mul_assoc, mul_comm R] at hl
  apply hl.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨hz,hb'⟩ := mem_filter.mp hz
  rw [mem_Ico] at hz
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj (mem_Ico.mpr ⟨by omega,by omega⟩),hb'⟩,by omega,by omega⟩


open Classical in
/-- 任一子段中，被对侧保留的位置数至少是标记数减去全段损失。 -/
theorem surviving (ha : x ≤ a) (hb : a + w ≤ x + k) (y Q : ℕ) :
    (window (marked Q) a w).card ≤
      (window (shared y k Q) a w).card + (lost x y k Q).card := by
  let J := window (marked Q) a w
  have hu : J.filter (shared y k Q) ⊆ window (shared y k Q) a w :=
    fun _ hi => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩
  have hv : (J.filter fun i => ¬shared y k Q i).card ≤ (lost x y k Q).card := by
    apply card_le_card_of_injOn (fun i => i - x)
    · intro i hi
      obtain ⟨hi,hn⟩ := mem_filter.mp hi
      obtain ⟨hi,hm⟩ := mem_filter.mp hi
      rw [mem_Ioc] at hi
      apply mem_filter.mpr
      dsimp only
      rw [Nat.add_sub_of_le (by omega : x ≤ i)]
      exact ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hm,hn⟩
    intro i hi j hj he
    have := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hi).1).1
    have := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hj).1).1
    dsimp only at he
    omega
  simpa only [card_filter_add_card_filter_not] using Nat.add_le_add (card_le_card hu) hv

/-- 不要求早段全部被覆盖。若缺失很少，必有整整一翼的原始标记稀疏。 -/
theorem one_wing (hy : x + k ≤ y) (ht : (k - 1) * (x + k + (y + k)) < Q * Q)
    (hw : 2 * (D + 1) * w ≤ k) (hD : 0 < D) :
    ∃ a, x ≤ a ∧ a + w ≤ x + k ∧
      (window (marked Q) a w).card ≤ w / D + 1 + (lost x y k Q).card := by
  classical
  have hw' : 2 * w ≤ k :=
    (Nat.mul_le_mul_right w (by omega : 2 ≤ 2 * (D + 1))).trans hw
  by_cases hl : (window (shared y k Q) x w).card ≤ w / D + 1
  · exact ⟨x,le_rfl,by omega,(surviving (a := x) le_rfl (by omega : x + w ≤ x + k) y Q).trans
      (Nat.add_le_add_right hl _)⟩
  have hs : window (shared y k Q) x w ⊆ Ioc x (x + w) := filter_subset _ _
  obtain ⟨A,ha,B,hb,hab,hd⟩ := pair hs hD (lt_of_not_ge hl)
  have hz : window (shared y k Q) (x + k - w) w = ∅ := by
    apply eq_empty_of_forall_notMem
    intro C hc
    obtain ⟨hc,hc'⟩ := mem_filter.mp hc
    rw [Nat.sub_add_cancel (by omega : w ≤ x + k)] at hc
    exact wings hy ht hw (hs ha) (hs hb) hab hd
      (mem_filter.mp ha).2 (mem_filter.mp hb).2 hc hc'
  refine ⟨x + k - w,by omega,by omega,?_⟩
  apply (surviving (x := x) (a := x + k - w) (w := w) (k := k) (by omega) (by omega) y Q).trans
  rw [hz,card_empty]
  exact Nat.add_le_add_right (Nat.zero_le _) _

open Classical in
/-- 任意坏起点都自选一个 k 和 y。右端只数同一个 H 的例外窗。 -/
theorem uniform (F J : Finset ℕ) (hH : 0 < H) (hD : 0 < D)
    (h : ∀ x ∈ F, ∃ k y w, x + k ≤ y ∧ (k - 1) * (x + k + (y + k)) < Q * Q ∧
      2 * (D + 1) * w ≤ k ∧ k ≤ R * w ∧ 2 * H ≤ w ∧ Ico x (x + k) ⊆ J ∧
      4 * M * (w / D + 1 + (lost x y k Q).card) < w) :
    F.card ≤ (4 * R) * (J.filter (bad (marked Q) H M)).card := by
  apply transfer F J hH
  intro x hx
  obtain ⟨k,y,w,hy,ht,hw,hR,hl,hj,hm⟩ := h x hx
  obtain ⟨a,ha,hb,hc⟩ := one_wing hy ht hw hD
  exact ⟨k,a,w,ha,hb,hR,hl,hj,lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hm⟩


open JetDefect

lemma retained {A : ℕ} (ha : A ∈ Ioc x (x + k)) (hm : marked Q A)
    (hs : defect x y k < Q) : shared y k Q A := by
  obtain ⟨p,hp,hpQ,hpA⟩ := hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp ha
  have hd := hpA.trans (dvd_lcmInterval hl hu)
  rw [← JetDefect.split x y k] at hd
  have hn : ¬p ∣ defect x y k := fun h =>
    (hs.trans_le hpQ).not_ge (Nat.le_of_dvd (defect_pos _ _ _) h)
  exact ⟨p,⟨hpA,p,1,hp,by omega,(pow_one _).symm⟩,hpQ,
    ((hp.dvd_mul.mp hd).resolve_left hn).trans (Nat.gcd_dvd_right _ _)⟩

/-- 给定晚起点时，使用最前方一个短窗即可同时排除全部较早窗口的小缺额。 -/
theorem later (hy : y + k ≤ x) (ht : (k - 1) * (x + k + (y + k)) < Q * Q)
    (hh : H ≤ k) (hD : 0 < D)
    (hm : H / D + 1 < (window (marked Q) x H).card)
    (hc : ∃ C ∈ window (marked Q) x H, C.Coprime (Nat.lcmUpto D)) :
    Q ≤ defect x y k := by
  classical
  have hs : window (marked Q) x H ⊆ Ioc x (x + H) := filter_subset _ _
  obtain ⟨A,hA,B,hB,hab,hd⟩ := pair hs hD hm
  obtain ⟨C,hC,hcop⟩ := hc
  by_contra! hl
  have hu (i) (hi : i ∈ window (marked Q) x H) : i ∈ Ioc x (x + k) := by
    have := mem_Ioc.mp (hs hi)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have hv (i) (hi : i ∈ window (marked Q) x H) : shared y k Q i :=
    retained (hu i hi) (mem_filter.mp hi).2 hl
  exact HitDefect.reverse hy ht (hu _ hA) (hu _ hB) (hu _ hC)
    (hv _ hA) (hv _ hB) (hv _ hC)
    (Nat.Coprime.of_dvd_right (Cross.upto (by omega) hd) hcop)

/-- 若晚段中有素数，则整个素数都进了晚段缺额。 -/
theorem prime_dvd {p : ℕ} (hy : y + k ≤ x) (hp : p.Prime) (hi : p ∈ Ioc x (x + k)) :
    p ∣ defect x y k := by
  by_contra hn
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
  have hd := dvd_lcmInterval hlo hhi
  rw [← JetDefect.split x y k] at hd
  have hu : p ∣ lcmInterval y k :=
    ((hp.dvd_mul.mp hd).resolve_left hn).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨z,hz,hv⟩ := exists_pow_dvd_of_pow_dvd_lcmInterval hp
    (by decide : 0 < 1) (by rwa [pow_one])
  rw [mem_Ioc] at hz
  rw [pow_one] at hv
  have := Nat.le_of_dvd (by omega : 0 < z) hv
  omega

theorem prime_price {p : ℕ} (hy : y + k ≤ x) (hp : p.Prime) (hi : p ∈ Ioc x (x + k)) :
    p ≤ defect x y k :=
  Nat.le_of_dvd (defect_pos _ _ _) (prime_dvd hy hp hi)

end Erdos677.HitTransfer
