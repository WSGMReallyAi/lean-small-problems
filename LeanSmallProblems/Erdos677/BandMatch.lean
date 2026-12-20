module

public import LeanSmallProblems.Erdos677.Survival
public import LeanSmallProblems.Erdos677.Match

/-!
# Erdős 677 任意带内的两组配对

先屏蔽所有互素因子整除给定正整数的格子，再在剩余部分同时作两组匹配。
-/

@[expose] public section
namespace Erdos677.Radius
open Finset Packets Cuts Recurrence Overlap

def allowed (m n k T : ℕ) (s : Finset (ℕ × ℕ)) (i l : ℕ) : Bool :=
  decide ((i,l) ∈ s ∧ ¬ packet m n k (i,l) ∣ T)

private lemma local_cut {m n k X j t T : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) {s : Finset (ℕ × ℕ)} (hs : isBand k j s)
    (hp : 0 < T) (ht : T ≤ (2 * X) ^ t)
    (A : Finset ℕ) (ha : A ⊆ Ioc 0 k) (B : Finset ℕ) (hb : B ⊆ Ioc 0 k) :
    2 * #A ≤ 2 * #B + edges 0 k (allowed m n k T s) A B + 2 * (k-(j+1-t)) := by
  let C := Ioc 0 k \ A
  let u := ∏ i ∈ C, (m+i)
  let v := ∏ l ∈ B, (n+l)
  have hC : #C = k - #A := by unfold C; rw [card_sdiff_of_subset ha]; simp
  have ha' : #A ≤ k := by simpa using card_le_card ha
  have h₁ : 0 < u := prod_pos fun i hi ↦ by
    have := (mem_Ioc.mp (mem_sdiff.mp hi).1).1
    omega
  have h₂ : 0 < v := prod_pos fun l hl ↦ by
    have := (mem_Ioc.mp (hb hl)).1
    omega
  have h₃ : u ≤ (2*X)^#C := by
    apply prod_le_pow_card
    intro i hi
    have := (mem_Ioc.mp (mem_sdiff.mp hi).1).2
    omega
  have h₄ : v ≤ (2*X)^#B := by
    apply prod_le_pow_card
    intro l hl
    have := (mem_Ioc.mp (hb hl)).2
    omega
  have hz : T*u*v ≤ (2*X)^(t+#C+#B) := by
    rw [pow_add,pow_add]; exact Nat.mul_le_mul (Nat.mul_le_mul ht h₃) h₄
  have low := avoid hk hm hx he hu hj hs (by positivity : 0 < T*u*v) hz
  let P := allowed m n k T s
  have high : #(s.filter fun z ↦ ¬ packet m n k z ∣ T*u*v) ≤ edges 0 k P A B := by
    rw [edges,← card_sigma]
    apply card_le_card_of_injOn (fun z ↦ ⟨z.1,z.2⟩)
    · rintro ⟨i,l⟩ h
      obtain ⟨hs',hn⟩ := mem_filter.mp h
      obtain ⟨hi,hl⟩ := mem_product.mp (subset hs hs')
      have hi' : i ∈ A := by
        by_contra hn'
        have hiu : m+i ∣ u := dvd_prod_of_mem (fun i ↦ m+i) (mem_sdiff.mpr ⟨hi,hn'⟩)
        apply hn
        exact (packet_dvd _ _ _ _).trans ((Nat.gcd_dvd_left _ _).trans
          (hiu.trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)))
      have hl' : l ∉ B := by
        intro h'
        have hlv : n+l ∣ v := dvd_prod_of_mem (fun l ↦ n+l) h'
        apply hn
        exact (packet_dvd _ _ _ _).trans ((Nat.gcd_dvd_right _ _).trans
          (hlv.trans (dvd_mul_left _ _)))
      have ht' : ¬ packet m n k (i,l) ∣ T := fun h' ↦ hn
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' u) v)
      exact mem_sigma.mpr ⟨hi',mem_filter.mpr ⟨by simpa using hl,hl',
        decide_eq_true ⟨hs',ht'⟩⟩⟩
    · intro a _ b _ h
      exact Prod.ext (congrArg Sigma.fst h) (congrArg (fun z : Σ _ : ℕ, ℕ ↦ z.2) h)
  have hh := low.trans high
  unfold P at hh
  omega

/-- 选择任意半宽、方向及屏蔽整数后，存在两组不共边的匹配。 -/
theorem two {m n k X j t T : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) {s : Finset (ℕ × ℕ)} (hs : isBand k j s)
    (hp : 0 < T) (ht : T ≤ (2 * X) ^ t) :
    ∃ A B : Finset ℕ, ∃ f g : ℕ → ℕ,
      Supported 0 k 0 k (allowed m n k T s) A f ∧ Supported 0 k 0 k (allowed m n k T s) B g ∧
      (∀ i ∈ A, i ∈ B → f i ≠ g i) ∧ j+1-t ≤ #A ∧ j+1-t ≤ #B := by
  have hh := local_cut hk hm hx he hu hj hs hp ht
  have hc : ∀ A ⊆ Ioc 0 (0+k), ∀ B ⊆ Ioc 0 (0+k),
      2 * #A ≤ 2 * #B + edges 0 k (allowed m n k T s) A B + 2 * (k-(j+1-t)) := by
    simpa using hh
  obtain ⟨A,B,f,g,hf,hg,hne,ha,hb⟩ := pack_graph (m := 0) (r := k) Subset.rfl hc
  simp only [Nat.card_Ioc] at ha hb
  exact ⟨A,B,f,g,hf,hg,hne,by omega,by omega⟩

/-- 允许使用任意有限个正整数作屏蔽。 -/
theorem screen {m n k X j : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) {s : Finset (ℕ × ℕ)} (hs : isBand k j s)
    (R : Finset ℕ) (hr : ∀ w ∈ R, 0 < w ∧ w ≤ 2 * X) :
    ∃ A B : Finset ℕ, ∃ f g : ℕ → ℕ,
      Supported 0 k 0 k (allowed m n k (∏ w ∈ R, w) s) A f ∧
      Supported 0 k 0 k (allowed m n k (∏ w ∈ R, w) s) B g ∧
      (∀ i ∈ A, i ∈ B → f i ≠ g i) ∧ j+1-#R ≤ #A ∧ j+1-#R ≤ #B :=
  two hk hm hx he hu hj hs (prod_pos fun w hw ↦ (hr w hw).1)
    (by apply prod_le_pow_card; exact fun w hw ↦ (hr w hw).2)


/-- 若交集的乘积至多为 (2X)^t，则差集内仍可各配 j+1-t 对。 -/
theorem difference {m n k X j t : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) {s : Finset (ℕ × ℕ)} (hs : isBand k j s)
    (R : Finset (ℕ × ℕ)) (ht : mass m n k (s ∩ R) ≤ (2 * X) ^ t) :
    ∃ A B : Finset ℕ, ∃ f g : ℕ → ℕ,
      Supported 0 k 0 k (allowed m n k 1 (s \ R)) A f ∧
      Supported 0 k 0 k (allowed m n k 1 (s \ R)) B g ∧
      (∀ i ∈ A, i ∈ B → f i ≠ g i) ∧ j+1-t ≤ #A ∧ j+1-t ≤ #B := by
  let T := mass m n k (s ∩ R)
  have hp : 0 < T := prod_pos fun _ hz ↦ packet_pos m n k (subset hs (mem_inter.mp hz).1)
  have lift {A : Finset ℕ} {f : ℕ → ℕ} (h : Supported 0 k 0 k (allowed m n k T s) A f) :
      Supported 0 k 0 k (allowed m n k 1 (s \ R)) A f := by
    refine ⟨h.1,h.2.1,fun i hi ↦ ⟨(h.2.2 i hi).1,?_⟩⟩
    obtain ⟨hz,hn⟩ := of_decide_eq_true (h.2.2 i hi).2
    exact decide_eq_true ⟨mem_sdiff.mpr ⟨hz,fun hr ↦
      hn (dvd_prod_of_mem _ (mem_inter.mpr ⟨hz,hr⟩))⟩,fun hd ↦ hn (hd.trans (one_dvd _))⟩
  obtain ⟨A,B,f,g,hf,hg,hh⟩ := two hk hm hx he hu hj hs hp ht
  exact ⟨A,B,f,g,lift hf,lift hg,hh⟩

private lemma window_cap {D X b : ℕ} (hb : b < D) (hd : D ≤ X) :
    0 < window D b ∧ window D b ≤ (2*X)^(2*b+1) := by
  refine ⟨prod_pos fun _ hi ↦ Nat.zero_lt_of_lt (mem_Ioc.mp hi).1,?_⟩
  have hh : #(Ioc (D-b-1) (D+b)) = 2*b+1 := by rw [Nat.card_Ioc]; omega
  rw [← hh]
  apply prod_le_pow_card
  intro i hi
  have := (mem_Ioc.mp hi).2
  omega

/-- 两条带的方向任意。删掉半宽 b 的整条带至多损失 2b+1 对的保证。 -/
theorem outside_band {m n k X j b : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) (hb : b < k)
    {s R : Finset (ℕ × ℕ)} (hs : isBand k j s) (hR : isBand k b R) :
    ∃ A B : Finset ℕ, ∃ f g : ℕ → ℕ,
      Supported 0 k 0 k (allowed m n k 1 (s \ R)) A f ∧
      Supported 0 k 0 k (allowed m n k 1 (s \ R)) B g ∧
      (∀ i ∈ A, i ∈ B → f i ≠ g i) ∧ j-2*b ≤ #A ∧ j-2*b ≤ #B := by
  rw [show j-2*b = j+1-(2*b+1) by omega]
  apply difference hk hm hx he hu hj hs R
  have hv : 0 < mass m n k R := prod_pos fun _ hz ↦ packet_pos _ _ _ (subset hR hz)
  apply (Nat.le_of_dvd hv (prod_dvd_prod_of_subset _ _ _ inter_subset_right)).trans
  rcases hR with rfl | rfl
  · obtain ⟨hp,hq⟩ := window_cap (by omega : b < m-n) (by omega : m-n ≤ X)
    exact (Nat.le_of_dvd hp (normal_dvd (by omega) (by omega))).trans hq
  · obtain ⟨hp,hq⟩ := window_cap (by omega : b < X) le_rfl
    exact (Nat.le_of_dvd hp (anti_dvd hx (by omega))).trans hq

/-- 取屏蔽整数为 lcm(1,…,H)，每个保留格都有大于 H 的素数幂见证。 -/
theorem large {m n k H i l : ℕ} {s : Finset (ℕ × ℕ)}
    (h : allowed m n k (Nat.lcmUpto H) s i l = true) :
    (i,l) ∈ s ∧ ∃ p e : ℕ, p.Prime ∧ H < p ^ e ∧ p ^ e ∣ m + i ∧ p ^ e ∣ n + l := by
  obtain ⟨hz,hn⟩ := of_decide_eq_true h
  exact ⟨hz,witness fun hd ↦ hn ((packet_dvd _ _ _ _).trans hd)⟩

/-- 交集上任意阶的整除证书可直接用来构造差集中的两组配对。 -/
theorem certified {m n k X j t e : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hx : X = m + n + k + 1) (he : lcmInterval m k = lcmInterval n k)
    (hu : limit k ≤ m) (hj : j < k) {s : Finset (ℕ × ℕ)} (hs : isBand k j s)
    (R : Finset (ℕ × ℕ)) (ho : 0 < e) {z : ℤ} (hz : z ≠ 0)
    (hd : ∀ w ∈ s ∩ R, (cell m n w : ℤ) ^ e ∣ z) (ht : z.natAbs ≤ X ^ (t * e)) :
    ∃ A B : Finset ℕ, ∃ f g : ℕ → ℕ,
      Supported 0 k 0 k (allowed m n k 1 (s \ R)) A f ∧
      Supported 0 k 0 k (allowed m n k 1 (s \ R)) B g ∧
      (∀ i ∈ A, i ∈ B → f i ≠ g i) ∧ j+1-t ≤ #A ∧ j+1-t ≤ #B := by
  apply difference hk hm hx he hu hj hs R
  apply (Nat.pow_le_pow_iff_left ho.ne').mp
  rw [Overlap.mass,← prod_pow,← pow_mul]
  exact ((Nat.le_of_dvd (Int.natAbs_pos.mpr hz)
    (orders_dvd le_rfl (inter_subset_left.trans (subset hs)) (fun _ ↦ e) hd)).trans ht).trans
      (Nat.pow_le_pow_left (by omega) _)

end Erdos677.Radius
