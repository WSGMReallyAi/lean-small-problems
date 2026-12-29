module

public import LeanSmallProblems.Erdos677.HitSlope

/-!
# 用一个短窗控制一整族长度

只在短窗上记录含大素数幂的位置是否足够多。每个例外起点可自行选择
长度和覆盖起点。通过从左至右取不交区间，计数时无须对长度求和。
-/

@[expose] public section
namespace Erdos677.HitCount
open Finset HitSlope

variable {x k H Q D R : ℕ}

open Classical in
noncomputable def marks (H Q x : ℕ) : Finset ℕ :=
  (Ioc x (x + H)).filter fun A => ∃ q, block A q ∧ Q ≤ q

lemma pair {S : Finset ℕ} (hs : S ⊆ Ioc x (x + H)) (hD : 0 < D)
    (hh : H / D + 1 < S.card) : ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b - a ≤ D := by
  let f := fun A : ℕ => (A - x) / D
  have hc : (range (H / D + 1)).card < S.card := by
    rwa [card_range]
  have hf : Set.MapsTo f S (range (H / D + 1)) := by
    intro A ha
    have hm := mem_Ioc.mp (hs ha)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : A - x ≤ H)))
  have hr (A B : ℕ) (ha : A ∈ S) (hb : B ∈ S)
      (hl : A < B) (he : f A = f B) :
      ∃ a ∈ S, ∃ b ∈ S, a < b ∧ b - a ≤ D := by
    refine ⟨A,ha,B,hb,hl,?_⟩
    have ha := hs ha
    have h₁ : B - x < (f A + 1) * D := (Nat.div_lt_iff_lt_mul hD).mp
      (by change f B < f A + 1; omega)
    have h₂ : f A * D ≤ A - x := Nat.div_mul_le_self _ _
    rw [add_mul, one_mul] at h₁
    rw [mem_Ioc] at ha
    omega
  obtain ⟨A,ha,B,hb,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rcases hn.lt_or_gt with h | h
  · exact hr A B ha hb h he
  · exact hr B A hb ha h he.symm

lemma dense (hD : 0 < D) (hh : H / D + 1 < (marks H Q x).card) : close D H Q x := by
  classical
  have hs : marks H Q x ⊆ Ioc x (x + H) := filter_subset _ _
  obtain ⟨A,ha,B,hb,hl,hd⟩ := pair hs hD hh
  obtain ⟨ha,q,hq,hq₀⟩ := mem_filter.mp ha
  obtain ⟨hb,r,hr,hr₀⟩ := mem_filter.mp hb
  exact ⟨A,B,q,r,ha,hb,hl,hd,hq,hr,hq₀,hr₀⟩

/-- 单侧区间的弱型计数。每个起点选的右端可以不同。 -/
theorem packing (F E : Finset ℕ)
    (h : ∀ x ∈ F, ∃ t, x < t ∧ t - x ≤ R * (E.filter (fun z => x ≤ z ∧ z < t)).card) :
    F.card ≤ R * E.card := by
  induction F using Finset.strongInductionOn generalizing E with
  | _ F ih =>
    by_cases hn : F.Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp hn]
    let a := F.min' hn
    have ha : a ∈ F := F.min'_mem hn
    obtain ⟨t,ht,hw⟩ := h a ha
    have hs : F.filter (fun z => ¬z < t) ⊂ F := by
      refine ⟨filter_subset _ _, fun hf => ?_⟩
      exact (mem_filter.mp (hf ha)).2 ht
    have hi := ih _ hs (E.filter fun z => ¬z < t) (by
      intro b hb
      obtain ⟨hb,hb'⟩ := mem_filter.mp hb
      obtain ⟨u,hu,hu'⟩ := h b hb
      refine ⟨u,hu,hu'.trans (Nat.mul_le_mul_left R (card_le_card ?_))⟩
      intro z hz
      obtain ⟨hz,hb₁,hb₂⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hz,by omega⟩,hb₁,hb₂⟩)
    have hl : F.filter (fun z => z < t) ⊆ Ico a t := by
      intro z hz
      have hv := mem_filter.mp hz
      exact mem_Ico.mpr ⟨F.min'_le _ hv.1,hv.2⟩
    have hu : (F.filter (fun z => z < t)).card ≤ R * (E.filter (fun z => z < t)).card := by
      have hv := card_le_card hl
      rw [Nat.card_Ico] at hv
      apply (hv.trans hw).trans
      apply Nat.mul_le_mul_left
      exact card_le_card (fun _ hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩)
    simpa only [← mul_add, card_filter_add_card_filter_not] using Nat.add_le_add hu hi

open Classical in
/-- F 中每个起点允许有自己的 k 与 y。只要求这些早段在同一统计范围内，
且 Q 的平方统一超过行列式上界。 -/
theorem simultaneous (F J : Finset ℕ) (hH : 0 < H) (hD : 0 < D)
    (h : ∀ x ∈ F, ∃ k y, 4 * (D + 1) * H ≤ k ∧ Ico x (x + k) ⊆ J ∧
      x + k ≤ y ∧ lcmInterval x k ∣ lcmInterval y k ∧
      (k - 1) * (x + k + (y + k)) < Q * Q) :
    F.card ≤ 4 * (D + 1) * (J.filter fun z => (marks H Q z).card ≤ H / D + 1).card := by
  apply packing
  intro x hx
  obtain ⟨k,y,hk,hJ,hy,hd,ht⟩ := h x hx
  obtain ⟨t,ha,hb,hc⟩ := many hH hk hy hd ht
  refine ⟨t,ha,hc.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro z hz
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  obtain ⟨hz₁,hz₂⟩ := mem_Ico.mp hz
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hJ (mem_Ico.mpr ⟨hz₁,hz₂.trans_le hb⟩),?_⟩,hz₁,hz₂⟩
  exact not_lt.mp fun hh => hn (dense hD hh)

end Erdos677.HitCount
