module

public import LeanSmallProblems.CHSH.SharedPairTV

/-! # Exact two-test theorem with unrestricted nonnegative row tolerances -/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Pairs
open Parity Finset
open scoped RealInnerProductSpace

variable {I J Y E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma clamp {a b q : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (le : b ≤ 1)
    (hq : |q| ≤ 1) (lo : a + b - 1 ≤ q) (hi : q ≤ 1 - (a + b)) :
    ∃ c : ℝ, |c| ≤ -a ∧ |c+b| ≤ 1+q ∧ |c-b| ≤ 1-q := by
  rw [abs_le] at hq
  rcases le_total (1-b) q with h|h
  · refine ⟨q+b-1,?_⟩
    simp only [abs_le]; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
  · rcases le_total q (b-1) with g|g
    · refine ⟨q+1-b,?_⟩
      simp only [abs_le]; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith
    · refine ⟨0,?_⟩
      simp only [abs_le]; refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

lemma spare {x z : E} {r s δ ε q : ℝ} (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ s)
    (ha : r - 2 * δ ≤ 0) (hs : s ≤ 1) (he : 0 ≤ ε)
    (hq : |q| ≤ 1) (lo : (r - 2 * δ) + (s - 2 * ε) - 1 ≤ q)
    (hi : q ≤ 1 - ((r - 2 * δ) + (s - 2 * ε))) :
    ∃ u v : E, Window u v q ∧ ‖x-u‖ ≤ 2 * δ ∧ ‖z-v‖ ≤ 2 * ε := by
  rcases le_total (s - 2 * ε) 0 with h|h
  · have hh := abs_le.mp hq
    refine ⟨0,0,?_,?_,?_⟩
    · simp only [Window,add_zero,sub_zero,norm_zero]; constructor <;> linarith
    · rw [sub_zero]; linarith
    · rw [sub_zero]; linarith
  obtain ⟨c,hc,p,m⟩ := clamp ha h (by linarith) hq lo hi
  obtain ⟨v,hv,e⟩ := Energy.rescale ((norm_nonneg z).trans hz) zero_le_one
    (show ‖z‖ ≤ s * 1 by simpa)
  have mul (a : ℝ) : ‖a • v‖ ≤ |a| := by
    rw [norm_smul,Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hv
  refine ⟨c • v,(s - 2 * ε) • v,⟨?_,?_⟩,?_,?_⟩
  · rw [← add_smul]; exact (mul _).trans p
  · rw [← sub_smul]; exact (mul _).trans m
  · linarith [norm_sub_le x (c • v),mul c]
  · rw [← e,← sub_smul,show s-(s - 2 * ε) = 2*ε by ring]
    simpa [abs_of_nonneg (by positivity : 0 ≤ 2*ε)] using mul (2*ε)

theorem local_interval {x z : E} {r s δ ε : ℝ} (hx : ‖x‖ ≤ r) (hz : ‖z‖ ≤ s)
    (hr : r ≤ 1) (hs : s ≤ 1) (hd : 0 ≤ δ) (he : 0 ≤ ε)
    (energy : (max 0 (r - 2 * δ)) ^ 2 + (max 0 (s - 2 * ε)) ^ 2 ≤ 1) :
    ∃ l u : ℝ, l ≤ u ∧ l ≤ (r - 2 * δ) + (s - 2 * ε) - 1 ∧ 1 - ((r - 2 * δ) + (s - 2 * ε)) ≤ u ∧
      ∀ q : ℝ, |q| ≤ 1 → l ≤ q → q ≤ u →
        ∃ a b : E, Window a b q ∧ ‖x-a‖ ≤ 2 * δ ∧ ‖z-b‖ ≤ 2 * ε := by
  rcases le_total (r - 2 * δ) 0 with a|a
  · refine ⟨_,_,?_,le_rfl,le_rfl,fun _ => spare hx hz a hs he⟩
    linarith
  rcases le_total (s - 2 * ε) 0 with b|b
  · refine ⟨_,_,?_,le_rfl,le_rfl,?_⟩
    · linarith
    intro q hq lo hi
    obtain ⟨v,w,h,g,f⟩ := spare hz hx b hr hd hq (by linarith) (by linarith)
    exact ⟨w,v,⟨by rw [add_comm]; exact h.1,by rw [norm_sub_rev]; exact h.2⟩,f,g⟩
  obtain ⟨v,hv,ev⟩ := small hx hd a
  obtain ⟨w,hw,ew⟩ := small hz he b
  rw [max_eq_right a,max_eq_right b] at energy
  refine ⟨‖v+w‖-1,1-‖v-w‖,?_,?_,?_,?_⟩
  · linarith [sum_bound hv hw energy]
  · linarith [norm_add_le v w]
  · linarith [norm_sub_le v w]
  intro q _ lo hi
  exact ⟨v,w,⟨by linarith,by linarith⟩,ev,ew⟩

variable {M : Menu I J Y} {r s δ ε : I → ℝ} [FiniteDimensional ℝ E] [Nonempty Y]

theorem robust_iff [Finite I] (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hd : ∀ i, 0 ≤ δ i) (he : ∀ i, 0 ≤ ε i)
    {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (orth : ⟪v, w⟫ = 0) :
    Robust M r s δ ε E ↔ Corners M (leftOver r δ) (leftOver s ε) ∧
      ∀ i, (max 0 (leftOver r δ i)) ^ 2 + (max 0 (leftOver s ε i)) ^ 2 ≤ 1 := by
  let := Fintype.ofFinite I
  have r0 := fun i => (hr i).1
  have s0 := fun i => (hs i).1
  constructor
  · intro h
    refine ⟨collinear r0 s0 hv h,?_⟩
    obtain ⟨q,U,W,_,p⟩ := recover r0 s0 h (fun _ => v) (fun _ => w) (fun _ => hv) (fun _ => hw)
    intro i
    have a : leftOver r δ i ≤ 1 := by unfold leftOver; linarith [(hr i).2,hd i]
    have b : leftOver s ε i ≤ 1 := by unfold leftOver; linarith [(hs i).2,he i]
    rcases le_total 0 (leftOver r δ i) with g|g <;>
      rcases le_total 0 (leftOver s ε i) with f|f
    · rw [max_eq_right g,max_eq_right f]
      exact score (p i).1 hv hw orth g f (p i).2.1 (p i).2.2
    · rw [max_eq_right g,max_eq_left f]; nlinarith
    · rw [max_eq_left g,max_eq_right f]; nlinarith
    · rw [max_eq_left g,max_eq_left f]; norm_num
  rintro ⟨corner,en⟩ X Z hx hz
  choose l u lu low high pick using fun i =>
    local_interval (hx i) (hz i) (hr i).2 (hs i).2 (hd i) (he i) (en i)
  have outward (z : I → Bool) : ∃ q ∈ Code M, ∀ i ∈ (univ : Finset I),
      if z i then l i ≤ q i else q i ≤ u i := by
    obtain ⟨q,hq,g⟩ := corner z
    refine ⟨q,hq,?_⟩
    intro i _
    have t := g i
    split_ifs at t ⊢
    · exact (low i).trans t
    · exact t.trans (high i)
  obtain ⟨q,hq,p⟩ := box_hit univ (convex_convexHull ℝ _) lu outward
  choose A B win e f using fun i =>
    pick i _ (code_bound hq i) (p i (mem_univ _)).1 (p i (mem_univ _)).2
  obtain ⟨P,hP,eq⟩ := (full_iff (M := M) (X := A) (Z := B)).mpr ⟨q,hq,win⟩
  refine ⟨P,hP,?_⟩
  intro i x hnx
  rw [(eq i x hnx).1,(eq i x hnx).2,target_dist,target_dist]
  have a := abs_real_inner_le_norm x (X i - A i)
  have b := abs_real_inner_le_norm x (Z i - B i)
  rw [hnx,one_mul] at a b
  constructor <;> linarith [e i,f i]

end CHSH.Quantum.Shared.Pairs
