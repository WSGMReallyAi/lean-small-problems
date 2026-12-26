module

public import LeanSmallProblems.TopKVoting.SparseEnvelope

/-! # Arbitrary voter reserves, and the part of the energy bound that is sharp -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.SparseReserve
open SparseGreedy SparseRegions SparseEdges SparseDegree SparseTerminal SparseBlock

variable {A V : Type} [Fintype A] [Fintype V]
  {S : A → Finset V} {P : A → Finset A} {k : V → A → ℕ}
  {w : V → ℝ} {x : A → ℝ} {h : ℝ}

theorem local_bound (hk : History S P k) (hx : ∀ a, 0 ≤ x a) (hf : Fits S P w h x)
    (hh : 0 < h) (r : V → ℝ) (hr : ∀ i, r i ≤ w i)
    (sub : ∀ a, 0 < x a → ∑ i ∈ S a, r i ≤ h) :
    (∑ i, r i) + (∑ a, x a) ≤ ∑ i, w i := by
  let v (i) := w i - r i
  have hv (i) : 0 ≤ v i := sub_nonneg.mpr (hr i)
  have hvf : Fits S P v 0 x := by
    intro a ha
    unfold v
    rw [sum_sub_distrib]
    linarith only [sub a ha,hf a ha]
  have he := amount hk hv hx hvf (fun _ ha => self_of_fit hf hk hx hh ha)
  unfold v at he
  rw [sum_sub_distrib] at he
  linarith only [he]

theorem subset_bound (hk : History S P k) (hf : Fits S P w h x)
    (hh : 0 < h) (r : V → ℝ) (hr : ∀ i, r i ≤ w i)
    (y : A → ℝ) (hy : ∀ a, 0 ≤ y a ∧ y a ≤ x a)
    (sub : ∀ a, 0 < y a → ∑ i ∈ S a, r i ≤ h) :
    (∑ i, r i) + (∑ a, y a) ≤ ∑ i, w i := by
  refine local_bound hk (fun a => (hy a).1) ?_ hh r hr sub
  exact fun a ha => (add_le_add le_rfl (sum_le_sum fun b _ => (hy b).2)).trans
    (hf a (ha.trans_le (hy a).2))

theorem quantile (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) {t : ℝ} (ht : h ≤ t) :
    t * (∑ a ∈ univ.filter (fun a => (∑ i ∈ S a, w i) ≤ t), x a) ≤
      (t - h) * ∑ i, w i := by
  let r i := h/t * w i
  let y a := if (∑ i ∈ S a, w i) ≤ t then x a else 0
  have ht0 := hh.trans_le ht
  have hr (i) : r i ≤ w i := mul_le_of_le_one_left (hw i) ((div_le_one ht0).mpr ht)
  have hy (a) : 0 ≤ y a ∧ y a ≤ x a := by unfold y; split <;> simp [hx a]
  have hs (a) (ha : 0 < y a) : ∑ i ∈ S a, r i ≤ h := by
    have hb : ∑ i ∈ S a, w i ≤ t := by by_contra he; simp [y,he] at ha
    unfold r
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ h / t by positivity)).trans_eq
      (div_mul_cancel₀ _ ht0.ne')
  have hb := subset_bound hk hf hh r hr y hy hs
  unfold r y at hb
  rw [← mul_sum,← sum_filter] at hb
  have hm := mul_le_mul_of_nonneg_left hb ht0.le
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ ht0.ne'] at hm
  linarith only [hm]

theorem endpoint_mass (hk : History S P k) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h)
    {r : V → ℝ} (hr : ∀ i, r i ≤ w i) (ht : 2 * h ≤ ∑ i, r i)
    (hcap : ∀ a, 0 < x a → 0 < away S x a → ∑ i ∈ S a, r i ≤ h) :
    (∑ a, endpoint S x a) ≤ (∑ i, w i) - 2 * h := by
  have he (a : A) (ha : 0 < endpoint S x a) : ∑ i ∈ S a, r i ≤ h := by
    refine hcap a (ha.trans_le (endpoint_le hx S a).2) ?_
    by_contra hn
    simp [endpoint,hn] at ha
  linarith only [ht,subset_bound hk hf hh r hr _ (endpoint_le hx S) he]

theorem sharp_edges (hk : History S P k) (hw : ∀ i, 0 ≤ w i) (hx : ∀ a, 0 ≤ x a)
    (hf : Fits S P w h x) (hh : 0 < h) (hu : ∑ i, w i ≤ 3 * h)
    {r : V → ℝ} (hr : ∀ i, r i ≤ w i) (ht : 2 * h ≤ ∑ i, r i)
    (hcap : ∀ a, 0 < x a → 0 < away S x a → ∑ i ∈ S a, r i ≤ h) :
    2 * edges S x ≤ ((∑ i, w i) - 2 * h)^2 := by
  have hl := ht.trans (sum_le_sum (s := univ) fun i _ => hr i)
  rw [sq]
  exact (degree_bound hk hw hx hf hh hu hl).trans
    (mul_le_mul_of_nonneg_left (endpoint_mass hk hx hf hh hr ht hcap) (sub_nonneg.mpr hl))

variable {B : Block}

theorem support (G : Prices B 1) (f : B.A) (hf : ∀ i, 0 < B.key i f)
    (hw : 2 ≤ B.W) (hu : B.W ≤ 3)
    {r : B.V → ℝ} (hr : ∀ i, r i ≤ B.w i) (ht : 2 ≤ ∑ i, r i)
    (hcap : ∀ a, 0 < G.q a → 0 < away G.S G.q a → ∑ i ∈ G.S a, r i ≤ 1) :
    14 * B.W + (B.W-3)^2 + 2 * ((∑ a, G.q a) - (B.W - 1))^2 ≤
      4 * B.E + 4 * B.b + 15 := by
  have hq := SparseEnvelope.charge G (by norm_num) (by linarith) f hf
  have he := sharp_edges G.history B.w0 G.q0 G.fits (by norm_num)
    (by simpa [Block.W] using hu) hr (by simpa using ht) hcap
  change 2 * edges G.S G.q ≤ (B.W - 2 * 1)^2 at he
  linarith only [he,hq]

theorem half (G : Prices B 1) (f : B.A) (hf : ∀ i, 0 < B.key i f)
    (hw : 2 ≤ B.W) (hu : B.W ≤ 3)
    (hc : ∀ a, 0 < G.q a → 0 < away G.S G.q a → 2 * (∑ i ∈ G.S a, B.w i) ≤ B.W) :
    14 * B.W + (B.W-3)^2 + 2 * ((∑ a, G.q a) - (B.W - 1))^2 ≤
      4 * B.E + 4 * B.b + 15 := by
  let r (i : B.V) := 2 / B.W * B.w i
  have hp : 0 < B.W := by linarith
  have hr (i) : r i ≤ B.w i := mul_le_of_le_one_left (B.w0 i) ((div_le_one hp).mpr hw)
  have ht : 2 = ∑ i, r i := by
    unfold r
    rw [← mul_sum]
    exact (div_mul_cancel₀ 2 hp.ne').symm
  apply support G f hf hw hu hr ht.le
  intro a ha hd
  unfold r
  rw [← mul_sum,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  exact hc a ha hd

end TopKVoting.SparseReserve
