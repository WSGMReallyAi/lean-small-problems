module

public import LeanSmallProblems.GillPhase
public import LeanSmallProblems.GillPeriod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Simultaneous periods for approximate eigenvectors

A potential built from k² edge witnesses produces one cycle in the set
of high coordinates of a given vector. The cost bound works for every
admissible vector. Induction deletes the vertices of the chosen cycle.
-/

@[expose] public section
noncomputable section
namespace Gill.Phase
open Finset Function
variable {k : ℕ} {P : Fin k → Fin k → ℝ} {ε : ℝ}

private structure Pair (P : Fin k → Fin k → ℝ) (ε : ℝ) where
  z : ℂ
  v : Fin k → ℂ
  unit : ‖z‖ = 1
  approx : Approx P z v ε
  peak : ∃ i, ‖v i‖ = 1

private def loss (a : Pair P ε) (i j : Fin k) : ℝ := ‖a.z * a.v i - a.v j‖ ^ 2

private theorem edge (a : Pair P ε) (he : 0 < ε) (i j : Fin k) :
    ∃ b : Pair P ε, ∀ c : Pair P ε, loss c i j ≤ loss b i j + ε := by
  let S := Set.range fun c : Pair P ε => loss c i j
  have bd : BddAbove S := by
    refine ⟨4, ?_⟩
    rintro _ ⟨c,rfl⟩
    have h := norm_sub_le (c.z * c.v i) (c.v j)
    rw [norm_mul, c.unit, one_mul] at h
    change ‖c.z * c.v i - c.v j‖ ^ 2 ≤ 4
    nlinarith [norm_nonneg (c.z * c.v i - c.v j), c.approx.unit i, c.approx.unit j]
  obtain ⟨_,⟨b,rfl⟩,hb⟩ := exists_lt_of_lt_csSup
    (show S.Nonempty from ⟨_,a,rfl⟩) (sub_lt_self (sSup S) he)
  refine ⟨b, fun c => ?_⟩
  have hc := le_csSup bd (show loss c i j ∈ S from ⟨c,rfl⟩)
  linarith

private def avg (P : Fin k → Fin k → ℝ) (i : Fin k) (u : Fin k → ℝ) :=
  ∑ j, P i j * u j

private theorem avg_sum {ι : Type} [Fintype ι] (u : ι → Fin k → ℝ) (i : Fin k) :
    avg P i (fun j => ∑ e, u e j) = ∑ e, avg P i (u e) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

private theorem choose_step (a : Pair P ε) (i : Fin k) (u : Fin k → ℝ) :
    ∃ j, u j ≤ avg P i u := by
  let : Nonempty (Fin k) := ⟨i⟩
  obtain ⟨j,_,lo⟩ := exists_min_image univ u univ_nonempty
  refine ⟨j, ?_⟩
  calc
    u j = ∑ l, P i l * u j := by rw [← sum_mul, a.approx.row, one_mul]
    _ ≤ _ := sum_le_sum fun l hl =>
      mul_le_mul_of_nonneg_left (lo l hl) (a.approx.nonneg i l)

private theorem potential (a : Pair P ε) (he : 0 < ε) (hk : 0 < k) :
    ∃ (U : Fin k → ℝ) (f : Fin k → Fin k),
      (∀ i, 2 * (k : ℝ) ^ 2 * ‖a.v i‖^2 ≤ U i ∧
        U i ≤ (k : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 * ‖a.v i‖^2) ∧
      ∀ i (c : Pair P ε), loss c i (f i) ≤ U (f i) - U i + 7 * (k : ℝ) ^ 2 * ε := by
  let E := Fin k × Fin k
  choose b hb using fun e : E => edge a he e.1 e.2
  let V := fun (e : E) (i : Fin k) => ‖(b e).v i‖^2
  let W := fun i => ‖a.v i‖^2
  let B := fun i => ∑ e, V e i
  let U := fun i => B i + 2 * (k : ℝ) ^ 2 * W i
  have card : (Fintype.card E : ℝ) = (k : ℝ) ^ 2 := by simp [E, sq]
  have bounds (i : Fin k) : 0 ≤ B i ∧ B i ≤ (k : ℝ) ^ 2 := by
    constructor
    · exact sum_nonneg fun e _ => sq_nonneg _
    · calc
        _ ≤ ∑ _e : E, (1 : ℝ) := sum_le_sum fun e _ =>
          pow_le_one₀ (norm_nonneg _) ((b e).approx.unit i)
        _ = _ := by simpa using card
  suffices ∀ i, ∃ j, ∀ c : Pair P ε, loss c i j ≤ U j - U i + 7 * (k : ℝ) ^ 2 * ε by
    choose f hf using this
    exact ⟨U, f, fun i => ⟨le_add_of_nonneg_left (bounds i).1,
      add_le_add_left (bounds i).2 _⟩, hf⟩
  intro i
  let L := fun j => ∑ e, loss (b e) i j
  have hL : avg P i L ≤ avg P i B - B i + 2 * (k : ℝ) ^ 2 * ε := by
    unfold L B
    rw [avg_sum (fun e => loss (b e) i), avg_sum V]
    apply le_trans (sum_le_sum (s := univ) (fun e _ => energy (b e).approx (b e).unit i))
    simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, card]
    unfold avg V
    linarith
  have hW : 0 ≤ avg P i W - W i + 2 * ε := by
    apply le_trans _ (energy a.approx a.unit i)
    exact sum_nonneg fun j _ => mul_nonneg (a.approx.nonneg i j) (sq_nonneg _)
  obtain ⟨j,hj⟩ := choose_step a i (fun j => L j - U j)
  have eq : avg P i (fun j => L j - U j) =
      avg P i L - (avg P i B + 2 * (k : ℝ) ^ 2 * avg P i W) := by
    unfold avg U
    simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum]
    congr 2
    apply sum_congr rfl
    intros
    ring
  rw [eq] at hj
  refine ⟨j, fun c => ?_⟩
  have le : loss (b (i,j)) i j ≤ L j :=
    single_le_sum (f := fun e => loss (b e) i j) (fun e _ => sq_nonneg _) (mem_univ _)
  have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have small : ε ≤ (k : ℝ) ^ 2 * ε := le_mul_of_one_le_left he.le (one_le_pow₀ one)
  have bound : loss c i j ≤ loss (b (i,j)) i j + ε := hb (i,j) c
  unfold U at hj ⊢
  linarith [mul_nonneg (sq_nonneg (k : ℝ)) hW]

private theorem cost_sum (U : Fin k → ℝ) (f : Fin k → Fin k) (η : ℝ)
    (h : ∀ i (c : Pair P ε), loss c i (f i) ≤ U (f i) - U i + η)
    (c : Pair P ε) (x : Fin k) (n : ℕ) :
    ∑ s ∈ range n, loss c (f^[s] x) (f^[s+1] x) ≤ U (f^[n] x) - U x + n * η := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, iterate_succ_apply', Nat.cast_succ]
    linarith [h (f^[n] x) c]

private theorem budget {ℓ : ℕ} (hl : ℓ ≤ k) (he : 0 < ε)
    (small : 4096 * (k : ℝ) ^ 6 * ε ≤ 1) (g : ℕ → ℝ)
    (cost : ∑ s ∈ range ℓ, g s ^ 2 ≤ ℓ * (7 * (k : ℝ) ^ 2 * ε)) :
    8 * k * ∑ s ∈ range ℓ, g s ≤ 1 := by
  have cs := sum_mul_sq_le_sq_mul_sq (range ℓ) (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at cs
  have h : (8 * k * ∑ s ∈ range ℓ, g s) ^ 2 ≤ 1 := by
    rw [mul_pow]
    calc
      _ ≤ (8 * (k : ℝ))^2 * (ℓ * (ℓ * (7 * (k : ℝ) ^ 2 * ε))) :=
        mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_left cost
          (by positivity))) (sq_nonneg _)
      _ ≤ (8 * (k : ℝ))^2 * (k * (k * (7 * (k : ℝ) ^ 2 * ε))) := by gcongr
      _ ≤ 1 := by linarith [show 0 ≤ (k : ℝ) ^ 6 * ε by positivity]
  nlinarith

private theorem repeat_orbit (f : Fin k → Fin k) (x : Fin k) :
    ∃ r : ℕ, r ≤ k ∧ 0 < minimalPeriod f (f^[r] x) ∧
      r + minimalPeriod f (f^[r] x) ≤ k := by
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k+1) => f^[i.val] x) (by simp)
  have aux (u v : ℕ) (h : u < v) (hv : v ≤ k) (eq : f^[u] x = f^[v] x) :
      u ≤ k ∧ 0 < minimalPeriod f (f^[u] x) ∧ u + minimalPeriod f (f^[u] x) ≤ k := by
    have per : IsPeriodicPt f (v-u) (f^[u] x) := by
      unfold IsPeriodicPt IsFixedPt
      rw [← iterate_add_apply, Nat.sub_add_cancel h.le, eq]
    have hn : 0 < v-u := by omega
    have := per.minimalPeriod_le hn
    exact ⟨by omega, per.minimalPeriod_pos hn, by omega⟩
  rcases lt_or_gt_of_ne ne with l | l
  · exact ⟨i, aux i j l (by omega) e⟩
  · exact ⟨j, aux j i l (by omega) e.symm⟩

/-- Each selected set costs exactly its cardinality in the period list.
Every member may serve as the base point for the same closed walk. -/
private theorem block (a : Pair P ε) (he : 0 < ε) (small : 4096 * (k : ℝ) ^ 6 * ε ≤ 1) :
    ∃ C : Finset (Fin k), C.Nonempty ∧ (∀ i ∈ C, 1/2 ≤ ‖a.v i‖) ∧
      ∀ c : Pair P ε, ∀ i ∈ C, 1/2 ≤ ‖c.v i‖ → ∀ d : ℕ, C.card ∣ d →
        ∀ r : ℝ, Approx P c.z c.v r → ‖c.z ^ d - 1‖ ≤ 128 * (k : ℝ) ^ 2 * d * r := by
  obtain ⟨y,hy⟩ := a.peak
  have hk : 0 < k := Nat.zero_lt_of_lt y.isLt
  let : Nonempty (Fin k) := ⟨y⟩
  obtain ⟨U,f,bounds,step⟩ := potential a he hk
  obtain ⟨x,_,mx⟩ := exists_max_image univ U univ_nonempty
  let η := 7 * (k : ℝ) ^ 2 * ε
  have hi (s : ℕ) (hs : s ≤ k) : 1/2 ≤ ‖a.v (f^[s] x)‖ := by
    have le := cost_sum U f η step a x s
    have lo : 0 ≤ U (f^[s] x) - U x + s * η :=
      le_trans (sum_nonneg fun _ _ => sq_nonneg _) le
    have peak := (bounds y).1.trans (mx y (mem_univ y))
    rw [hy] at peak
    have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have tiny : (s : ℝ) * η ≤ 1/4 := by
      calc
        _ ≤ 7 * (k : ℝ) ^ 6 * ε := by
          unfold η
          have pow : (k : ℝ)^3 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ one (by decide)
          have le' := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ k by exact_mod_cast hs)
            (show 0 ≤ 7 * (k : ℝ) ^ 2 * ε by positivity)
          linarith [mul_le_mul_of_nonneg_right pow he.le]
        _ ≤ 1/4 := by linarith
    by_contra! bad
    have low : ‖a.v (f^[s] x)‖^2 < 1/4 := by nlinarith [norm_nonneg (a.v (f^[s] x))]
    linarith [(bounds (f^[s] x)).2, mul_lt_mul_of_pos_left low
      (by positivity : 0 < (k : ℝ) ^ 2), one_le_pow₀ (n := 2) one]
  obtain ⟨r,_,pos,len⟩ := repeat_orbit f x
  let w := f^[r] x
  let ℓ := minimalPeriod f w
  let C := (range ℓ).image fun s => f^[s] w
  have card : C.card = ℓ := by
    apply (card_image_of_injOn _).trans (card_range ℓ)
    intro m hm n hn eq
    exact iterate_injOn_Iio_minimalPeriod (f := f) (x := w)
      (mem_range.mp hm) (mem_range.mp hn) eq
  change 0 < ℓ at pos
  change r + ℓ ≤ k at len
  refine ⟨C, card_pos.mp (by omega), ?_, ?_⟩
  · intro i h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    have := mem_range.mp hm
    unfold w
    rw [← iterate_add_apply]
    exact hi _ (by omega)
  intro c i h amp d hd r' ar
  rw [card] at hd
  have per : f^[ℓ] i = i := by
    obtain ⟨m,_,rfl⟩ := mem_image.mp h
    exact (isPeriodicPt_minimalPeriod f w).apply_iterate m
  obtain ⟨i₀,h₀⟩ := c.peak
  refine from_cycle ar c.unit i₀ h₀ (fun s => f^[s] i) per amp ?_ hd
  apply budget (by omega : ℓ ≤ k) he small
  have sum := cost_sum U f η step c i ℓ
  rw [per, sub_self, zero_add] at sum
  exact sum

private theorem pack (he : 0 < ε) (small : 4096 * (k : ℝ) ^ 6 * ε ≤ 1)
    (S : Finset (Fin k)) :
    ∃ L : Multiset ℕ, L.sum ≤ S.card ∧ 0 < L.lcm ∧
      ∀ c : Pair P ε, (∀ i, 1/2 ≤ ‖c.v i‖ → i ∈ S) →
        ∀ d : ℕ, L.lcm ∣ d → ∀ r : ℝ, Approx P c.z c.v r →
          ‖c.z ^ d - 1‖ ≤ 128 * (k : ℝ) ^ 2 * d * r := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases ex : ∃ a : Pair P ε, ∀ i, 1/2 ≤ ‖a.v i‖ → i ∈ S
    · obtain ⟨a,ha⟩ := ex
      obtain ⟨C,ne,high,cover⟩ := block a he small
      have sub : C ⊆ S := fun i hi => ha i (high i hi)
      obtain ⟨L,sz,hp,hL⟩ := ih (S \ C) (sdiff_ssubset sub ne)
      refine ⟨C.card ::ₘ L, ?_, ?_, ?_⟩
      · rw [Multiset.sum_cons]
        have := card_sdiff_add_card_eq_card sub
        omega
      · rw [Multiset.lcm_cons]
        exact Nat.lcm_pos (card_pos.mpr ne) hp
      intro c hc d hd
      rw [Multiset.lcm_cons] at hd
      obtain ⟨h₁,h₂⟩ := Nat.lcm_dvd_iff.mp hd
      by_cases hit : ∃ i ∈ C, 1/2 ≤ ‖c.v i‖
      · obtain ⟨i,hi,amp⟩ := hit
        exact cover c i hi amp d h₁
      exact hL c (fun i hi => mem_sdiff.mpr ⟨hc i hi, fun h => hit ⟨i,h,hi⟩⟩) d h₂
    · exact ⟨0, by simp, by simp, fun c hc => (ex ⟨c,hc⟩).elim⟩

/-- One period list works simultaneously for every frequency and every
normalized approximate eigenvector, with no assumption on the residual. -/
theorem periods (P : Fin k → Fin k → ℝ) (hk : 0 < k) :
    ∃ L : Multiset ℕ, L.sum ≤ k ∧ 0 < L.lcm ∧
      ∀ (d : ℕ), L.lcm ∣ d → 0 < d → ∀ (z : ℂ) (v : Fin k → ℂ) (ε : ℝ),
        ‖z‖ = 1 → Approx P z v ε → (∃ i, ‖v i‖ = 1) →
        ‖z ^ d - 1‖ ≤ 8192 * (k : ℝ) ^ 6 * d * ε := by
  let t := 1 / (4096 * (k : ℝ) ^ 6)
  have den : 0 < 4096 * (k : ℝ) ^ 6 := by positivity
  have budget' : 4096 * (k : ℝ) ^ 6 * t ≤ 1 := by
    unfold t
    rw [mul_one_div, div_self den.ne']
  obtain ⟨L,sz,hp,hl⟩ := pack (P := P) (by positivity : 0 < t) budget' univ
  refine ⟨L, by simpa using sz, hp, ?_⟩
  intro d hd pos z v ε hz a peak
  have he : 0 ≤ ε := (norm_nonneg _).trans (a.residual ⟨0,hk⟩)
  by_cases tiny : ε ≤ t
  · let c : Pair P t := ⟨z,v,hz,{ a with residual := fun i => (a.residual i).trans tiny },peak⟩
    -- Packing supplies a small phase for the threshold. Sharpen it at the true residual.
    have h := hl c (fun _ _ => mem_univ _) d hd ε a
    change ‖z ^ d - 1‖ ≤ 128 * (k : ℝ) ^ 2 * d * ε at h
    have one : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact h.trans (by gcongr <;> norm_num)
  have big : 1 ≤ 4096 * (k : ℝ) ^ 6 * ε := by
    rw [mul_comm]
    exact (div_le_iff₀ den).mp (le_of_not_ge tiny)
  have h := norm_sub_le (z ^ d) 1
  rw [norm_pow, hz, one_pow, norm_one] at h
  have one : (1 : ℝ) ≤ d := by exact_mod_cast pos
  linarith [mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ 4096 * (k : ℝ) ^ 6 * ε)]

end Gill.Phase
