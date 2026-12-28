module

public import LeanSmallProblems.Erdos677.PrimalTrace

/-! # 整互反式的结式下界，允许降次 -/

@[expose] public section
namespace Erdos677.PrimalNorm
open Polynomial PrimalTrace

noncomputable def poly (B D E : ℤ) : ℤ[X] :=
  C B * (X ^ 2 - 1) ^ 2 - 6 * X * (X * C D - C E) * (C D - X * C E)

theorem degree (B D E : ℤ) : (poly B D E).natDegree ≤ 4 := by
  unfold poly
  compute_degree!

theorem evaluate (B D E : ℤ) (z : ℂ) :
    eval z ((poly B D E).map (Int.castRingHom ℂ)) = reciprocal (B : ℂ) D E z := by
  simp [poly,reciprocal,eval_ofNat]

theorem other_roots (g : ℂ → ℂ) {M : ℝ} (hM : 0 ≤ M) (s : Multiset ℂ)
    (h : ∀ z ∈ s, g z ≠ 0 ∧ ‖g z‖ ≤ M) :
    (s.map g).prod ≠ 0 ∧ ‖(s.map g).prod‖ ≤ M ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    obtain ⟨hz,hle⟩ := h z (by simp)
    obtain ⟨hp,hb⟩ := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    exact ⟨mul_ne_zero hz hp,mul_le_mul hle hb (norm_nonneg _) hM⟩

theorem lower_bound (f g : ℤ[X]) {t : ℂ} {M K T : ℝ} {r : ℕ}
    (hM : 0 ≤ M) (hK : 0 ≤ K) (hg : g.natDegree ≤ r)
    (hl : (f.map (Int.castRingHom ℂ)).leadingCoeff ≠ 0)
    (ht : t ∈ (f.map (Int.castRingHom ℂ)).roots)
    (hn : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots,
      eval z (g.map (Int.castRingHom ℂ)) ≠ 0 ∧ ‖eval z (g.map (Int.castRingHom ℂ))‖ ≤ M)
    (hs : T ^ 2 * ‖eval t (g.map (Int.castRingHom ℂ))‖ ≤ K * M) :
    T ^ 2 ≤ ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ^ r * K * M ^ f.natDegree := by
  let φ := Int.castRingHom ℂ
  let F := f.map φ
  let G := g.map φ
  have hi : Function.Injective φ := Int.cast_injective
  have he : F.natDegree = f.natDegree := natDegree_map_eq_of_injective hi f
  have hd : G.natDegree ≤ r := (natDegree_map_eq_of_injective hi g).le.trans hg
  have hx := resultant_eq_prod_eval F G r hd (IsAlgClosed.splits F)
  rw [he] at hx
  have hz := resultant_map_map f g f.natDegree r φ
  let R := f.resultant g f.natDegree r
  have hR : (R : ℂ) = F.leadingCoeff ^ r * (F.roots.map (fun z => eval z G)).prod :=
    hz.symm.trans hx
  obtain ⟨s,hroot⟩ := Multiset.exists_cons_of_mem ht
  change F.roots = t ::ₘ s at hroot
  have hc : f.natDegree = s.card + 1 := by
    rw [← he,(IsAlgClosed.splits F).natDegree_eq_card_roots,hroot,Multiset.card_cons]
  rw [hroot,Multiset.map_cons,Multiset.prod_cons] at hR
  obtain ⟨hp,hb⟩ := other_roots (fun z => eval z G) hM s
    (fun z h => hn z (by change z ∈ F.roots; rw [hroot]; exact Multiset.mem_cons_of_mem h))
  have hne : R ≠ 0 := by
    intro hh
    rw [hh,Int.cast_zero] at hR
    exact (mul_ne_zero (pow_ne_zero _ hl) (mul_ne_zero (hn t ht).1 hp)) hR.symm
  have h₁ : 1 ≤ ‖(R : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  rw [hR,norm_mul,norm_pow,norm_mul] at h₁
  refine (le_mul_of_one_le_right (sq_nonneg T) h₁).trans ?_
  rw [hc,pow_succ']
  change T ^ 2 * ‖eval t G‖ ≤ K * M at hs
  calc
    _ = ‖F.leadingCoeff‖ ^ r * (T ^ 2 * ‖eval t G‖) *
        ‖(s.map fun z => eval z G).prod‖ := by ring
    _ ≤ ‖F.leadingCoeff‖ ^ r * (K * M) * M ^ s.card := by gcongr
    _ = _ := by unfold F φ; ring


theorem conjugate {B D E z : ℂ} {w : ℝ} (hw : 0 ≤ w)
    (hb : ‖B‖ ≤ w ^ 2) (hd : ‖D‖ ≤ w) (he : ‖E‖ ≤ w) (hz : ‖z‖ ≤ 4) :
    ‖reciprocal B D E z‖ ≤ 1000 * w ^ 2 := by
  have h₁ : ‖z ^ 2 - 1‖ ≤ 17 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow,norm_one]
    nlinarith [norm_nonneg z]
  have h₂ : ‖z * D - E‖ ≤ 5 * w := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul hz hd (norm_nonneg D) (by norm_num)]
  have h₃ : ‖D - z * E‖ ≤ 5 * w := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul hz he (norm_nonneg E) (by norm_num)]
  unfold reciprocal
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc
    _ ≤ w ^ 2 * 17 ^ 2 + 6 * 4 * (5 * w) * (5 * w) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg w]

theorem gain {T K w L : ℝ} {e : ℕ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (ha : L ≤ 4 ^ e) (hk : K ≤ 16 ^ e)
    (h : T ^ 2 ≤ L ^ 4 * K * (1000 * w ^ 2) ^ e) :
    T ≤ (2048 * w) ^ e := by
  suffices hh : T ^ 2 ≤ ((2048 * w) ^ e) ^ 2 by nlinarith [show 0 ≤ (2048 * w) ^ e by positivity]
  refine h.trans ?_
  calc
    _ ≤ (4 ^ e) ^ 4 * 16 ^ e * (1000 * w ^ 2) ^ e := by gcongr
    _ = (4 ^ 4 * 16 * (1000 * w ^ 2)) ^ e := by
      rw [← pow_mul,mul_comm e, pow_mul]; simp only [mul_pow]
    _ ≤ ((2048 * w) ^ 2) ^ e := by gcongr; nlinarith [sq_nonneg w]
    _ = _ := by rw [← pow_mul,← pow_mul,mul_comm 2 e]

theorem height (f : ℤ[X]) {B D E : ℤ} {t : ℂ} {T K w : ℝ}
    (hw : 0 ≤ w) (hK : 0 ≤ K)
    (hb : ‖(B : ℂ)‖ ≤ w ^ 2) (hd : ‖(D : ℂ)‖ ≤ w) (he : ‖(E : ℂ)‖ ≤ w)
    (hl : (f.map (Int.castRingHom ℂ)).leadingCoeff ≠ 0)
    (ha : ‖(f.map (Int.castRingHom ℂ)).leadingCoeff‖ ≤ 4 ^ f.natDegree)
    (hk : K ≤ 16 ^ f.natDegree) (ht : t ∈ (f.map (Int.castRingHom ℂ)).roots)
    (hn : ∀ z ∈ (f.map (Int.castRingHom ℂ)).roots,
      reciprocal (B : ℂ) D E z ≠ 0 ∧ ‖z‖ ≤ 4)
    (hs : T ^ 2 * ‖reciprocal (B : ℂ) D E t‖ ≤ 1000 * K * w ^ 2) :
    T ≤ (2048 * w) ^ f.natDegree := by
  apply gain hw hK (norm_nonneg _) ha hk
  refine lower_bound f (poly B D E) (by positivity) hK (degree B D E) hl ht ?_ ?_
  · intro z hz
    rw [evaluate]
    exact ⟨(hn z hz).1,conjugate hw hb hd he (hn z hz).2⟩
  · rw [evaluate]
    linarith

end Erdos677.PrimalNorm
