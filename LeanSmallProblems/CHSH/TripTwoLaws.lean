module
public import LeanSmallProblems.CHSH.TripTransfer

/-! # The full block inequality for independent isotropic receiver laws -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Trip.W

open scoped RealInnerProductSpace
open CHSH.Quantum
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]
  {μ : I → ℝ} {n : I → Vec} (G : Game H n)

variable {ν : I → ℝ}

omit [Fintype I] in
theorem Game.polar_cross (i j : I) (u v : H) :
    2 * ⟪n i, n j⟫ * ⟪G.B i u, G.C j v⟫ =
    ⟪G.A i (G.B i u), G.A j (G.C j v)⟫+
    ⟪G.A i (G.B i v), G.A j (G.C j u)⟫ := by
  have h := G.pair i j
  have e := h.cross (u + v)
  have s : ⟪G.B i v, G.C j u⟫ = ⟪G.B i u, G.C j v⟫ := by
    rw [h.hb.symm, h.bc u, ← h.hc.symm, real_inner_comm]
  simp only [map_add, inner_add_left, inner_add_right, h.cross, s] at e
  linarith only [e]

theorem Game.paired_laws (μ ν : I → ℝ) (u v : H) :
    2 * innerW μ (fun i => G.B i u) (action ν (T n) fun j => G.C j v) =
      3 * (⟪G.aggregate μ G.B u, G.aggregate ν G.C v⟫ +
        ⟪G.aggregate ν G.C u, G.aggregate μ G.B v⟫) := by
  rw [real_inner_comm (G.aggregate μ G.B v)]
  simp only [innerW, action, agg]
  simp only [EV_left]
  simp only [EV_right, real_inner_smul_right, ← E_l, ← E_add]
  exact E_congr fun i => E_congr fun j => by
    rw [T]
    linarith only [G.polar_cross i j u v]

theorem block_form (L : Law μ n) {x y z : I → H}
    {r s d a b : ℝ}
    (hx : innerW μ x x ≤ r) (hy : innerW μ y y ≤ s) (hz : innerW μ z z = d)
    (e : innerW μ z x + innerW μ z y = d)
    (h : 2 * innerW μ x y = 3 * (a + b)) :
    d ≤ r + s + 3 * (a + b) := by
  have p : 0 ≤ innerW μ (fun i => x i + y i - z i) (fun i => x i + y i - z i) :=
    E_nn L fun _ => real_inner_self_nonneg
  simp only [innerW, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, E_add, E_sub,
    real_inner_comm (x _) (y _), real_inner_comm (z _) (x _), real_inner_comm (z _) (y _)]
    at hx hy hz e h p
  linarith only [hx, hy, hz, e, h, p]

theorem Game.operator_block (L : Law μ n) (K : Law ν n) (F : Isotropic μ n)
    (P : Isotropic ν n) :
    Block.Law (G.aggregate μ G.B) (G.aggregate ν G.C) := by
  refine ⟨G.agg_symm μ (D := G.B) (fun i => ?_),
    G.agg_symm ν (D := G.C) (fun i => ?_), ?_⟩
  · have h := G.pair i i
    exact Tight.product h.ha h.hb h.ab
  · have h := G.pair i i
    exact Tight.product h.ha h.hc h.ac
  intro u v
  let a := G.aggregate μ G.B u + G.aggregate ν G.C v
  let z := fun i => G.A i a
  let x := fun i => G.B i u
  let y := fun i => G.C i v
  have hz : innerW μ z z = ⟪a, a⟫ := by simp only [innerW, z, G.ref_iso L, E_const L]
  have hx : innerW μ x x ≤ ⟪u, u⟫ :=
    (E_mono L fun i => (G.pair i i).hb.bound u).trans_eq (E_const L _)
  have hy : innerW ν y y ≤ ⟪v, v⟫ :=
    (E_mono K fun i => (G.pair i i).hc.bound v).trans_eq (E_const K _)
  have eq : innerW μ z x + innerW μ z (action ν (T n) y) = ⟪a, a⟫ := by
    dsimp only [z, x, y]
    rw [action_flip (t_proj F), G.reconstructA L F, G.agg_spin, G.agg_spin, ← inner_add_right]
  have h := block_form L hx ((action_bound (t_proj F) (t_proj P) K y).trans hy)
    hz eq (G.paired_laws μ ν u v)
  simp only [a, inner_add_left, inner_add_right, real_inner_comm (G.aggregate μ G.B u)
    (G.aggregate ν G.C v)] at h
  rw [Block.Q]
  linarith only [h]

end CHSH.Trip.W
