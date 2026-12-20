module

public import LeanSmallProblems.CHSH.Sector

/-!
# Arbitrary families in a quadrant: commuting models and a single pure pair
-/

@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Plane

universe h
variable {E I : Type*} {o : E → I} {N : E → Ray} {T : E → ℝ}
  {H : Type h} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure Test (H : Type h) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (o : E → I) where
  w : H
  hw : ⟪w, w⟫ = 1
  Z : Op H
  X : Op H
  hz : Observable Z
  hx : Observable X
  zz : ∀ y, Z (Z y) = y
  xx : ∀ y, X (X y) = y
  anti : ∀ y, Z (X y) = -X (Z y)
  B : E → Op H
  hb : ∀ e, Observable (B e)
  zb : ∀ e, Function.Commute Z (B e)
  xb : ∀ e, Function.Commute X (B e)
  bc : ∀ e f, o e ≠ o f → Function.Commute (B e) (B f)

def Test.value (m : Test H o) (e : E) (n : Ray) :=
  ⟪dir (m.Z m.w) (m.X m.w) n.z n.x, m.B e m.w⟫

def Tiny (m : Test Q o) := m.Z = alice 1 0 ∧ m.X = alice 0 1 ∧
  ∃ S : Set I, S.Subsingleton ∧ ∀ e, Local (o e ∈ S) (m.B e)

def Works (o : E → I) (N : E → Ray) (T : E → ℝ) (A : Set I) :=
  ∃ (H : Type h) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (m : Test H o), ∀ e, o e ∈ A → m.value e (N e) = T e

def Compressed (o : E → I) (N : E → Ray) (T : E → ℝ) :=
  ∃ m : Test Q o, Tiny m ∧ ∀ e, m.value e (N e) = T e

lemma Test.bounded (m : Test H o) (e : E) (n : Ray) : m.value e n ^ 2 ≤ 1 := by
  have r : ⟪m.Z m.w, m.X m.w⟫ = 0 := by
    have a : ⟪m.Z m.w, m.X m.w⟫ = -⟪m.X m.w, m.Z m.w⟫ := by
      rw [m.hz.symm, m.anti, inner_neg_right, ← m.hx.symm]
    rw [real_inner_comm (m.Z m.w)] at a
    linarith
  refine (bound _ _ (((m.hb e).bound m.w).trans_eq m.hw)).trans ?_
  simp only [dir, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (m.Z m.w) (m.X m.w), r, m.hz.symm m.w (m.Z m.w),
    m.hx.symm m.w (m.X m.w), m.zz, m.xx, m.hw]
  linarith [n.unit]

theorem pairs_matrix (h : ∀ i j, Works.{h} o N T {i, j}) : PairMatrix o N T := by
  constructor
  · intro e
    obtain ⟨H, inst, sp, hs, m, g⟩ := h (o e) (o e)
    rw [← g e (by simp)]
    exact m.bounded e (N e)
  intro i j ne
  obtain ⟨H, inst, sp, hs, m, g⟩ := h i j
  obtain ⟨a, b, c, he, f, k⟩ := necessary m.w m.hw m.Z m.X m.hz m.hx m.zz m.xx m.anti
    (fun e : {e // o e = i} => m.B e.val) (fun e : {e // o e = j} => m.B e.val)
    (fun e => m.hb e.val) (fun e => m.hb e.val)
    (fun e => m.zb e.val) (fun e => m.xb e.val)
    (fun e => m.zb e.val) (fun e => m.xb e.val)
    (fun e d => m.bc _ _ (by rw [e.property, d.property]; exact ne))
  refine ⟨a, b, c, he, ?_, ?_⟩
  · intro e hi
    rw [← g e (by simp [hi])]
    exact f ⟨e, hi⟩ _ _
  · intro e hj
    rw [← g e (by simp [hj])]
    exact (k ⟨e, hj⟩ _ _).trans_eq (N e).unit

lemma purification {u v : ℝ} (hd : Disk u v) :
    ∃ w : Q, ⟪w, w⟫ = 1 ∧ ∀ n : Ray,
      Radius w (dir (alice 1 0 w) (alice 0 1 w) n.z n.x)
        (proj n u v ^ 2) (1 - det n u v ^ 2) := by
  let a := √((1 + u) / 2)
  have ha : a ^ 2 = (1 + u) / 2 := Real.sq_sqrt (by linarith [hd.1])
  have hp : 0 < 2 * a := mul_pos zero_lt_two (Real.sqrt_pos.mpr (by linarith [hd.1]))
  let b := v / (2 * a)
  have hb : 2 * a * b = v := mul_div_cancel₀ _ hp.ne'
  have hc : 0 ≤ 1 - a ^ 2 - b ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * a ^ 2 by nlinarith [hd.1])
    have ha' := congrArg (fun x : ℝ => x ^ 2) ha
    have hb' := congrArg (fun x : ℝ => x ^ 2) hb
    linarith [ha', hb', hd.2.2]
  let c := √(1 - a ^ 2 - b ^ 2)
  have he : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by unfold c; rw [Real.sq_sqrt hc]; ring
  refine ⟨ket a 0 b c, ?_, fun n => ?_⟩
  · rw [dot]
    simp only [ket0, ket1, ket2, ket3]
    linarith
  have hu : u = a ^ 2 - b ^ 2 - c ^ 2 := by linarith
  rw [hu, ← hb]
  refine ⟨?_, n.z * (a ^ 2 - b ^ 2 + c ^ 2) + n.x * (2 * a * b),
    n.z * (-2 * b * c) + n.x * (2 * a * c), ?_, ?_⟩
  · rw [dot]
    simp [dir, alice, proj]
    ring
  · unfold det
    have hh : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 = 1 := by rw [he]; norm_num
    linear_combination (n.z ^ 2 + n.x ^ 2) * hh + n.unit
  · intro s d
    rw [dot]
    simp [dir, alice, bob]
    ring

theorem realize (h : Branch o N T) : Compressed o N T := by
  obtain ⟨u, v, hd, S, hs, g, f⟩ := h
  obtain ⟨w, hw, r⟩ := purification hd
  choose B hb hab hl ht using fun e =>
    response (flag := o e ∈ S) (y := T e) (r (N e))
      (le_sub_iff_add_le.mpr (g e)) (f e)
  have hz : ∀ y, alice 1 0 (alice 1 0 y) = y := by
    intro y; apply ext4 <;> simp [alice]
  have hx : ∀ y, alice 0 1 (alice 0 1 y) = y := by
    intro y; apply ext4 <;> simp [alice]
  have ha : ∀ y, alice 1 0 (alice 0 1 y) = -alice 0 1 (alice 1 0 y) := by
    intro y; apply ext4 <;> simp [alice]
  let m : Test Q o := ⟨w, hw, alice 1 0, alice 0 1, alice_obs (by norm_num),
    alice_obs (by norm_num), hz, hx, ha, B, hb, fun e => hab e 1 0, fun e => hab e 0 1,
    fun e d ne => CHSH.Quantum.separate hs ne (hl e) (hl d)⟩
  refine ⟨m, ⟨rfl, rfl, S, hs, hl⟩, fun e => ?_⟩
  rw [← ht e, ← (hb e).symm, real_inner_comm]
  rfl

theorem compress (p : ∀ e, (N e).Pos) (h : ∀ i j, Works.{h} o N T {i, j}) :
    Compressed o N T := realize (glue p (pairs_matrix h))

theorem Compressed.works (h : Compressed o N T) (A : Set I) : Works.{0} o N T A := by
  obtain ⟨m, _, hm⟩ := h
  exact ⟨Q, inferInstance, inferInstance, inferInstance, m, fun e _ => hm e⟩

theorem pairs_iff (p : ∀ e, (N e).Pos) :
    Works.{0} o N T univ ↔ ∀ i j, Works.{0} o N T {i, j} := by
  constructor
  · rintro ⟨H, g, sp, hc, m, h⟩ i j
    exact ⟨H, g, sp, hc, m, fun e _ => h e trivial⟩
  · exact fun h => (compress p h).works _

end CHSH.Quantum.Plane
