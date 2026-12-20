module

public import LeanSmallProblems.CHSH.Joint

/-! # A two-receiver obstruction in every ambient direction space -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace CHSH.Quantum.Joint
open Spin

/-- TV distance of a probability law with diagonal masses x,y from the
fair shared bit. The target has no mass outside these two points. -/
def miss (x y : ℝ) := 1 - (min (1/2) x + min (1/2) y)

private lemma half_gap (t : ℝ) (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) :
    √2 - 1 ≤ miss (t ^ 2) ((1 - t) ^ 2) := by
  have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have v := Real.sqrt_nonneg 2
  have u : √2 ≤ 2 := by nlinarith
  have w : 1 ≤ √2 := by nlinarith
  unfold miss
  have y := min_le_right (1 / 2 : ℝ) ((1 - t)^2)
  by_cases a : t ≤ √2 / 2
  · nlinarith only [h, y, min_le_right (1 / 2 : ℝ) (t ^ 2),
      mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ √2 / 2 + t - 1 by linarith)]
  · nlinarith only [h, y, min_le_left (1 / 2 : ℝ) (t ^ 2),
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge a)) (show 0 ≤ 2 - t - √2 / 2 by linarith)]

theorem product_gap {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    √2 - 1 ≤ miss (p * q) ((1-p) * (1-q)) := by
  let t := (p + q) / 2
  have ht : 0 ≤ t := by unfold t; linarith [hp.1, hq.1]
  have hi : t ≤ 1 := by unfold t; linarith [hp.2, hq.2]
  have a : p * q ≤ t^2 := by unfold t; nlinarith [sq_nonneg (p-q)]
  have b : (1-p) * (1-q) ≤ (1-t)^2 := by unfold t; nlinarith [sq_nonneg (p-q)]
  apply le_trans (b := miss (t^2) ((1-t)^2))
  · rcases le_total (1/2) t with h|h
    · exact half_gap t h hi
    have g := half_gap (1-t) (by linarith) (by linarith)
    rw [sub_sub_cancel, miss, add_comm] at g
    exact g
  exact sub_le_sub_left (add_le_add (min_le_min le_rfl a) (min_le_min le_rfl b)) _

theorem product_attains :
    miss ((√2 / 2) * (√2 / 2)) ((1-√2 / 2) * (1-√2 / 2)) = √2 - 1 := by
  have h : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have v := Real.sqrt_nonneg 2
  have w : 1 ≤ √2 := by nlinarith
  rw [miss, min_eq_left (by nlinarith), min_eq_right (by nlinarith)]
  ring_nf
  linarith

universe u
variable {E : Type u} {H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev twoOwners : Bool → Bool := id

def diag (s : Strategy E H twoOwners) (b : Bool) :=
  law s none [(false,b),(true,b)]

lemma independent (s : Strategy E H twoOwners) (hs : s.single) (b : Bool) :
    diag s b = law s none [(false,b)] * law s none [(true,b)] := by
  obtain ⟨k,hk⟩ := hs
  by_cases h : k = ↑(twoOwners false)
  · have ne : k ≠ ↑(twoOwners true) := fun e =>
      Bool.false_ne_true (OnePoint.coe_injective (h.symm.trans e))
    obtain ⟨c,_,hc⟩ := hk true ne
    simp only [diag, law, test, word, effect_scalar hc, map_smul, real_inner_smul_right, s.unit]
    ring
  · obtain ⟨c,_,hc⟩ := hk false h
    simp only [diag, law, test, word, effect_scalar hc, real_inner_smul_right, s.unit]
    ring

theorem compressed_gap (s : Strategy E H twoOwners) (hs : s.single) :
    √2 - 1 ≤ miss (diag s true) (diag s false) := by
  have prob (j : Bool) : law s none [(j,true)] ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_le.mp (bias_bound s j)
    rw [singleton]
    simp only [eps, ↓reduceIte, Set.mem_Icc]
    constructor <;> linarith [h.1, h.2]
  have neg (j : Bool) : law s none [(j,false)] = 1 - law s none [(j,true)] := by
    rw [singleton, singleton]
    simp [eps]
    ring
  rw [independent s hs true, independent s hs false, neg, neg]
  exact product_gap (prob _) (prob _)

def mirror (s : Bell E H) {x : E} (hx : ⟪x, x⟫ = 1) : Strategy E H twoOwners :=
  ⟨s.A, fun _ => s.C x, s.w, s.unit, s.ha, fun _ => cliff_obs s.hc hx.le,
    fun _ y => s.ac y x, fun _ _ _ _ => rfl⟩

lemma mirrored (s : Bell E H) {x : E} (hx : ⟪x, x⟫ = 1) (b : Bool) :
    diag (mirror s hx) b = 1/2 := by
  have h : ⟪s.w, s.C x s.w⟫ = 0 := by rw [s.same, real_inner_comm, s.mean]
  have v : ⟪s.w, s.C x (s.C x s.w)⟫ = 1 := by
    rw [← s.hc.sym x, s.same, s.gram, hx]
  simp only [diag, law, test, word, mirror, effect, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_add, map_smul, real_inner_smul_right, inner_add_right, h, v, s.unit]
  have hb : eps b ^ 2 = 1 := by simp [eps]
  linarith

theorem impossible {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (U : Set E) (s : Bell E H) {x : E} (hx : ⟪x, x⟫ = 1)
    (q : Strategy E K twoOwners) (hs : q.single) : ¬ Same U (mirror s hx) q := by
  intro he
  have hd (b : Bool) : diag q b = 1/2 :=
    (he none (by trivial) [(false,b),(true,b)] (by simp [Valid, twoOwners])).symm.trans
      (mirrored s hx b)
  have g := compressed_gap q hs
  rw [hd, hd, miss, min_self] at g
  nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

theorem witness (U : Set E) {x : E} (hx : ⟪x, x⟫ = 1) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (s : Strategy E H twoOwners), ¬ ∃ q : Strategy E H twoOwners, q.single ∧ Same U s q := by
  obtain ⟨K,g,sp,⟨s⟩⟩ := Limit.fullBell E
  exact ⟨K,g,sp,mirror s hx,fun ⟨q,hs,he⟩ => impossible U s hx q hs he⟩

end CHSH.Quantum.Joint
