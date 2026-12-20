module

public import LeanSmallProblems.CHSH.PlaneThree

/-! # Sharpness of the angular criterion via equality in the projection bound -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace CHSH.Quantum.Plane

variable {E I D : Type*} {N : E → Ray} {o : D → I}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def τ := √(1 / 2)
lemma tau_sq : τ ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

def wedge (n m : Ray) := n.z * m.x - n.x * m.z

lemma third (h : ¬ Fits N) (p q : Ray) :
    ∃ i, wedge p (N i) ≠ 0 ∧ wedge q (N i) ≠ 0 := by
  let a := p.z * q.z - p.x * q.x
  let b := p.z * q.x + p.x * q.z
  have e : a ^ 2 + b ^ 2 = 1 := by
    unfold a b
    linear_combination (q.z ^ 2 + q.x ^ 2) * p.unit + q.unit
  by_contra! k
  have id (i) : form a b (N i) = p.z * q.z + p.x * q.x := by
    have r : wedge p (N i) * wedge q (N i) = 0 := by
      by_cases g : wedge p (N i) = 0
      · exact mul_eq_zero_of_left g _
      · exact mul_eq_zero_of_right _ (k i g)
    unfold wedge at r
    unfold form a b
    linear_combination (p.z * q.z + p.x * q.x) * (N i).unit - 2 * r
  apply h
  rw [fits_iff]
  rcases le_total 0 (p.z * q.z + p.x * q.x) with g | g
  · exact ⟨a, b, by nlinarith [sq_nonneg a], fun i => (id i).symm ▸ g⟩
  · refine ⟨-a, -b, by nlinarith [sq_nonneg a], fun i => ?_⟩
    have hi := id i
    unfold form at *
    linarith

lemma isotropic (h : ¬ Fits N) {a b c : ℝ}
    (hl : ∀ i, 1 / 2 ≤ quad a b c (N i).z (N i).x)
    (hr : ∀ i, quad a b c (N i).x (-(N i).z) ≤ 1 / 2) :
    ∀ z x, quad a b c z x = (z ^ 2 + x ^ 2) / 2 := by
  have hz : ¬ 0 < (a - c) ^ 2 + (2 * b) ^ 2 := by
    intro hp
    apply h
    refine fits_iff.mpr ⟨a - c, 2 * b, hp, fun i => ?_⟩
    unfold form
    have g := (hr i).trans (hl i)
    unfold quad at g
    linarith
  have d : a = c := by nlinarith [sq_nonneg (2 * b)]
  have f : b = 0 := by nlinarith [sq_nonneg (a - c)]
  obtain ⟨i, _⟩ := third h ⟨1, 0, by norm_num⟩ ⟨1, 0, by norm_num⟩
  subst c b
  have u := hl i
  have v := hr i
  unfold quad at u v
  have k := congrArg (fun x : ℝ => a * x) (N i).unit
  have eq : a = 1 / 2 := by linarith
  intro z x
  rw [eq]
  unfold quad
  ring

lemma reflection {B : Op H} (hb : Observable B) (w : H) (eq : ⟪B w, B w⟫ = ⟪w, w⟫) :
    B (B w) = w := by
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, ← hb.symm w (B w),
    hb.symm (B w) w]
  have h := hb.bound (B w)
  exact le_antisymm (by linarith) (by
    have g := real_inner_self_nonneg (x := B (B w) - w)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, ← hb.symm w (B w),
      hb.symm (B w) w] at g
    exact g)

lemma independent (u v : H)
    (iso : ∀ z x, ⟪dir u v z x, dir u v z x⟫ = (z ^ 2 + x ^ 2) / 2)
    {n m : Ray} (ne : wedge n m ≠ 0) {s : ℝ}
    (e : dir u v m.z m.x = s • dir u v n.z n.x) : False := by
  have h : dir u v (m.z - s * n.z) (m.x - s * n.x) = 0 := by
    rw [show dir u v (m.z - s * n.z) (m.x - s * n.x) =
      dir u v m.z m.x - s • dir u v n.z n.x by unfold dir; module, e, sub_self]
  have k := iso (m.z - s * n.z) (m.x - s * n.x)
  rw [h, inner_zero_left] at k
  have a : m.z = s * n.z := by nlinarith [sq_nonneg (m.x - s * n.x)]
  have b : m.x = s * n.x := by nlinarith [sq_nonneg (m.z - s * n.z)]
  apply ne
  unfold wedge
  rw [a, b]
  ring

lemma commuting_obstruction (h : ¬ Fits N) (w u v : H) (B : E → Op H)
    (iso : ∀ z x, ⟪dir u v z x, dir u v z x⟫ = (z ^ 2 + x ^ 2) / 2)
    (eq : ∀ i, dir u v (N i).z (N i).x = τ • B i w)
    (inv : ∀ i, B i (B i w) = w)
    (comm : ∀ i j, Function.Commute (B i) (B j)) : False := by
  obtain ⟨i, _⟩ := third h ⟨1, 0, by norm_num⟩ ⟨1, 0, by norm_num⟩
  obtain ⟨j, hj, _⟩ := third h (N i) (N i)
  obtain ⟨k, hk, hk'⟩ := third h (N i) (N j)
  let d := wedge (N i) (N j)
  let a := -wedge (N j) (N k)
  let b := wedge (N i) (N k)
  have rel : d • B k w = a • B i w + b • B j w := by
    suffices he : τ • (d • B k w) = τ • (a • B i w + b • B j w) by
      have nz : τ ≠ 0 := by nlinarith [tau_sq]
      simpa only [inv_smul_smul₀ nz] using congrArg (fun v : H => τ⁻¹ • v) he
    rw [smul_add, smul_comm τ d, smul_comm τ a, smul_comm τ b, ← eq, ← eq, ← eq]
    unfold dir d a b wedge
    module
  have move (l : E) : d • B l (B k w) = a • B l (B i w) + b • B l (B j w) := by
    simpa only [map_smul, map_add] using congrArg (B l) rel
  have mi := move i
  have mj := move j
  have mk := move k
  rw [inv, comm k i, comm k j] at mk
  rw [inv] at mi
  rw [inv, comm j i] at mj
  have id : (2 * a * b) • B i (B j w) = (d ^ 2 - a ^ 2 - b ^ 2) • w := by
    calc
      _ = d • (a • B i (B k w) + b • B j (B k w)) - (a ^ 2 + b ^ 2) • w := by
        rw [smul_add, smul_comm d a, smul_comm d b, mi, mj]
        module
      _ = _ := by rw [← mk]; module
  have hp : 2 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (neg_ne_zero.mpr hk')) hk
  have bi := congrArg (B i) id
  simp only [map_smul, comm i j (B i w), inv, comm i j w] at bi
  apply independent u v iso hj (s := (2 * a * b)⁻¹ * (d ^ 2 - a ^ 2 - b ^ 2))
  rw [eq j, eq i, smul_comm _ τ, mul_smul, ← bi, inv_smul_smul₀ hp]


/-- At the common cloning threshold, even one internally commuting family
forces the axes to lie in a closed right angle. -/
theorem rigidity [CompleteSpace H] (m : Test H o) (f g : E → D)
    (hf : ∀ i, m.value (f i) (N i) = τ) (hg : ∀ i, m.value (g i) (N i) = τ)
    (cross : ∀ i j, o (f i) ≠ o (g j))
    (comm : ∀ i j, Function.Commute (m.B (f i)) (m.B (f j))) : Fits N := by
  obtain ⟨a, b, c, _, l, r, u, v, he, hp⟩ := necessary_full m.w m.hw m.Z m.X
    m.hz m.hx m.zz m.xx m.anti (fun i => m.B (f i)) (fun i => m.B (g i))
    (fun i => m.hb _) (fun i => m.hb _) (fun i => m.zb _) (fun i => m.xb _)
    (fun i => m.zb _) (fun i => m.xb _) (fun i j => m.bc _ _ (cross i j))
  by_contra h
  have iso (z x) : ⟪dir u v z x, dir u v z x⟫ = (z ^ 2 + x ^ 2) / 2 := by
    rw [he]
    refine isotropic h (fun i => ?_) (fun i => ?_) z x
    · rw [← tau_sq, ← hf i]
      exact l i _ _
    · have e := r i (N i).z (N i).x
      change m.value (g i) (N i) ^ 2 + _ ≤ _ at e
      rw [hg, tau_sq, (N i).unit] at e
      linarith
  have sat (i) : dir u v (N i).z (N i).x = τ • m.B (f i) m.w ∧
      ⟪m.B (f i) m.w, m.B (f i) m.w⟫ = ⟪m.w, m.w⟫ := by
    let y := dir u v (N i).z (N i).x
    let w := m.B (f i) m.w
    have ey : ⟪y, y⟫ = 1 / 2 := by unfold y; rw [iso, (N i).unit]
    have ew : ⟪w, w⟫ ≤ 1 := ((m.hb _).bound _).trans_eq m.hw
    have k : ⟪y, w⟫ = τ := (hp i _ _).trans (hf i)
    have id : ⟪y - τ • w, y - τ • w⟫ = (1 - ⟪w, w⟫) * (-1 / 2) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm y w, ey, k]
      linarith only [tau_sq, congrArg (fun x : ℝ => x * ⟪w, w⟫) tau_sq]
    have z := real_inner_self_nonneg (x := y - τ • w)
    refine ⟨sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp ?_), ?_⟩
    · change ⟪y - τ • w, y - τ • w⟫ = 0
      linarith
    · change ⟪w, w⟫ = _
      linarith [m.hw]
  exact commuting_obstruction h m.w u v (fun i => m.B (f i)) iso (fun i => (sat i).1)
    (fun i => reflection (m.hb _) m.w (sat i).2) comm

def repeatAxes (N : E → Ray) : Bool × E → Ray := fun d => N d.2

theorem clone (o : D → Bool) (M : D → Ray) :
    Works.{0} o M (fun _ => τ) univ := by
  apply matrix_iff.mpr
  refine ⟨1 / 2, 0, 1 / 2, ?_, fun e _ => ?_, fun e _ => ?_⟩
  · intro z x
    unfold quad
    constructor <;> nlinarith [sq_nonneg z, sq_nonneg x]
  · unfold quad
    linarith [(M e).unit, tau_sq]
  · unfold quad
    linarith [(M e).unit, tau_sq]

theorem fits_of_single (m : Single Prod.fst (repeatAxes N) (fun _ => τ)) : Fits N := by
  obtain ⟨m, _, ⟨S, hs, hl⟩, hv⟩ := m
  have ne : ∃ b : Bool, b ∉ S := by
    by_contra! k
    exact Bool.false_ne_true (hs (k false) (k true))
  obtain ⟨b, hb⟩ := ne
  refine rigidity m (fun i => (b, i)) (fun i => (!b, i))
    (fun i => hv _) (fun i => hv _) (by simp) ?_
  intro i j
  obtain ⟨s, e⟩ := (hl (b, j)).resolve_left (fun k => hb k.1)
  rw [e]
  exact coin_comm _ _

theorem fits_of_joint (h : Works.{0} id (repeatAxes N) (fun _ => τ) univ) : Fits N := by
  obtain ⟨H, g, sp, hc, m, hv⟩ := h
  refine rigidity m (fun i => (false, i)) (fun i => (true, i))
    (fun i => hv _ trivial) (fun i => hv _ trivial) (by simp) ?_
  intro i j
  by_cases he : i = j
  · subst j
    exact fun _ => rfl
  · exact m.bc _ _ (by simp [he])

theorem clone_pairs (M : D → Ray) (i j : D) :
    Works.{0} id M (fun _ => τ) {i, j} := by
  classical
  let o := fun e => decide (e = i)
  obtain ⟨H, g, sp, hc, m, hv⟩ := clone o M
  let B := fun e => if e ∈ ({i, j} : Set D) then m.B e else (0 : Op H)
  have hb (e) : Observable (B e) := by
    unfold B
    split
    · exact m.hb _
    · exact ⟨by simp, fun _ => by simp⟩
  have cross (e f : D) (h : id e ≠ id f) : Function.Commute (B e) (B f) := by
    have ne : e ≠ f := h
    by_cases he : e ∈ ({i, j} : Set D)
    · by_cases hf : f ∈ ({i, j} : Set D)
      · simp only [B, he, hf, ite_true]
        apply m.bc
        simp only [mem_insert_iff, mem_singleton_iff] at he hf
        simp [o]
        grind
      · intro v
        simp only [B, hf, ite_false, LinearMap.zero_apply, map_zero]
    · intro v
      simp only [B, he, ite_false, LinearMap.zero_apply, map_zero]
  let m' : Test H id := ⟨m.w, m.hw, m.Z, m.X, m.hz, m.hx, m.zz, m.xx, m.anti, B, hb,
    fun e => by
      unfold B
      split
      · exact m.zb e
      · intro v; simp,
    fun e => by
      unfold B
      split
      · exact m.xb e
      · intro v; simp, cross⟩
  refine ⟨H, g, sp, hc, m', fun e he => ?_⟩
  have k : e ∈ ({i, j} : Set D) := he
  simpa only [Test.value, m', B, k, ite_true] using hv e trivial


lemma Fits.pull (h : Fits N) (f : D → E) : Fits (N ∘ f) := by
  obtain ⟨r, k⟩ := h
  exact ⟨r, fun i => k (f i)⟩

theorem Single.works {T : D → ℝ} {M : D → Ray} (h : Single o M T) (A : Set I) :
    Works.{0} o M T A := by
  obtain ⟨m, _, _, g⟩ := h
  exact ⟨Q, inferInstance, inferInstance, inferInstance, m, fun e _ => g e⟩

def PairwiseLaw (N : E → Ray) :=
  ∀ (D I : Type) (f : D → E) (o : D → I) (T : D → ℝ),
    (∀ i j, Works.{0} o (N ∘ f) T {i, j}) → Works.{0} o (N ∘ f) T univ

def CompressionLaw (N : E → Ray) :=
  ∀ (D I : Type) (f : D → E) (o : D → I) (T : D → ℝ),
    Works.{0} o (N ∘ f) T univ → Single o (N ∘ f) T

/-- The direction set may be infinite, and directions can be reused.
Each two-owner test can have its own Hilbert space and state. -/
theorem pairwise_iff {A : Type} {M : A → Ray} : PairwiseLaw M ↔ Fits M := by
  constructor
  · intro h
    exact fits_of_joint (h (Bool × A) _ Prod.snd id _ (clone_pairs (repeatAxes M)))
  · intro h D I f o T g
    exact (sector (h.pull f) g).works _

theorem compression_iff {A : Type} {M : A → Ray} : CompressionLaw M ↔ Fits M := by
  constructor
  · intro h
    exact fits_of_single (h (Bool × A) _ Prod.snd Prod.fst _ (clone _ (repeatAxes M)))
  · rintro h D I f o T ⟨H, g, sp, hc, m, hv⟩
    exact sector (h.pull f) (fun _ _ => ⟨H, g, sp, hc, m, fun e _ => hv e trivial⟩)

end CHSH.Quantum.Plane
