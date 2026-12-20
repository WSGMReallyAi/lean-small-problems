module

public import LeanSmallProblems.CHSH.SharedSwitch

/-! # Switching the active receiver on a binary cube

A table of depth n depends only on the first n bits. A spectator can
multiply both slices by the same sign or by opposite signs. The active
site can choose any two disk values, with the same spectator mask.
-/

@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Cube
open Complex
abbrev Input := ℕ → Bool
abbrev T := Input → ℂ
def tail (x : Input) : Input := fun j => x (j+1)
def bit (x : Input) : ℂ := if x 0 then 1 else -1
def up (u : T) : T := fun x => u (tail x)
def alt (u : T) : T := fun x => bit x * u (tail x)
def act (a b : ℂ) (u : T) : T := a • up u + b • alt u
def Disk (a b : ℂ) : Prop := ‖a+b‖ ≤ 1 ∧ ‖a-b‖ ≤ 1

def Mask : ℕ → Set T
  | 0 => {1, -1}
  | n+1 => up '' Mask n ∪ alt '' Mask n

def Atoms : ℕ → Set T
  | 0 => {u | ∃ z : ℂ, ‖z‖ ≤ 1 ∧ u = fun _ => z}
  | n+1 => (up '' Atoms n ∪ alt '' Atoms n) ∪
      {w | ∃ u ∈ Mask n, ∃ a b : ℂ, Disk a b ∧ w = act a b u}

def K (n : ℕ) := convexHull ℝ (Atoms n)
def S (n : ℕ) := convexHull ℝ (Mask n)

variable {n : ℕ} {u v w : T} {a b : ℂ} {r s : ℝ}

lemma lift_hull {A B : Set T} (f : T → T) (hf : ∀ z ∈ A, f z ∈ B)
    (hlin : ∀ (z y : T) (p q : ℝ), f (p • z + q • y) = p • f z + q • f y)
    (hu : u ∈ convexHull ℝ A) : f u ∈ convexHull ℝ B := by
  apply convexHull_min (t := f ⁻¹' convexHull ℝ B) _ _ hu
  · exact fun z hz => subset_convexHull ℝ B (hf z hz)
  · intro z hz y hy p q hp hq h
    change f (p • z + q • y) ∈ convexHull ℝ B
    rw [hlin]
    exact convex_convexHull ℝ _ hz hy hp hq h

lemma up_mix (z y : T) (p q : ℝ) : up (p • z + q • y) = p • up z + q • up y := rfl

lemma alt_mix (z y : T) (p q : ℝ) : alt (p • z + q • y) = p • alt z + q • alt y := by
  funext x
  simp [alt, Complex.real_smul]
  ring

lemma upS (h : u ∈ S n) : up u ∈ S (n+1) :=
  lift_hull up (fun z hz => by rw [Mask]; exact .inl ⟨z,hz,rfl⟩) up_mix h

lemma altS (h : u ∈ S n) : alt u ∈ S (n+1) :=
  lift_hull alt (fun z hz => by rw [Mask]; exact .inr ⟨z,hz,rfl⟩) alt_mix h

lemma upK (h : u ∈ K n) : up u ∈ K (n+1) :=
  lift_hull up (fun z hz => by rw [Atoms]; exact .inl (.inl ⟨z,hz,rfl⟩)) up_mix h

lemma altK (h : u ∈ K n) : alt u ∈ K (n+1) :=
  lift_hull alt (fun z hz => by rw [Atoms]; exact .inl (.inr ⟨z,hz,rfl⟩)) alt_mix h

lemma actK (h : u ∈ S n) (hd : Disk a b) : act a b u ∈ K (n+1) := by
  apply lift_hull (act a b) _ _ h
  · intro z hz
    rw [Atoms]
    exact .inr ⟨z,hz,a,b,hd,rfl⟩
  · intro z y p q
    funext x
    simp [act, up, alt, Complex.real_smul]
    ring

/-- Joint access to one cosine and one sine component. -/
def Link (n : ℕ) (u v : T) := ∀ a b : ℂ, Disk a b → a • u + b • v ∈ K n

lemma Disk.swap (h : Disk a b) : Disk b a := by
  unfold Disk
  rw [add_comm, norm_sub_rev]
  exact h

lemma Link.swap (h : Link n u v) : Link n v u := by
  intro a b hd
  rw [add_comm]
  exact h b a hd.swap

lemma Link.neg (h : Link n u v) : Link n u (-v) := by
  intro a b hd
  rw [smul_neg, ← neg_smul]
  apply h
  simpa [Disk, sub_eq_add_neg, and_comm] using hd

lemma Link.up (h : Link n u v) : Link (n+1) (Cube.up u) (Cube.up v) :=
  fun a b hd => upK (h a b hd)

lemma Link.alt (h : Link n u v) : Link (n+1) (Cube.alt u) (Cube.alt v) := by
  intro a b hd
  convert altK (h a b hd) using 1
  funext x
  simp [Cube.alt]
  ring

lemma Link.mix (hv : Link n u v) (hw : Link n u w)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r + s = 1) : Link n u (r • v + s • w) := by
  intro a b hd
  have heq : a • u + b • (r • v + s • w) =
      r • (a • u + b • v) + s • (a • u + b • w) := by
    funext x
    simp [Complex.real_smul]
    have h : (r : ℂ) + s = 1 := by exact_mod_cast he
    linear_combination -a * u x * h
  rw [heq]
  exact convex_convexHull ℝ _ (hv a b hd) (hw a b hd) hr hs he

lemma mask_neg (h : u ∈ Mask n) : -u ∈ Mask n := by
  induction n generalizing u with
  | zero =>
    rw [Mask] at *
    rcases h with rfl|h
    · exact .inr rfl
    · change u = -1 at h
      rw [h, neg_neg]
      exact .inl rfl
  | succ n ih =>
    rw [Mask] at *
    rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · exact .inl ⟨-v, ih hv, rfl⟩
    · exact .inr ⟨-v, ih hv, by funext x; simp [alt]⟩

lemma negS (h : u ∈ S n) : -u ∈ S n :=
  lift_hull (fun u => -u) (fun _ => mask_neg)
    (by intros; simp [smul_neg, add_comm]) h

def blend (r s : ℝ) (u v : T) : T :=
  if r+s = 0 then u else (r/(r+s)) • u + (s/(r+s)) • v

lemma blend_mem {P : T → Prop} (hu : P u) (_hv : P v)
    (hc : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p+q = 1 → P (p • u + q • v))
    (hr : 0 ≤ r) (hs : 0 ≤ s) : P (blend r s u v) := by
  unfold blend
  split
  · exact hu
  · exact hc _ _ (by positivity) (by positivity) (by rw [← add_div]; apply div_self; assumption)

lemma blend_eq (hr : 0 ≤ r) (hs : 0 ≤ s) (u v : T) :
    (r+s) • blend r s u v = r • u + s • v := by
  unfold blend
  split
  · have er : r = 0 := by linarith
    have es : s = 0 := by linarith
    simp [er,es]
  · rename_i h
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]

lemma blendS (hu : u ∈ S n) (hv : v ∈ S n) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    blend r s u v ∈ S n :=
  blend_mem (P := fun z => z ∈ S n) hu hv
    (fun _ _ ha hb hab => convex_convexHull ℝ _ hu hv ha hb hab) hr hs

lemma Link.blendR (hu : Link n w u) (hv : Link n w v) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Link n w (blend r s u v) :=
  blend_mem (P := Link n w) hu hv (fun _ _ => hu.mix hv) hr hs

def Step (p q : ℝ) (u : T) : T := act p (I * q) u
def wave : List (ℝ × ℝ) → T
  | [] => 1
  | (p,q) :: l => Step p q (wave l)

def eo : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (1,0)
  | (p,q) :: l => (p*(eo l).1+q*(eo l).2, p*(eo l).2+q*(eo l).1)

def Pos (l : List (ℝ × ℝ)) := ∀ x ∈ l, 0 ≤ x.1 ∧ 0 ≤ x.2

theorem factor {l : List (ℝ × ℝ)} (h : Pos l) :
    0 ≤ (eo l).1 ∧ 0 ≤ (eo l).2 ∧
    ∃ u ∈ S l.length, ∃ v ∈ S l.length, Link l.length u v ∧
      wave l = (eo l).1 • u + I • ((eo l).2 • v) := by
  induction l with
  | nil =>
    have h1 : (1 : T) ∈ S 0 := subset_convexHull ℝ _ (by rw [Mask]; exact .inl rfl)
    refine ⟨zero_le_one, le_rfl, 1, h1, 1, h1, ?_, by simp [wave,eo]⟩
    intro a b hd
    apply subset_convexHull ℝ (Atoms 0)
    rw [Atoms]
    exact ⟨a+b,hd.1, by funext x; simp⟩
  | cons pq l ih =>
    obtain ⟨p,q⟩ := pq
    obtain ⟨hp,hq⟩ : 0 ≤ p ∧ 0 ≤ q := h (p,q) (.head _)
    obtain ⟨he,ho,u,hu,v,hv,hl,hw⟩ := ih (fun z hz => h z (.tail _ hz))
    have pe := mul_nonneg hp he
    have po := mul_nonneg hp ho
    have qe := mul_nonneg hq he
    have qo := mul_nonneg hq ho
    have uu : Link (l.length+1) (up u) (alt u) := fun _ _ hd => actK hu hd
    have vv : Link (l.length+1) (up v) (alt v) := fun _ _ hd => actK hv hd
    rw [List.length_cons, eo, wave, hw]
    refine ⟨add_nonneg pe qo, add_nonneg po qe,
      _, blendS (upS hu) (negS (altS hv)) pe qo,
      _, blendS (upS hv) (altS hu) po qe, ?_, ?_⟩
    · have a := hl.up.blendR uu po qe
      have b := vv.neg.swap.blendR hl.alt.neg.swap po qe
      exact (a.swap.blendR b.swap pe qo).swap
    · dsimp only
      rw [blend_eq pe qo, blend_eq po qe]
      funext x
      simp [Step, act, alt, up, Complex.real_smul]
      ring_nf
      simp [I_sq]
      ring

def prepend (i : Bool) (x : Input) : Input
  | 0 => i
  | j+1 => x j

def cut (i : Bool) (u : T) : T := fun x => u (prepend i x)

/-- Evaluation of the multilinear extension at (z,...,z). -/
def W (z : ℂ) : ℕ → T → ℂ
  | 0, u => u (fun _ => true)
  | n+1, u => ((1+z)*W z n (cut true u)+(1-z)*W z n (cut false u))/2

lemma W_lin (z : ℂ) (n : ℕ) (a b : ℂ) (u v : T) :
    W z n (a • u + b • v) = a * W z n u + b * W z n v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    have e (i : Bool) : cut i (a • u + b • v) = a • cut i u + b • cut i v := rfl
    rw [W, e, e, ih, ih, W, W]
    ring

lemma W_up (z : ℂ) (u : T) : W z (n+1) (up u) = W z n u := by
  rw [W, show cut true (up u) = u from rfl, show cut false (up u) = u from rfl]
  ring

lemma W_alt (z : ℂ) (u : T) : W z (n+1) (alt u) = z * W z n u := by
  have h : W z n (-u) = -W z n u := by
    simpa using W_lin z n (-1) 0 u u
  rw [W, show cut true (alt u) = u by funext x; change 1 * u x = _; ring,
    show cut false (alt u) = -u by funext x; change -1 * u x = -u x; ring, h]
  ring

lemma W_act (z a b : ℂ) (u : T) :
    W z (n+1) (act a b u) = (a+z*b) * W z n u := by
  rw [act, W_lin, W_up, W_alt]
  ring

lemma W_mask {z : ℂ} (hz : normSq z = 1) (h : u ∈ Mask n) :
    normSq (W z n u) = 1 := by
  induction n generalizing u with
  | zero =>
    rw [Mask] at h
    rcases h with rfl|h
    · simp [W]
    · change u = -1 at h
      simp [W,h]
  | succ n ih =>
    rw [Mask] at h
    rcases h with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · rw [W_up, ih hv]
    · rw [W_alt, normSq_mul, hz, ih hv, one_mul]

def score (n : ℕ) (u : T) := normSq (W I n u) + normSq (W (-I) n u)

lemma atom_bound (h : u ∈ Atoms n) : score n u ≤ 2 := by
  induction n generalizing u with
  | zero =>
    rw [Atoms] at h
    obtain ⟨z,hz,rfl⟩ := h
    simp only [score, W, ← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  | succ n ih =>
    rw [Atoms] at h
    rcases h with (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨v,hv,a,b,hd,rfl⟩
    · unfold score; rw [W_up, W_up]; exact ih hv
    · unfold score
      rw [W_alt, W_alt, normSq_mul, normSq_mul, normSq_neg, normSq_I, one_mul, one_mul]
      exact ih hv
    · have ha : normSq (a+b) ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [hd.1,norm_nonneg (a+b)]
      have hb : normSq (a-b) ≤ 1 := by rw [← Complex.sq_norm]; nlinarith [hd.2,norm_nonneg (a-b)]
      unfold score
      rw [W_act, W_act, normSq_mul, normSq_mul, W_mask normSq_I hv,
        W_mask (by simp : normSq (-I) = 1) hv, neg_mul, ← sub_eq_add_neg,
        normSq_add, normSq_sub, normSq_mul, normSq_I]
      rw [normSq_add] at ha
      rw [normSq_sub] at hb
      linarith

lemma ns_mix (a b : ℂ) (hr : 0 ≤ r) (hs : 0 ≤ s) (he : r + s = 1) :
    normSq ((r : ℂ)*a + (s : ℂ)*b) ≤ r*normSq a + s*normSq b := by
  have ht := mul_nonneg (mul_nonneg hr hs) (normSq_nonneg (a-b))
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re,
    mul_im, ofReal_re, ofReal_im] at ht ⊢
  rw [show s = 1-r by linarith] at ht ⊢
  linarith

theorem score_bound (h : u ∈ K n) : score n u ≤ 2 := by
  apply convexHull_min (t := {v | score n v ≤ 2}) (fun _ hv => atom_bound hv) _ h
  intro u hu v hv r s hr hs he
  change score n _ ≤ 2
  change score n u ≤ 2 at hu
  change score n v ≤ 2 at hv
  have co (r : ℝ) (v : T) : r • v = (r : ℂ) • v := by funext x; exact Complex.real_smul
  unfold score at *
  rw [co r, co s, W_lin, W_lin]
  linarith [ns_mix (W I n u) (W I n v) hr hs he,
    ns_mix (W (-I) n u) (W (-I) n v) hr hs he, mul_le_mul_of_nonneg_left hu hr,
    mul_le_mul_of_nonneg_left hv hs]

lemma W_wave (l : List (ℝ × ℝ)) :
    W I l.length (wave l) = ((eo l).1 : ℂ) - (eo l).2 ∧
    W (-I) l.length (wave l) = ((eo l).1 : ℂ) + (eo l).2 := by
  induction l with
  | nil => simp [W,eo,wave]
  | cons pq l ih =>
    obtain ⟨p,q⟩ := pq
    simp only [List.length_cons, wave, Step, W_act, ih.1, ih.2, eo, ofReal_add, ofReal_mul]
    rw [← mul_assoc, neg_mul, ← mul_assoc, I_mul_I]
    constructor <;> ring

lemma score_wave (l : List (ℝ × ℝ)) (t : ℝ) :
    score l.length (t • wave l) = 2*t^2*((eo l).1^2 + (eo l).2^2) := by
  have eq (z : ℂ) : W z l.length (t • wave l) = (t : ℂ) * W z l.length (wave l) := by
    have co : t • wave l = (t : ℂ) • wave l := by funext x; exact Complex.real_smul
    rw [co]
    simpa using W_lin z l.length t 0 (wave l) (wave l)
  unfold score
  rw [eq, eq, (W_wave l).1, (W_wave l).2]
  simp [normSq_apply]
  ring

theorem visibility {l : List (ℝ × ℝ)} (h : Pos l) (t : ℝ) :
    t • wave l ∈ K l.length ↔ t^2*((eo l).1^2 + (eo l).2^2) ≤ 1 := by
  constructor
  · intro hk
    have hb := score_bound hk
    rw [score_wave] at hb
    linarith
  · intro ht
    obtain ⟨_,_,u,_,v,_,hl,hw⟩ := factor h
    rw [hw]
    have hd : Disk (↑(t*(eo l).1)) (I * ↑(t*(eo l).2)) := by
      unfold Disk
      rw [Plane.norm_iff zero_le_one, Plane.norm_iff zero_le_one]
      simp [sq]
      nlinarith
    convert hl _ _ hd using 1
    funext x
    simp [Complex.real_smul]
    ring

def pm (l : List (ℝ × ℝ)) (d : ℝ) := (l.map fun x => x.1+d*x.2).prod

lemma pm_formula (l : List (ℝ × ℝ)) :
    pm l 1 = (eo l).1 + (eo l).2 ∧ pm l (-1) = (eo l).1 - (eo l).2 := by
  induction l with
  | nil => simp [pm,eo]
  | cons pq l ih =>
    obtain ⟨p,q⟩ := pq
    unfold pm at *
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih.1,ih.2,eo]
    constructor <;> dsimp <;> ring

/-- Exact membership for arbitrarily many, possibly unequal, two-setting menus. -/
theorem product_iff {l : List (ℝ × ℝ)} (h : Pos l) (t : ℝ) :
    t • wave l ∈ K l.length ↔ t^2 * (pm l 1 ^ 2 + pm l (-1) ^ 2) ≤ 2 := by
  rw [visibility h, (pm_formula l).1, (pm_formula l).2]
  constructor <;> intro h' <;> linarith

def trig (l : List ℝ) := l.map fun x => (Real.cos x, Real.sin x)

lemma trig_pm (l : List ℝ) (d : ℝ) (hd : d = 1 ∨ d = -1) :
    pm (trig l) d ^ 2 = (l.map fun x => 1 + d * Real.sin (2*x)).prod := by
  induction l with
  | nil => simp [trig,pm]
  | cons a l ih =>
    have eq : (Real.cos a + d * Real.sin a)^2 = 1 + d * Real.sin (2*a) := by
      rw [Real.sin_two_mul]
      rcases hd with rfl|rfl <;> linarith [Real.sin_sq_add_cos_sq a]
    change ((Real.cos a + d * Real.sin a) * pm (trig l) d)^2 = _
    rw [mul_pow,eq,ih,List.map_cons,List.prod_cons]

/-- The closed angle criterion for equatorial GHZ parity tables. -/
theorem angle_iff (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ Real.pi / 4) (t : ℝ) :
    t • wave (trig l) ∈ K l.length ↔
      t^2 * ((l.map fun a => 1 + Real.sin (2*a)).prod +
             (l.map fun a => 1 - Real.sin (2*a)).prod) ≤ 2 := by
  have h : Pos (trig l) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h0,h1⟩ := hl a ha
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)⟩
  have h' := product_iff h t
  rw [trig_pm l 1 (.inl rfl), trig_pm l (-1) (.inr rfl)] at h'
  simpa [trig,sub_eq_add_neg] using h'

end CHSH.Quantum.Shared.Cube
