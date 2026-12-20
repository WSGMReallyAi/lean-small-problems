module

public import LeanSmallProblems.CHSH.SharedEnergy

/-! # Pairs of rows with arbitrary dependencies among spectator signs

Each input of the fixed quantum partner is used in one pair. No independence
of the incidence vectors is imposed. The only global latent variable is a
point of the convex hull of the relative sign patterns.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Pairs
open Parity
open scoped RealInnerProductSpace

variable {I J Y E : Type*} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Menu (I J Y : Type*) where
  k : J
  s : I → J → Y
  t : I → J → Y
  same : ∀ i, t i k = s i k
  inj : Function.Injective fun i => s i k

variable (M : Menu I J Y)

def rel (d : J → Y → Bool) (i : I) : ℝ :=
  chi (base M.k d (M.s i)) * chi (base M.k d (M.t i))

def Code := convexHull ℝ (Set.range (rel M))

def Feasible (X Z : I → E) :=
  ∃ W ∈ K {M.k}, ∀ i, W (M.s i) = X i ∧ W (M.t i) = Z i

def Full (X Z : I → E) :=
  ∃ P ∈ Physical (E := E) (Y := Y) {M.k}, ∀ i x, ‖x‖ = 1 →
    P (M.s i) x = target (fun _ => X i) (M.s i) x ∧
    P (M.t i) x = target (fun _ => Z i) (M.t i) x

def Window (x z : E) (q : ℝ) := ‖x+z‖ ≤ 1+q ∧ ‖x-z‖ ≤ 1-q

variable {M} {X Z : I → E}

lemma rel_sign (d : J → Y → Bool) (i : I) : rel M d i = 1 ∨ rel M d i = -1 := by
  apply eq_or_eq_neg_of_sq_eq_sq
  rw [rel,mul_pow,sq,sq,chi_mul,chi_mul,one_mul,one_pow]

lemma code_bound {q : I → ℝ} (hq : q ∈ Code M) (i : I) : |q i| ≤ 1 := by
  refine convexHull_min (t := {z | |z i| ≤ 1}) ?_ ?_ hq
  · rintro _ ⟨d,rfl⟩
    simp [rel,abs_mul]
  · intro x hx y hy a b ha hb hab
    change |x i| ≤ 1 at hx
    change |y i| ≤ 1 at hy
    change |a*x i+b*y i| ≤ 1
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]; nlinarith

lemma window_mix {x y u v : E} {q r a b : ℝ} (h : Window x y q) (g : Window u v r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Window (a • x + b • u) (a • y + b • v) (a*q+b*r) := by
  constructor
  · rw [add_add_add_comm,← smul_add,← smul_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    nlinarith [h.1,g.1]
  · rw [add_sub_add_comm,← smul_sub,← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    nlinarith [h.2,g.2]

lemma rel_atom (d : J → Y → Bool) (u : Y → E) (i : I) :
    atom M.k d u (M.t i) = rel M d i • atom M.k d u (M.s i) := by
  simp only [atom,rel,M.same,smul_smul]
  rw [mul_comm (chi (base M.k d (M.s i))),mul_assoc,chi_mul,mul_one]

theorem necessary (h : Feasible M X Z) :
    ∃ q ∈ Code M, ∀ i, Window (X i) (Z i) (q i) := by
  obtain ⟨W,hW,p⟩ := h
  suffices e : ∃ q ∈ Code M, ∀ i, Window (W (M.s i)) (W (M.t i)) (q i) by
    simpa only [(fun i => (p i).1),(fun i => (p i).2)] using e
  refine convexHull_min (t := {U : Table J Y E | ∃ q ∈ Code M, ∀ i,
    Window (U (M.s i)) (U (M.t i)) (q i)}) ?_ ?_ hW
  · rintro _ ⟨k,hk,d,u,hu,rfl⟩
    obtain rfl : k = M.k := hk
    refine ⟨rel M d,subset_convexHull ℝ _ ⟨d,rfl⟩,?_⟩
    intro i
    have b : ‖atom M.k d u (M.s i)‖ ≤ 1 := by
      simpa [atom,norm_smul,Real.norm_eq_abs] using hu (M.s i M.k)
    rw [rel_atom]
    rcases rel_sign (M := M) d i with e|e <;> rw [e] <;>
      simp [Window,sub_neg_eq_add] <;>
      linarith [norm_add_le (atom M.k d u (M.s i)) (atom M.k d u (M.s i))]
  · rintro U ⟨q,hq,pq⟩ V ⟨r,hr,pr⟩ a b ha hb hab
    exact ⟨_,convex_convexHull ℝ _ hq hr ha hb hab,
      fun i => window_mix (pq i) (pr i) ha hb hab⟩

lemma split_window {x z : E} {q : ℝ} (h : Window x z q) :
    ∃ u v : E, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧
      ((1+q)/2) • u + ((1-q)/2) • v = x ∧
      ((1+q)/2) • u - ((1-q)/2) • v = z := by
  obtain ⟨u,hu,eu⟩ := Energy.rescale (a := (1+q)/2) (v := (1/2:ℝ) • (x+z))
    (by linarith [h.1,norm_nonneg (x+z)]) zero_le_one
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith [h.1])
  obtain ⟨v,hv,ev⟩ := Energy.rescale (a := (1-q)/2) (v := (1/2:ℝ) • (x-z))
    (by linarith [h.2,norm_nonneg (x-z)]) zero_le_one
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]; linarith [h.2])
  exact ⟨u,v,hu,hv,by rw [eu,ev]; module,by rw [eu,ev]; module⟩

lemma realize_sign (d : J → Y → Bool) (u : I → E) (hu : ∀ i, ‖u i‖ ≤ 1) :
    Feasible M u (fun i => rel M d i • u i) := by
  classical
  let g := fun i => M.s i M.k
  let w := fun y => if h : ∃ i, g i = y then
    chi (base M.k d (M.s h.choose)) • u h.choose else 0
  have hw (y) : ‖w y‖ ≤ 1 := by
    unfold w
    split
    · rename_i h; simpa [norm_smul,Real.norm_eq_abs] using hu h.choose
    · simp
  refine ⟨_,subset_convexHull ℝ _ ⟨M.k,Set.mem_singleton _,d,w,hw,rfl⟩,?_⟩
  intro i
  have h : ∃ j, g j = M.s i M.k := ⟨i,rfl⟩
  have e : h.choose = i := M.inj h.choose_spec
  have a : atom M.k d w (M.s i) = u i := by
    simp [atom,w,h,e,smul_smul,chi_mul]
  exact ⟨a,by rw [rel_atom,a]⟩

omit [Fintype J] [DecidableEq J] in
lemma affine_split {q r a b : ℝ} (hab : a + b = 1) (u v : E) :
    ((1+(a*q+b*r))/2) • u + ((1-(a*q+b*r))/2) • v =
    a • (((1+q)/2) • u + ((1-q)/2) • v) +
    b • (((1+r)/2) • u + ((1-r)/2) • v) := by
  rw [smul_add,smul_add,add_add_add_comm,smul_smul,smul_smul,smul_smul,smul_smul,
    ← add_smul,← add_smul]
  congr 2 <;> linarith

theorem sufficient {q : I → ℝ} (hq : q ∈ Code M)
    (h : ∀ i, Window (X i) (Z i) (q i)) : Feasible M X Z := by
  choose u v hu hv e g using fun i => split_window (h i)
  let L := fun (p : I → ℝ) (w : I → E) i => ((1+p i)/2) • u i + ((1-p i)/2) • w i
  have a : L q v = X := funext e
  have b : L q (-v) = Z := by funext i; simpa [L,sub_eq_add_neg] using g i
  rw [← a,← b]
  refine convexHull_min (t := {p | Feasible M (L p v) (L p (-v))}) ?_ ?_ hq
  · rintro _ ⟨d,rfl⟩
    have s (i) : ‖L (rel M d) v i‖ ≤ 1 ∧
        L (rel M d) (-v) i = rel M d i • L (rel M d) v i := by
      rcases rel_sign (M := M) d i with t|t
      · norm_num [L,t,hu]
      · norm_num [L,t,hv]
    change Feasible M (L (rel M d) v) (L (rel M d) (-v))
    rw [show L (rel M d) (-v) = _ from funext (fun i => (s i).2)]
    exact realize_sign d _ (fun i => (s i).1)
  · rintro p ⟨U,hU,c⟩ r ⟨V,hV,f⟩ a b ha hb hab
    refine ⟨_,convex_convexHull ℝ _ hU hV ha hb hab,?_⟩
    intro i
    simp only [Pi.add_apply,Pi.smul_apply,(c i).1,(c i).2,(f i).1,(f i).2]
    exact ⟨(affine_split hab _ _).symm,(affine_split hab _ _).symm⟩

variable [FiniteDimensional ℝ E] [Nonempty Y]

omit [FiniteDimensional ℝ E] in
lemma identify {v w : E} (h : ∀ x, ‖x‖ = 1 → ⟪x, v⟫ = ⟪x, w⟫) : v = w := by
  by_contra ne
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let x := ‖v-w‖⁻¹ • (v-w)
  have hx : ‖x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have z : ⟪x,v-w⟫ = 0 := by rw [inner_sub_right,h x hx,sub_self]
  have e : ⟪x,v-w⟫ = ‖v-w‖ := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]; field_simp
  exact hn.ne (z.symm.trans e)

theorem full_iff :
    Full M X Z ↔ ∃ q ∈ Code M, ∀ i, Window (X i) (Z i) (q i) := by
  constructor
  · rintro ⟨P,hp,f⟩
    rw [physical_eq] at hp
    obtain ⟨W,hw,g⟩ := Parity.extract hp
    apply necessary
    refine ⟨W,hw,?_⟩
    intro i
    constructor <;> apply identify <;> intro x hx
    · rw [← g,(f i x hx).1,target_moment]
    · rw [← g,(f i x hx).2,target_moment]
  · rintro ⟨q,hq,g⟩
    obtain ⟨W,hw,c⟩ := sufficient hq g
    refine ⟨target W,physical_exact_iff.mpr hw,?_⟩
    intro i x _
    constructor <;> funext a b <;> simp [target,(c i).1,(c i).2]

end CHSH.Quantum.Shared.Pairs
