module

public import LeanSmallProblems.CHSH.SharedDual

/-! # From one active receiver to full binary joint laws

Arbitrary real inner product space, arbitrary setting type and finitely many receivers.
The seed chooses a branch before seeing Alice's direction or the receiver settings.
Each branch uses a normalized Shared.Good block and deterministic spectator outputs.
-/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace CHSH.Quantum.Shared.Parity

abbrev Out (J : Type*) := J → Bool
abbrev Law (J Y E : Type*) := (J → Y) → E → Bool → Out J → ℝ
abbrev Table (J Y E : Type*) := (J → Y) → E

variable {J Y E : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sign (c : Bool) : ℝ := if c then -1 else 1
def chi (u : Out J) := ∏ j, sign (u j)
def add (u v : Out J) : Out J := fun j => u j ^^ v j
def kick (k : J) (c : Bool) : Out J := fun j => if j = k then c else false
def base (k : J) (d : J → Y → Bool) (s : J → Y) : Out J :=
  fun j => if j = k then false else d j (s j)

@[simp] lemma sign_abs (c : Bool) : |sign c| = 1 := by cases c <;> simp [sign]
lemma sign_mul (c : Bool) : sign c * sign c = 1 := by cases c <;> norm_num [sign]

omit [DecidableEq J] in
@[simp] lemma chi_abs (u : Out J) : |chi u| = 1 := by
  simp [chi, Finset.abs_prod]

omit [DecidableEq J] in
lemma chi_mul (u : Out J) : chi u * chi u = 1 := by
  simp [chi, ← prod_mul_distrib, sign_mul]

omit [DecidableEq J] in
lemma chi_add (u v : Out J) : chi (add u v) = chi u * chi v := by
  simp only [chi, add, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by cases u j <;> cases v j <;> norm_num [sign]

lemma chi_kick (k : J) (c : Bool) : chi (kick k c) = sign c := by
  have ht (j : J) : sign (kick k c j) = if j = k then sign c else 1 := by
    simp only [kick]; split <;> rfl
  simp [chi, ht]

omit [Fintype J] [DecidableEq J] in
lemma add_eq (g u b : Out J) : add g u = b ↔ g = add b u := by
  have h (v : Out J) : add (add v u) u = v := by
    funext j
    simp [add]
  constructor
  · rintro rfl; exact (h g).symm
  · rintro rfl; exact h b

def dist (P Q : Bool → Out J → ℝ) :=
  (∑ a, ∑ b, |P a b - Q a b|) / 2

def moment (P : Bool → Out J → ℝ) :=
  ∑ a, ∑ b, sign a * chi b * P a b

def target (Z : Table J Y E) : Law J Y E := fun s x a b =>
  (1 + sign a * chi b * ⟪x, Z s⟫) / (2 * Fintype.card (Out J))

def atom (k : J) (d : J → Y → Bool) (u : Y → E) : Table J Y E :=
  fun s => chi (base k d s) • u (s k)

/-- In a branch the seed may include a constant output flip at every receiver. -/
def branch (k : J) (d : J → Y → Bool) (g : Out J) (B : Block E Y Bool) :
    Law J Y E := fun s x a b =>
  ∑ c : Bool, if add g (add (base k d s) (kick k c)) = b then
    (B.p (s k) c + sign a * ⟪x, B.v (s k) c⟫) / 2 else 0

/-- D encodes the allowed owners. A singleton means a fixed active receiver. -/
def K (D : Set J) : Set (Table J Y E) :=
  convexHull ℝ {Z | ∃ k ∈ D, ∃ d u, (∀ y, ‖u y‖ ≤ 1) ∧ Z = atom k d u}

def Sim (D : Set J) : Set (Law J Y E) :=
  convexHull ℝ {P | ∃ k ∈ D, ∃ d g B, Good B 1 ∧ P = branch k d g B}

variable (Z W : Table J Y E) (s : J → Y) (x : E)

lemma target_moment : moment (target Z s x) = ⟪x, Z s⟫ := by
  have hc : (Fintype.card (Out J) : ℝ) ≠ 0 := by positivity
  have step (b : Out J) :
      sign true * chi b * target Z s x true b + sign false * chi b * target Z s x false b =
        ⟪x, Z s⟫ / Fintype.card (Out J) := by
    simp only [target, sign, ite_true, Bool.false_eq_true, ite_false]
    field_simp
    linear_combination 2 * ⟪x, Z s⟫ * chi_mul b
  unfold moment
  rw [Fintype.sum_bool, ← sum_add_distrib]
  simp only [step, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem target_dist :
    dist (target Z s x) (target W s x) = |⟪x, Z s - W s⟫| / 2 := by
  have hc : (Fintype.card (Out J) : ℝ) ≠ 0 := by positivity
  have step (a : Bool) (b : Out J) :
      |target Z s x a b - target W s x a b| =
        |⟪x, Z s - W s⟫| / (2 * Fintype.card (Out J)) := by
    simp only [target, inner_sub_right, ← sub_div, add_sub_add_left_eq_sub, ← mul_sub,
      abs_div, abs_mul, sign_abs, chi_abs, one_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      Nat.abs_cast]
  unfold dist
  simp only [step, sum_const, card_univ, nsmul_eq_mul, Fintype.card_bool, Nat.cast_ofNat]
  field_simp

lemma moment_dist (P Q : Bool → Out J → ℝ) : |moment P - moment Q| ≤ 2 * dist P Q := by
  unfold moment dist
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  simp [← mul_sub, abs_mul]


variable {Z W s x} {D : Set J}

lemma moment_combo (P Q : Bool → Out J → ℝ) (r t : ℝ) :
    moment (r • P + t • Q) = r * moment P + t * moment Q := by
  simp only [moment, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def readVec (g : Out J) (B : Block E Y Bool) (y : Y) :=
  chi g • (B.v y false - B.v y true)

omit [DecidableEq J] in
lemma readVec_norm (g : Out J) {B : Block E Y Bool} (h : Good B 1) (y : Y) :
    ‖readVec g B y‖ ≤ 1 := by
  have hs := h.2.2.1 y
  rw [Fintype.sum_bool] at hs
  rw [readVec, norm_smul, Real.norm_eq_abs, chi_abs, one_mul]
  linarith [norm_sub_le (B.v y false) (B.v y true), h.2.1 y false, h.2.1 y true]

lemma branch_moment (k : J) (d : J → Y → Bool) (g : Out J) (B : Block E Y Bool)
    (s : J → Y) (x : E) :
    moment (branch k d g B s x) = ⟪x, atom k d (readVec g B) s⟫ := by
  have eq (a : Bool) :
      (∑ b, sign a * chi b * branch k d g B s x a b) =
      ∑ c : Bool, sign a * (chi g * (chi (base k d s) * sign c)) *
        ((B.p (s k) c + sign a * ⟪x, B.v (s k) c⟫) / 2) := by
    simp only [branch, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    simp [mul_ite, chi_add, chi_kick]
  unfold moment
  rw [Fintype.sum_bool, eq, eq]
  simp only [Fintype.sum_bool, readVec, atom, real_inner_smul_right, inner_sub_right,
    sign, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem extract {P : Law J Y E} (h : P ∈ Sim D) :
    ∃ Z ∈ K D, ∀ s x, moment (P s x) = ⟪x, Z s⟫ := by
  apply convexHull_min (t := {Q : Law J Y E | ∃ Z ∈ K D, ∀ s x, moment (Q s x) = ⟪x, Z s⟫}) _ _ h
  · rintro _ ⟨k,hk,d,g,B,hB,rfl⟩
    refine ⟨atom k d (readVec g B), ?_, branch_moment k d g B⟩
    exact subset_convexHull ℝ _ ⟨k,hk,d,readVec g B,readVec_norm g hB,rfl⟩
  · rintro P ⟨Z,hZ,hP⟩ Q ⟨W,hW,hQ⟩ r t hr ht he
    refine ⟨r • Z + t • W, convex_convexHull ℝ _ hZ hW hr ht he, ?_⟩
    intro s x
    change moment (r • P s x + t • Q s x) = _
    rw [moment_combo,hP,hQ]
    simp [inner_add_right,real_inner_smul_right]

/-- The parity of all output masks is built into the active block. -/
def twirl (g : Out J) (u : Y → E) : Block E Y Bool where
  p _ _ := 1/2
  v y c := (chi g * sign c / 2) • u y

omit [DecidableEq J] in
lemma twirl_good (g : Out J) {u : Y → E} (hu : ∀ y, ‖u y‖ ≤ 1) :
    Good (twirl g u) 1 := by
  refine ⟨zero_le_one, fun y c => ?_, fun y => ?_, 0, fun y => ?_⟩
  · simp only [twirl, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, chi_abs, sign_abs]
    norm_num
    linarith [hu y]
  · norm_num [twirl,Fintype.sum_bool]
  · rw [Fintype.sum_bool]
    simp [twirl, sign, neg_div]

lemma avg_step (k : J) (d : J → Y → Bool) (u : Y → E)
    (s : J → Y) (x : E) (a : Bool) (b : Out J) :
    (∑ g, branch k d g (twirl g u) s x a b) =
      (1 + sign a * chi b * ⟪x, atom k d u s⟫) / 2 := by
  unfold branch
  rw [sum_comm]
  simp only [add_eq, sum_ite_eq', mem_univ, ite_true, chi_add, chi_kick, twirl, atom,
    real_inner_smul_right, Fintype.sum_bool]
  simp only [sign, ite_true, Bool.false_eq_true, ite_false]
  ring


lemma atom_sim {k : J} (hk : k ∈ D) (d : J → Y → Bool) {u : Y → E}
    (hu : ∀ y, ‖u y‖ ≤ 1) : target (atom k d u) ∈ Sim D := by
  have hc : (Fintype.card (Out J) : ℝ) ≠ 0 := by positivity
  let t := (Fintype.card (Out J) : ℝ)⁻¹
  have he : target (atom k d u) =
      ∑ g : Out J, t • branch k d g (twirl g u) := by
    funext s x a b
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, avg_step, target, t]
    field_simp
  rw [he]
  apply (convex_convexHull ℝ _).sum_mem
  · intros; unfold t; positivity
  · simp [t]
  · exact fun g _ => subset_convexHull ℝ _ ⟨k,hk,d,g,twirl g u,twirl_good g hu,rfl⟩

theorem synthesize (h : Z ∈ K D) : target Z ∈ Sim D := by
  apply convexHull_min (t := {W : Table J Y E | target W ∈ Sim D}) _ _ h
  · rintro _ ⟨k,hk,d,u,hu,rfl⟩
    exact atom_sim hk d hu
  · intro U hU V hV r t hr ht he
    have eq : target (r • U + t • V) = r • target U + t • target V := by
      funext s x a b
      have hc : (Fintype.card (Out J) : ℝ) ≠ 0 := by positivity
      simp only [target, Pi.smul_apply, Pi.add_apply, inner_add_right,
        real_inner_smul_right, smul_eq_mul]
      field_simp
      linarith
    change target _ ∈ Sim D
    rw [eq]
    exact convex_convexHull ℝ _ hU hV hr ht he

def Fits (D : Set J) (Z : Table J Y E) (δ : ℝ) : Prop :=
  ∃ P ∈ Sim D, ∀ s x, ‖x‖ = 1 → dist (target Z s x) (P s x) ≤ δ

/-- Simultaneous uniform approximation of the full laws by a common finite seed. -/
theorem fits_iff {δ : ℝ} (hδ : 0 ≤ δ) :
    Fits D Z δ ↔ ∃ W ∈ K D, ∀ s, ‖Z s - W s‖ ≤ 2*δ := by
  constructor
  · rintro ⟨P,hP,h⟩
    obtain ⟨W,hW,he⟩ := extract hP
    refine ⟨W,hW,fun s => ?_⟩
    by_cases hz : Z s - W s = 0
    · rw [hz, norm_zero]; positivity
    have hn : 0 < ‖Z s - W s‖ := norm_pos_iff.mpr hz
    let x := ‖Z s - W s‖⁻¹ • (Z s - W s)
    have hx : ‖x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    have h1 := moment_dist (target Z s x) (P s x)
    rw [target_moment, he, ← inner_sub_right, show ⟪x, Z s - W s⟫ = ‖Z s - W s‖ by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp, abs_of_pos hn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h s x hx) (by norm_num))
  · rintro ⟨W,hW,hw⟩
    refine ⟨target W, synthesize hW, fun s x hx => ?_⟩
    rw [target_dist]
    have h := abs_real_inner_le_norm x (Z s - W s)
    rw [hx,one_mul] at h
    linarith [hw s]

theorem exact_iff : Fits D Z 0 ↔ Z ∈ K D := by
  rw [fits_iff le_rfl]
  constructor
  · rintro ⟨W,hW,h⟩
    have he : Z = W := by
      funext s
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using h s))
    rwa [he]
  · exact fun h => ⟨Z,h,by simp⟩


open Spin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Operational class with an explicit common Clifford representation and quantum
measurement realizations. A seed is a finite convex combination of entire laws. -/
def QuantumSet (bell : Bell E H) (D : Set J) : Set (Law J Y E) :=
  convexHull ℝ {P | ∃ k ∈ D, ∃ d g B, Realizes bell.A B ∧ P = branch k d g B}

theorem quantum_fits_iff [Nonempty Y] (bell : Bell E H) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ P ∈ QuantumSet bell D, ∀ s x, ‖x‖ = 1 → dist (target Z s x) (P s x) ≤ δ) ↔
      ∃ W ∈ K D, ∀ s, ‖Z s - W s‖ ≤ 2*δ := by
  have eq : (QuantumSet bell D : Set (Law J Y E)) = Sim D := by
    simp only [QuantumSet, Sim, block_iff]
  rw [eq]
  exact fits_iff hδ

theorem quantum_exact_iff [Nonempty Y] (bell : Bell E H) :
    target Z ∈ QuantumSet bell D ↔ Z ∈ K D := by
  have eq : (QuantumSet bell D : Set (Law J Y E)) = Sim D := by
    simp only [QuantumSet, Sim, block_iff]
  rw [eq]
  refine ⟨fun h => exact_iff.mp ⟨_,h,?_⟩, synthesize⟩
  intro s x _
  simp [dist]


/-- Born probabilities before marginalizing the active bit. The constant mask g
represents local output relabelings fixed in a seed branch. -/
def born (k : J) (d : J → Y → Bool) (g : Out J) (A : E →ₗ[ℝ] Op H) (w : H)
    (M : Y → Bool → Op H) : Law J Y E := fun s x a b =>
  ∑ c : Bool, if add g (add (base k d s) (kick k c)) = b then
    ⟪w + sign a • A x w, M (s k) c w⟫ / 2 else 0

/-- Representation, state, and measurement families may depend on the shared seed.
No auxiliary moment vectors occur in the definition. -/
def Physical (D : Set J) : Set (Law J Y E) :=
  convexHull ℝ {P | ∃ k ∈ D, ∃ (d : J → Y → Bool) (g : Out J)
    (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (A : E →ₗ[ℝ] Op V) (w : V) (M : Y → Bool → Op V),
      Rank.Clifford A ∧ ⟪w,w⟫ = 1 ∧
      (∀ y c v z, ⟪v, M y c z⟫ = ⟪M y c v, z⟫) ∧
      (∀ y c v, 0 ≤ ⟪v, M y c v⟫) ∧ (∀ y v, ∑ c, M y c v = v) ∧
      (∀ y c x, Function.Commute (A x) (M y c)) ∧ P = born k d g A w M}

theorem physical_eq [Nonempty Y] [FiniteDimensional ℝ E] :
    (Physical D : Set (Law J Y E)) = Sim D := by
  obtain ⟨V,_,_,_,⟨bell⟩⟩ := hasBell E
  unfold Physical Sim
  congr 1
  ext P
  constructor
  · rintro ⟨k,hk,d,g,V',_,_,A,w,M,ha,hw,hs,pos,tot,cm,rfl⟩
    obtain ⟨B,hB,hp,hv⟩ := Shared.extract ha hw hs pos tot cm
    refine ⟨k,hk,d,g,B,hB,?_⟩
    funext s x a b
    simp only [branch,born,hp,hv,inner_add_left,real_inner_smul_left]
  · rintro ⟨k,hk,d,g,B,hb,rfl⟩
    obtain ⟨w,M,hw,hs,pos,tot,cm,hp,hv⟩ := realize bell hb
    refine ⟨k,hk,d,g,V,inferInstance,inferInstance,bell.A,w,M,bell.ha,hw,hs,pos,tot,cm,?_⟩
    funext s x a b
    simp only [born,branch,inner_add_left,real_inner_smul_left,hp,hv]

theorem physical_fits_iff [Nonempty Y] [FiniteDimensional ℝ E] {δ : ℝ} (hδ : 0 ≤ δ) :
    (∃ P ∈ Physical D, ∀ s x, ‖x‖ = 1 → dist (target Z s x) (P s x) ≤ δ) ↔
      ∃ W ∈ K D, ∀ s, ‖Z s - W s‖ ≤ 2*δ := by
  rw [physical_eq]
  exact fits_iff hδ

theorem physical_exact_iff [Nonempty Y] [FiniteDimensional ℝ E] :
    target Z ∈ Physical D ↔ Z ∈ K D := by
  rw [physical_eq]
  refine ⟨fun h => exact_iff.mp ⟨_,h,?_⟩, synthesize⟩
  intro s x _
  simp [dist]


def IsLaw (P : Law J Y E) : Prop :=
  ∀ s x, ‖x‖ = 1 → (∀ a b, 0 ≤ P s x a b) ∧ (∑ a, ∑ b, P s x a b) = 1

theorem target_law (hz : ∀ s, ‖Z s‖ ≤ 1) : IsLaw (target Z) := by
  intro s x hx
  have hc : (Fintype.card (Out J) : ℝ) ≠ 0 := by positivity
  constructor
  · intro a b
    have h : |sign a * chi b * ⟪x, Z s⟫| ≤ 1 := by
      rw [abs_mul, abs_mul, sign_abs, chi_abs, one_mul, one_mul]
      exact (abs_real_inner_le_norm _ _).trans (by simpa [hx] using hz s)
    exact div_nonneg (by linarith [(abs_le.mp h).1]) (by positivity)
  · have he (b : Out J) : target Z s x true b + target Z s x false b =
        1 / (Fintype.card (Out J) : ℝ) := by
      simp only [target,sign,ite_true,Bool.false_eq_true,ite_false]
      ring
    rw [Fintype.sum_bool, ← sum_add_distrib]
    simp [he]

lemma branch_law (k : J) (d : J → Y → Bool) (g : Out J) {B : Block E Y Bool}
    (hB : Good B 1) : IsLaw (branch k d g B) := by
  intro s x hx
  constructor
  · intro a b
    apply sum_nonneg
    intro c _
    split
    · have h : |sign a * ⟪x, B.v (s k) c⟫| ≤ B.p (s k) c := by
        rw [abs_mul,sign_abs,one_mul]
        exact (abs_real_inner_le_norm _ _).trans (by simpa [hx] using hB.2.1 (s k) c)
      linarith [(abs_le.mp h).1]
    · exact le_rfl
  · have eq (a : Bool) : (∑ b, branch k d g B s x a b) =
        ∑ c : Bool, (B.p (s k) c + sign a * ⟪x, B.v (s k) c⟫)/2 := by
      unfold branch
      rw [sum_comm]
      simp
    rw [Fintype.sum_bool, eq, eq, ← sum_add_distrib, ← hB.2.2.1 (s k)]
    apply sum_congr rfl
    intro c _
    simp only [sign,ite_true,Bool.false_eq_true,ite_false]
    ring

theorem physical_law [Nonempty Y] [FiniteDimensional ℝ E] {P : Law J Y E}
    (h : P ∈ Physical D) : IsLaw P := by
  rw [physical_eq] at h
  apply convexHull_min (t := {Q : Law J Y E | IsLaw Q}) _ _ h
  · rintro _ ⟨k,_,d,g,B,hB,rfl⟩
    exact branch_law k d g hB
  · intro U hU V hV r t hr ht he s x hx
    obtain ⟨up,ut⟩ := hU s x hx
    obtain ⟨vp,vt⟩ := hV s x hx
    constructor
    · exact fun a b => add_nonneg (mul_nonneg hr (up a b)) (mul_nonneg ht (vp a b))
    · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,←mul_sum,ut,vt,mul_one,he]

/-- Equality only on physically allowed Alice inputs suffices. -/
theorem sphere_iff [Nonempty Y] [FiniteDimensional ℝ E] :
    (∃ P ∈ Physical D, ∀ s x, ‖x‖ = 1 → P s x = target Z s x) ↔ Z ∈ K D := by
  constructor
  · rintro ⟨P,hP,h⟩
    rw [physical_eq] at hP
    refine exact_iff.mp ⟨_,hP,fun s x hx => ?_⟩
    simp [h s x hx,dist]
  · exact fun h => ⟨_,physical_exact_iff.mpr h,fun _ _ _ => rfl⟩

end CHSH.Quantum.Shared.Parity
