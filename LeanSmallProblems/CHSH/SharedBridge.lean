module

public import LeanSmallProblems.CHSH.SharedCube
public import LeanSmallProblems.CHSH.SharedParity

/-! # Equatorial GHZ visibility for the full finite-seed quantum model

Identify the recursive binary cube with physical input profiles indexed by Fin n.
All output probabilities for all directions are matched by one convex combination.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Bridge

open Cube Parity

abbrev Profile (n : ℕ) := Fin n → Bool
abbrev Signs (n : ℕ) := Fin n → Bool → Bool
abbrev ArrayT (n : ℕ) := Profile n → ℂ
variable {n : ℕ}

def takeBits (n : ℕ) (x : Input) : Profile n := fun j => x j.val
def fill (s : Profile n) : Input := fun i => if h : i < n then s ⟨i,h⟩ else false
def liftT (Z : ArrayT n) : T := fun x => Z (takeBits n x)
def trim (n : ℕ) (u : T) : ArrayT n := fun s => u (fill s)

lemma trim_lift (Z : ArrayT n) : trim n (liftT Z) = Z := by
  funext s
  have h : takeBits n (fill s) = s := by funext j; simp [takeBits, fill]
  exact congrArg Z h

def pat (d : Signs n) : T := fun x =>
  (chi (fun j => d j (takeBits n x j)) : ℂ)
def enc (k : Fin n) (d : Signs n) (f : Bool → ℂ) : T := liftT (atom k d f)

lemma pat_cons (d : Signs (n + 1)) (x : Input) :
    pat d x = (sign (d 0 (x 0)) : ℂ) * pat (fun i : Fin n => d i.succ) (tail x) := by
  unfold pat chi
  rw [Fin.prod_univ_succ,Complex.ofReal_mul]
  rfl

lemma enc_zero (d : Signs (n + 1)) (f : Bool → ℂ) (x : Input) :
    enc 0 d f x = pat (fun i : Fin n => d i.succ) (tail x) * f (x 0) := by
  change chi (base 0 d (takeBits (n + 1) x)) • f (x 0) = _
  rw [Complex.real_smul, chi, Fin.prod_univ_succ]
  simp only [base, ite_true, Fin.succ_ne_zero, ite_false]
  rw [show sign false = 1 from rfl, one_mul]
  rfl

lemma enc_succ (k : Fin n) (d : Signs (n + 1)) (f : Bool → ℂ) (x : Input) :
    enc k.succ d f x = (sign (d 0 (x 0)) : ℂ) *
      enc k (fun i => d i.succ) f (tail x) := by
  simp [enc,liftT,atom,base,chi,Fin.prod_univ_succ,Complex.real_smul,takeBits,tail,
    mul_assoc,Ne.symm (Fin.succ_ne_zero k)]

lemma dichotomy (d : Bool → Bool) :
    (∀ x : Input, (sign (d (x 0)) : ℂ) = sign (d true)) ∨
    (∀ x : Input, (sign (d (x 0)) : ℂ) = bit x * sign (d true)) := by
  by_cases h : d false = d true
  · left; intro x; cases x 0 <;> simp [h]
  · right; intro x
    unfold bit
    cases x 0
    · have e : d false = !(d true) :=
          Classical.byContradiction (fun g => h (Bool.ne_not.mp g))
      rw [e]
      cases d true <;> simp [sign]
    · simp

lemma pat_mask (d : Signs n) : pat d ∈ Mask n := by
  induction n with
  | zero =>
    rw [Mask]
    left
    funext x
    simp [pat,chi]
  | succ n ih =>
    let v := pat (fun i : Fin n => d i.succ)
    have hv : (↑(sign (d 0 true)) : ℂ) • v ∈ Mask n := by
      have h : v ∈ Mask n := ih _
      unfold sign
      split
      · simpa using mask_neg h
      · simpa using h
    rw [Mask]
    rcases dichotomy (d 0) with e|e
    · exact .inl ⟨_,hv,by funext x; rw [pat_cons, e]; rfl⟩
    · exact .inr ⟨_,hv,by funext x; rw [pat_cons, e, mul_assoc]; rfl⟩

lemma enc_atom (k : Fin n) (d : Signs n) (f : Bool → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    enc k d f ∈ Cube.Atoms n := by
  induction n generalizing f with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [Cube.Atoms]
    cases k using Fin.cases with
    | zero =>
      let a := (f true + f false)/2
      let b := (f true - f false)/2
      have h1 : a + b = f true := by unfold a b; ring
      have h2 : a - b = f false := by unfold a b; ring
      refine .inr ⟨_,pat_mask (fun i : Fin n => d i.succ),a,b,
        ⟨by rw [h1]; exact hf _,by rw [h2]; exact hf _⟩,?_⟩
      funext x
      rw [enc_zero]
      simp only [Cube.act,up,alt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,bit]
      cases x 0
      · rw [← h2]; simp; ring
      · rw [← h1]; simp; ring
    | succ k =>
      let g : Bool → ℂ := fun i => (sign (d 0 true) : ℂ) * f i
      have hg (i) : ‖g i‖ ≤ 1 := by simpa [g, Complex.norm_real] using hf i
      have h := ih k (fun i => d i.succ) g hg
      left
      rcases dichotomy (d 0) with e|e
      · refine .inl ⟨_,h,?_⟩
        funext x
        rw [enc_succ, e]
        simp only [up,enc,liftT,atom,g,Complex.real_smul]
        ring
      · refine .inr ⟨_,h,?_⟩
        funext x
        rw [enc_succ, e]
        simp only [alt,enc,liftT,atom,g,Complex.real_smul]
        ring

def more (r : Bool → Bool) (d : Signs n) : Signs (n + 1) := Fin.cons r d
@[simp] lemma more0 (r : Bool → Bool) (d : Signs n) : more r d 0 = r := rfl
@[simp] lemma moreS (r : Bool → Bool) (d : Signs n) (i : Fin n) :
    more r d i.succ = d i := by simp [more]

lemma bit_sign (x : Input) : bit x = (sign (!x 0) : ℂ) := by
  unfold bit
  cases x 0 <;> simp [sign]

lemma unmask {u : T} (hu : u ∈ Mask n) :
    ∃ (d : Signs n) (z : ℂ), ‖z‖ = 1 ∧ ∀ x, u x = pat d x * z := by
  induction n generalizing u with
  | zero =>
    rw [Mask] at hu
    rcases hu with rfl|hu
    · exact ⟨fun _ _ => false, 1, norm_one, by simp [pat,chi]⟩
    · change u = -1 at hu
      exact ⟨fun _ _ => false, -1, by simp, by simp [pat,chi,hu]⟩
  | succ n ih =>
    rw [Mask] at hu
    rcases hu with ⟨v,hv,rfl⟩|⟨v,hv,rfl⟩
    · obtain ⟨d,z,hz,h⟩ := ih hv
      refine ⟨more (fun _ => false) d,z,hz,fun x => ?_⟩
      rw [up, h, pat_cons (more _ _)]
      simp [sign]
    · obtain ⟨d,z,hz,h⟩ := ih hv
      refine ⟨more (!·) d,z,hz,fun x => ?_⟩
      rw [alt, h, pat_cons (more _ _),bit_sign]
      simp [mul_assoc]

def Rep (n : ℕ) (u : T) :=
  ∃ (k : Fin n) (d : Signs n) (f : Bool → ℂ), (∀ i, ‖f i‖ ≤ 1) ∧ u = enc k d f

lemma Rep_up {u : T} (h : Rep n u) : Rep (n + 1) (up u) := by
  obtain ⟨k,d,f,hf,rfl⟩ := h
  refine ⟨k.succ, more (fun _ => false) d, f, hf, ?_⟩
  funext x
  rw [enc_succ k (more _ _)]
  simp [sign,up]

lemma Rep_alt {u : T} (h : Rep n u) : Rep (n + 1) (alt u) := by
  obtain ⟨k,d,f,hf,rfl⟩ := h
  refine ⟨k.succ, more (!·) d, f, hf, ?_⟩
  funext x
  rw [enc_succ k (more _ _),alt,bit_sign]
  simp

lemma Rep_act {u : T} {a b : ℂ} (hu : u ∈ Mask n) (h : Disk a b) :
    Rep (n + 1) (Cube.act a b u) := by
  obtain ⟨d,z,hz,he⟩ := unmask hu
  refine ⟨0, more (fun _ => false) d, fun i => z * (if i then a+b else a-b), ?_, ?_⟩
  · intro i
    rw [norm_mul,hz,one_mul]
    split
    · exact h.1
    · exact h.2
  · funext x
    rw [enc_zero]
    simp only [Cube.act,up,alt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,moreS,he,bit]
    split <;> ring

lemma represent {u : T} (hu : u ∈ Cube.Atoms n) (hn : 0 < n) : Rep n u := by
  induction n generalizing u with
  | zero => omega
  | succ n ih =>
    rw [Cube.Atoms] at hu
    rcases hu with (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)|⟨v,hv,a,b,h,rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl|hp
      · rw [Cube.Atoms] at hv
        obtain ⟨z,hz,rfl⟩ := hv
        refine ⟨0, fun _ _ => false, fun _ => z, fun _ => hz, ?_⟩
        funext x
        rw [enc_zero]
        simp [up,pat,chi]
      · exact Rep_up (ih hv hp)
    · rcases Nat.eq_zero_or_pos n with rfl|hp
      · rw [Cube.Atoms] at hv
        obtain ⟨z,hz,rfl⟩ := hv
        refine ⟨0, fun _ _ => false, fun i => if i then z else -z, ?_, ?_⟩
        · intro i; cases i <;> simp [hz]
        · funext x
          rw [enc_zero]
          simp [alt,bit,pat,chi]
      · exact Rep_alt (ih hv hp)
    · exact Rep_act hv h

theorem trim_mem (hn : 0 < n) {U : T} (h : U ∈ Cube.K n) :
    trim n U ∈ Parity.K Set.univ := by
  apply convexHull_min (t := {V : T | trim n V ∈ Parity.K Set.univ}) _ _ h
  · intro v hv
    obtain ⟨k,d,u,hu,rfl⟩ := represent hv hn
    change trim n (liftT (atom k d u)) ∈ Parity.K Set.univ
    rw [trim_lift]
    exact subset_convexHull ℝ _ ⟨k,Set.mem_univ k,d,u,hu,rfl⟩
  · exact fun _ h₁ _ h₂ _ _ hr hs he => convex_convexHull ℝ _ h₁ h₂ hr hs he

theorem binary_iff (Z : ArrayT n) (hn : 0 < n) :
    Z ∈ Parity.K Set.univ ↔ liftT Z ∈ Cube.K n := by
  constructor
  · intro h
    apply convexHull_min (t := {V : ArrayT n | liftT V ∈ Cube.K n}) _ _ h
    · rintro _ ⟨k,_,d,u,hu,rfl⟩
      exact subset_convexHull ℝ _ (enc_atom k d u hu)
    · exact fun _ h₁ _ h₂ _ _ hr hs he => convex_convexHull ℝ _ h₁ h₂ hr hs he
  · intro h
    simpa only [trim_lift] using trim_mem hn h

def ghz (l : List ℝ) (t : ℝ) : ArrayT l.length := fun s =>
  (t : ℂ) * Complex.exp ((↑(∑ j : Fin l.length, if s j then l.get j else -l.get j) : ℂ)
    * Complex.I)

lemma lift_ghz (l : List ℝ) (t : ℝ) :
    liftT (ghz l t) = t • wave (trig l) := by
  have eq (xs : List ℝ) (x : Input) :
      Complex.exp ((↑(∑ j : Fin xs.length, if x j.val then xs.get j else -xs.get j) : ℂ)
        * Complex.I) = wave (trig xs) x := by
    induction xs generalizing x with
    | nil => simp [wave,trig]
    | cons a l ih =>
      change Complex.exp ((↑(∑ j : Fin (l.length+1),
        if x j.val then (a::l).get j else -(a::l).get j) : ℂ) * Complex.I) = _
      rw [Fin.sum_univ_succ,Complex.ofReal_add,add_mul,Complex.exp_add]
      have h : Complex.exp ((↑(∑ j : Fin l.length, if x j.succ.val then (a::l).get j.succ
          else -(a::l).get j.succ) : ℂ) * Complex.I) = wave (trig l) (tail x) := ih (tail x)
      rw [h,Complex.exp_ofReal_mul_I]
      change (↑(Real.cos (if x 0 then a else -a)) +
        ↑(Real.sin (if x 0 then a else -a)) * Complex.I) * _ = Step _ _ _ x
      simp only [Step,Cube.act,up,alt,Pi.add_apply,Pi.smul_apply,smul_eq_mul,bit]
      cases x 0 <;> simp [trig] <;> ring
  funext x
  change (t : ℂ) * _ = t • wave (trig l) x
  rw [Complex.real_smul]
  exact congrArg (fun y : ℂ => (t : ℂ) * y) (eq l x)

open Spin
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem uniform_iff (hn : 0 < n) (bell : Bell ℂ H) (Z : ArrayT n) {δ : ℝ} (hd : 0 ≤ δ) :
    (∃ P ∈ QuantumSet bell Set.univ,
      ∀ s x, ‖x‖ = 1 → Parity.dist (target Z s x) (P s x) ≤ δ) ↔
    ∃ U ∈ Cube.K n, ∀ x, ‖liftT Z x - U x‖ ≤ 2*δ := by
  rw [quantum_fits_iff bell hd]
  constructor
  · rintro ⟨W,hW,hw⟩
    exact ⟨liftT W,(binary_iff W hn).mp hW,fun x => hw (takeBits n x)⟩
  · rintro ⟨U,hU,hu⟩
    refine ⟨trim n U, trim_mem hn hU, fun s => ?_⟩
    have h : ‖trim n (liftT Z) s - trim n U s‖ ≤ 2*δ := hu (fill s)
    rwa [trim_lift] at h

/-- Full equatorial parity law for a common finite seed for all inputs. -/
theorem ghz_iff (bell : Bell ℂ H) (l : List ℝ) (hn : 0 < l.length)
    (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ Real.pi / 4) (t : ℝ) :
    target (ghz l t) ∈ QuantumSet bell Set.univ ↔
      t^2 * ((l.map fun a => 1 + Real.sin (2*a)).prod +
             (l.map fun a => 1 - Real.sin (2*a)).prod) ≤ 2 := by
  rw [quantum_exact_iff, binary_iff _ hn, lift_ghz, Cube.angle_iff l hl]


theorem physical_ghz_iff (l : List ℝ) (hn : 0 < l.length)
    (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ Real.pi / 4) (t : ℝ) :
    target (ghz l t) ∈ Physical Set.univ ↔
      t^2 * ((l.map fun a => 1 + Real.sin (2*a)).prod +
             (l.map fun a => 1 - Real.sin (2*a)).prod) ≤ 2 := by
  rw [physical_exact_iff, binary_iff _ hn, lift_ghz, Cube.angle_iff l hl]


theorem ghz_law (l : List ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    IsLaw (target (ghz l t)) := by
  apply target_law
  intro s
  unfold ghz
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg ht,mul_one]
  exact ht'

theorem ghz_sphere_iff (l : List ℝ) (hn : 0 < l.length)
    (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ Real.pi / 4) (t : ℝ) :
    (∃ P ∈ Physical Set.univ, ∀ s x, ‖x‖ = 1 → P s x = target (ghz l t) s x) ↔
      t^2 * ((l.map fun a => 1 + Real.sin (2*a)).prod +
             (l.map fun a => 1 - Real.sin (2*a)).prod) ≤ 2 := by
  rw [sphere_iff, binary_iff _ hn, lift_ghz, Cube.angle_iff l hl]

end CHSH.Quantum.Shared.Bridge
