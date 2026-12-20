module
public import LeanSmallProblems.CHSH.SharedSlices
public import LeanSmallProblems.CHSH.SharedDiagonal

/-! # Exact approximation cost of the multiplication table

Count vector atoms before output symmetrization. Each atom uses one active
receiver, possibly different from the active receiver of the other atoms.
-/
@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Product
open Parity
open Diagonal (row)

abbrev Input := Set.Icc (-1 : ℝ) 1
abbrev Matrix := Table Bool Input ℝ

def mulTable (t : ℝ) (s : Bool → Input) : ℝ := t * (s false).val * (s true).val

/-- An explicit convex combination with n leaves. Zero weights permit padding. -/
inductive Cost (D : Set Bool) : ℕ → Matrix → Prop
  | leaf (k : Bool) (hk : k ∈ D) (d : Bool → Input → Bool)
      (u : Input → ℝ) (hu : ∀ y, ‖u y‖ ≤ 1) : Cost D 1 (atom k d u)
  | join {n m : ℕ} {U V : Matrix} (p : Cost D n U) (q : Cost D m V)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      Cost D (n+m) (a • U + b • V)

variable {n : ℕ} {W : Matrix} {D : Set Bool}

theorem cost_iff : W ∈ K D ↔ ∃ n, Cost D n W := by
  constructor
  · intro h
    refine convexHull_min (t := {U | ∃ n, Cost D n U}) ?_ ?_ h
    · rintro _ ⟨k,hk,d,u,hu,rfl⟩
      exact ⟨1,.leaf k hk d u hu⟩
    · rintro _ ⟨_,p⟩ _ ⟨_,q⟩ _ _ ha hb hab
      exact ⟨_,.join p q ha hb hab⟩
  · rintro ⟨n,p⟩
    induction p with
    | leaf k hk d u hu => exact subset_convexHull ℝ _ ⟨k,hk,d,u,hu,rfl⟩
    | join _ _ ha hb hab ih ig => exact convex_convexHull ℝ _ ih ig ha hb hab

def Same (F : Finset (Input → Bool)) (x y : Input) := ∀ f ∈ F, f x = f y

def Rect (W : Matrix) (x x' y y' : Input) :=
  W (row x y) + W (row x' y') = W (row x y') + W (row x' y)

lemma signatures (p : Cost D n W) :
    ∃ F G : Finset (Input → Bool), F.card + G.card ≤ n ∧
      ∀ x x' y y', Same F x x' → Same G y y' → Rect W x x' y y' := by
  classical
  induction p with
  | leaf k _ d u _ =>
    cases k
    · refine ⟨∅,{d true},by simp,fun x x' y y' _ h => ?_⟩
      have e := h (d true) (by simp)
      simp [Rect,atom,chi,base,row,e]
    · refine ⟨{d false},∅,by simp,fun x x' y y' h _ => ?_⟩
      have e := h (d false) (by simp)
      simp [Rect,atom,chi,base,row,e,add_comm]
  | join _ _ _ _ _ ih ig =>
    obtain ⟨F,G,c,u⟩ := ih
    obtain ⟨H,L,c',v⟩ := ig
    refine ⟨F ∪ H,G ∪ L,?_,fun x x' y y' h g => ?_⟩
    · have := Finset.card_union_le F H
      have := Finset.card_union_le G L
      omega
    · have a := u x x' y y' (fun f hf => h f (Finset.mem_union_left _ hf))
        (fun f hf => g f (Finset.mem_union_left _ hf))
      have b := v x x' y y' (fun f hf => h f (Finset.mem_union_right _ hf))
        (fun f hf => g f (Finset.mem_union_right _ hf))
      simp only [Rect,Pi.add_apply,Pi.smul_apply] at a b ⊢
      rw [add_add_add_comm,← smul_add,← smul_add,a,b,smul_add,smul_add,add_add_add_comm]

lemma collision (F : Finset (Input → Bool)) :
    ∃ x y : Input, Same F x y ∧ 2 * (1/2 : ℝ)^F.card ≤ y.val - x.val := by
  classical
  let m : ℕ := 2^F.card
  have hm : (0:ℝ) < m := by unfold m; positivity
  let v : Fin (m+1) → Input := fun i => ⟨2*i.val/(m:ℝ)-1,by
    have hi : (i.val : ℝ) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
    constructor
    · linarith [show (0:ℝ) ≤ 2*i.val/(m:ℝ) by positivity]
    · linarith [(div_le_iff₀ hm).mpr (by linarith : 2*(i.val:ℝ) ≤ 2*m)]⟩
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => fun f : ↥F => f.val (v i)) (by simp [m])
  have step (a b : Fin (m+1)) (h : a < b) :
      2*(1/2:ℝ)^F.card ≤ (v b).val - (v a).val := by
    have h1 : (a.val : ℝ)+1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from h)
    have eq : (m:ℝ) = 2^F.card := by simp [m]
    change _ ≤ 2*b.val/(m:ℝ)-1-(2*a.val/(m:ℝ)-1)
    rw [div_pow,one_pow,← eq]
    field_simp
    linarith
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨v i,v j,fun f hf => congrFun e ⟨f,hf⟩,step _ _ h⟩
  · exact ⟨v j,v i,fun f hf => congrFun e.symm ⟨f,hf⟩,step _ _ h⟩

theorem lower {t h : ℝ} (ht : 0 ≤ t) (p : Cost D n W)
    (e : ∀ s, ‖mulTable t s - W s‖ ≤ h) : t*(1/2:ℝ)^n ≤ h := by
  obtain ⟨F,G,c,q⟩ := signatures p
  obtain ⟨x,x',hx,ex⟩ := collision F
  obtain ⟨y,y',hy,ey⟩ := collision G
  have rect := q x x' y y' hx hy
  have gap (a b : Input) : |t*a.val*b.val - W (row a b)| ≤ h := by
    simpa only [Real.norm_eq_abs,mulTable,show row a b false = a by rfl,
      show row a b true = b by rfl] using e (row a b)
  have b : t*((x'.val-x.val)*(y'.val-y.val)) ≤ 4*h := by
    unfold Rect at rect
    linarith [(abs_le.mp (gap x y)).2,(abs_le.mp (gap x' y')).2,
      (abs_le.mp (gap x y')).1,(abs_le.mp (gap x' y)).1]
  have g := (mul_le_mul_of_nonneg_left
    (mul_le_mul ex ey (by positivity) ((by positivity : (0:ℝ) ≤ 2*(1/2:ℝ)^F.card).trans ex))
    ht).trans b
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) c) ht
  rw [pow_add] at k
  linarith

def bit (x : Input) : Bool := decide (x.val < 0)

def nextBit (x : Input) : Input := ⟨2 * x.val - Parity.sign (bit x),by
  have h := x.property
  simp only [Parity.sign,bit,decide_eq_true_eq,Set.mem_Icc] at *
  split <;> constructor <;> linarith⟩

def digit (t : ℝ) (g : Input → Input) : Matrix :=
  atom false (fun _ y => bit (g y)) (fun x => t * x.val)

lemma digit_eq (t : ℝ) (g : Input → Input) (s : Bool → Input) :
    digit t g s = Parity.sign (bit (g (s true))) * (t * (s false).val) := by
  simp [digit,atom,chi,base,Parity.sign]

lemma unit_input (x : Input) : |x.val| ≤ 1 := abs_le.mpr x.property

lemma digit_cost {t : ℝ} (ht : |t| ≤ 1) (hd : false ∈ D) (g : Input → Input) :
    Cost D 1 (digit t g) := by
  refine .leaf _ hd _ _ (fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans (by simpa using unit_input x)

lemma dyadic {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (hd : false ∈ D)
    (m : ℕ) (g : Input → Input) :
    ∃ W, Cost D (m+1) W ∧ ∀ s : Bool → Input,
      |t*(s false).val*(g (s true)).val - W s| ≤ t*(1/2:ℝ)^(m+1) := by
  induction m generalizing g with
  | zero =>
    refine ⟨digit (t/2) g,digit_cost (by rw [abs_of_nonneg (by positivity)]; linarith) hd g,?_⟩
    intro s
    rw [digit_eq]
    have eq : t*(s false).val*(g (s true)).val -
        Parity.sign (bit (g (s true))) * (t/2 * (s false).val) =
        t/2 * ((s false).val * (nextBit (g (s true))).val) := by
      simp only [nextBit]; ring
    rw [eq,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ t/2),abs_mul]
    have h : |(s false).val| * |(nextBit (g (s true))).val| ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right (unit_input (s false)) (abs_nonneg _)).trans ?_
      simpa using unit_input (nextBit (g (s true)))
    norm_num
    linarith [mul_le_mul_of_nonneg_left h ht]
  | succ m ih =>
    obtain ⟨W,p,e⟩ := ih (nextBit ∘ g)
    refine ⟨_,.join p (digit_cost (by rw [abs_of_nonneg ht]; exact h1) hd g)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),?_⟩
    intro s
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,digit_eq]
    have eq : t*(s false).val*(g (s true)).val -
        (1/2 * W s + 1/2 * (Parity.sign (bit (g (s true))) * (t * (s false).val))) =
        1/2 * (t*(s false).val*((nextBit ∘ g) (s true)).val - W s) := by
      simp only [Function.comp_apply,nextBit]; ring
    rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2),pow_succ _ (m+1)]
    linarith [e s]

theorem sharp {t h : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (hd : false ∈ D) (hn : 0 < n) :
    (∃ W, Cost D n W ∧ ∀ s, ‖mulTable t s - W s‖ ≤ h) ↔ t*(1/2:ℝ)^n ≤ h := by
  constructor
  · rintro ⟨W,p,e⟩
    exact lower ht p e
  · intro b
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨W,p,e⟩ := dyadic ht h1 hd m id
    exact ⟨W,p,fun s => by rw [Real.norm_eq_abs]; exact (e s).trans b⟩

local instance : Nonempty Input := ⟨⟨0,by norm_num⟩⟩

theorem sharp_tv {t δ : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (hd : false ∈ D) (hn : 0 < n) :
    (∃ W, Cost D n W ∧ target W ∈ Physical D ∧ ∀ s x, ‖x‖ = 1 →
      Parity.dist (target (mulTable t) s x) (target W s x) ≤ δ) ↔
      t*(1/2:ℝ)^n/2 ≤ δ := by
  constructor
  · rintro ⟨W,p,_,e⟩
    have b (s) : ‖mulTable t s - W s‖ ≤ 2 * δ := by
      have q := e s 1 norm_one
      rw [target_dist] at q
      simp only [RCLike.inner_apply,starRingEnd_apply,star_trivial,mul_one] at q
      rw [Real.norm_eq_abs]
      linarith
    linarith [lower ht p b]
  · intro h
    obtain ⟨W,p,e⟩ := (sharp (h := 2*δ) ht h1 hd hn).mpr (by linarith)
    refine ⟨W,p,physical_exact_iff.mpr (cost_iff.mpr ⟨_,p⟩),fun s x hx => ?_⟩
    rw [target_dist]
    have b := abs_real_inner_le_norm x (mulTable t s - W s)
    rw [hx,one_mul] at b
    linarith [e s]

theorem separates {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (hd : false ∈ D) :
    Slices.UniformAt D (mulTable t) 0 ∧ target (mulTable t) ∉ Physical D := by
  constructor
  · intro ε hε
    obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
    obtain ⟨W,_,hW,e⟩ := (sharp_tv (δ := 0+ε) ht.le h1 hd (Nat.succ_pos m)).mpr (by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ (1/2:ℝ)^m)])
    exact ⟨target W,hW,e⟩
  · intro h
    obtain ⟨n,p⟩ := cost_iff.mp (physical_exact_iff.mp h)
    have q := lower (h := 0) ht.le p (by simp)
    exact (by positivity : (0:ℝ) < t * (1/2:ℝ)^n).not_ge q

end CHSH.Quantum.Shared.Product
