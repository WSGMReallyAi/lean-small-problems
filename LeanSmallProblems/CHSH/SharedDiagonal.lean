module

public import LeanSmallProblems.CHSH.SharedBlocks

/-! # A sharp uniform gap for finite shared randomness on an infinite menu -/

@[expose] public section
noncomputable section
namespace CHSH.Quantum.Shared.Diagonal
open Parity
open scoped RealInnerProductSpace

variable {Y E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def row (i j : Y) (b : Bool) := if b then j else i

def rectangle (W : Table Bool Y E) (i j : Y) : Prop :=
  W (row i i) + W (row j j) = W (row i j) + W (row j i)

/-- Each spectator has a finite signature even when the partner can switch. -/
lemma signature {W : Table Bool Y E} {D : Set Bool} (h : W ∈ K D) :
    ∃ F : Finset (Y → Bool), ∀ i j, (∀ f ∈ F, f i = f j) → rectangle W i j := by
  classical
  refine convexHull_min (t := {U : Table Bool Y E | ∃ F : Finset (Y → Bool),
    ∀ i j, (∀ f ∈ F, f i = f j) → rectangle U i j}) ?_ ?_ h
  · rintro _ ⟨k,_,d,u,_,rfl⟩
    refine ⟨{d (!k)},fun i j hij => ?_⟩
    have eq := hij (d (!k)) (by simp)
    cases k
    · have a : d true i = d true j := eq
      simp [rectangle,atom,chi,base,row,a]
    · have a : d false i = d false j := eq
      simp [rectangle,atom,chi,base,row,a,add_comm]
  · rintro U ⟨F,hF⟩ V ⟨G,hG⟩ a b _ _ _
    refine ⟨F ∪ G,fun i j hij => ?_⟩
    have p := hF i j (fun f hf => hij f (Finset.mem_union_left _ hf))
    have q := hG i j (fun f hf => hij f (Finset.mem_union_right _ hf))
    simp only [rectangle,Pi.add_apply,Pi.smul_apply] at p q ⊢
    rw [add_add_add_comm,← smul_add,← smul_add,p,q,smul_add,smul_add,add_add_add_comm]

variable [DecidableEq Y]

def diag (v : E) : Table Bool Y E := fun s => if s false = s true then v else 0

def reflectAt (y : Y) (W : Table Bool Y E) : Table Bool Y E :=
  fun s => Parity.sign (decide (s true = y)) •
    Parity.sign (decide (s false = y)) • W s

lemma reflect_mem (y : Y) {W : Table Bool Y E} (h : W ∈ K {false}) :
    reflectAt y W ∈ K {false} := by
  refine convexHull_min (t := {U : Table Bool Y E | reflectAt y U ∈ K {false}}) ?_ ?_ h
  · rintro _ ⟨k,hk,d,u,hu,rfl⟩
    obtain rfl : k = false := hk
    let d' := fun j z => d j z ^^ decide (z = y)
    let u' := fun z => Parity.sign (decide (z = y)) • u z
    refine subset_convexHull ℝ _ ⟨false,rfl,d',u',?_,?_⟩
    · intro z
      simpa [u',norm_smul,Real.norm_eq_abs] using hu z
    · funext s
      have eq : base false d' s =
          Parity.add (base false d s) (kick true (decide (s true = y))) := by
        funext b
        cases b <;> simp [base,d',Parity.add,kick]
      simp only [reflectAt,atom,eq,chi_add,chi_kick,u',smul_smul]
      congr 1
      ring
  · intro U hU V hV a b ha hb hab
    have eq : reflectAt y (a • U + b • V) = a • reflectAt y U + b • reflectAt y V := by
      funext s
      simp only [reflectAt,Pi.add_apply,Pi.smul_apply,smul_add,smul_comm _ a,smul_comm _ b]
    change reflectAt y _ ∈ K _
    rw [eq]
    exact convex_convexHull ℝ _ hU hV ha hb hab

omit [DecidableEq Y] in
lemma constant_mem {v : E} (hv : ‖v‖ ≤ 1) :
    (fun _ => v : Table Bool Y E) ∈ K {false} := by
  refine subset_convexHull ℝ _ ⟨false,rfl,fun _ _ => false,fun _ => v,fun _ => hv,?_⟩
  funext s
  simp [atom,chi,base,Parity.sign]

/-- Kill off-diagonal entries by one averaging operation per selected input. -/
lemma finite_match {v : E} (hv : ‖v‖ ≤ 1) (F : Finset Y) :
    ∃ W ∈ K {false}, ∀ s : Bool → Y, s false ∈ F ∨ s false = s true → W s = diag v s := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨_,constant_mem hv,fun s hs => by simp [diag,show s false = s true by simpa using hs]⟩
  | @insert y F _ ih =>
    obtain ⟨W,hW,p⟩ := ih
    refine ⟨_,convex_convexHull ℝ _ hW (reflect_mem y hW)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),?_⟩
    intro s hs
    simp only [Pi.add_apply,Pi.smul_apply,reflectAt]
    by_cases e : s false = s true
    · rw [p s (.inr e),e,smul_smul (Parity.sign _),Parity.sign_mul,one_smul,← add_smul]
      norm_num
    · have h := hs.resolve_right e
      rcases Finset.mem_insert.mp h with hy|hf
      · have ne : s true ≠ y := fun q => e (hy.trans q.symm)
        simp [diag,Parity.sign,ne,hy,Ne.symm ne]
      · rw [p s (.inl hf)]
        simp [diag,e]

variable [FiniteDimensional ℝ E] [Nonempty Y]

theorem finite_physical {v : E} (hv : ‖v‖ ≤ 1) (F : Finset Y) :
    ∃ P ∈ Physical (E := E) (Y := Y) {false},
      ∀ s, s false ∈ F → ∀ x, P s x = target (diag v) s x := by
  obtain ⟨W,hW,h⟩ := finite_match hv F
  refine ⟨target W,physical_exact_iff.mpr hW,fun s hs x => ?_⟩
  funext a b
  simp [target,h s (.inl hs)]

theorem sharp [Infinite Y] {v : E} (hv : ‖v‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    {D : Set Bool} (hd : false ∈ D) :
    (∃ P ∈ Physical D, ∀ (s : Bool → Y) x, ‖x‖ = 1 →
      Parity.dist (target (diag v) s x) (P s x) ≤ δ) ↔ ‖v‖/4 ≤ δ := by
  rw [physical_fits_iff hδ]
  constructor
  · rintro ⟨W,hW,h⟩
    obtain ⟨F,p⟩ := signature hW
    obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun y : Y => fun f : F => f.val y)
    have e := p i j (fun f hf => congrFun eq ⟨f,hf⟩)
    let r := fun a b => diag v (row a b) - W (row a b)
    have sum : r i i + r j j - (r i j + r j i) = (2:ℝ) • v := by
      unfold rectangle at e
      simp only [r,sub_add_sub_comm,show diag v (row i i) = v by simp [diag,row],
        show diag v (row j j) = v by simp [diag,row],
        show diag v (row i j) = 0 by simp [diag,row,ne],
        show diag v (row j i) = 0 by simp [diag,row,ne.symm]]
      rw [e]
      module
    have bound (a b c d : Y) : ‖r a b + r c d‖ ≤ 2*δ + 2*δ :=
      (norm_add_le _ _).trans (add_le_add (h (row a b)) (h (row c d)))
    have t := (norm_sub_le _ _).trans (add_le_add (bound i i j j) (bound i j j i))
    rw [sum,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at t
    linarith
  · intro h
    have b : ‖(1/2:ℝ) • v‖ ≤ 1 := by
      norm_num [norm_smul]
      linarith
    have q : K (E := E) (Y := Y) {false} ⊆ K D := by
      apply convexHull_mono
      rintro _ ⟨k,hk,p,u,hu,rfl⟩
      obtain rfl : k = false := hk
      exact ⟨false,hd,p,u,hu,rfl⟩
    refine ⟨_,q (constant_mem b),fun s => ?_⟩
    have eq : v - (1/2:ℝ) • v = (1/2:ℝ) • v := by module
    unfold diag
    split <;> norm_num [eq,norm_smul] <;> linarith

end CHSH.Quantum.Shared.Diagonal
