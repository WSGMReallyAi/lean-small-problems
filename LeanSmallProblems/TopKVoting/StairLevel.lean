module

public import LeanSmallProblems.TopKVoting.StairReports

/-! # Truncated tests and lifting a price witness from one group -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.StairLevel
open SparseBlock SparseHeights SparseOffers SparseCoalitions SparseFine StairNumbers StairReports

structure Level (B : Block) (p : ℕ) (g : B.A → ℝ) (δ : ℝ) : Prop where
  g0 : ∀ a, 0 ≤ g a
  mass : ∑ a, g a = B.W - δ
  test : ∀ s (d : ℕ), d ≤ p → ∀ (X : B.A → ℕ) (I : B.V → ℕ),
    Row B true s d (fun a => X a) (fun i => I i) →
      dot g (fun a => X a) ≤ dot B.w (fun i => I i) + (1 - δ) * d

def Full (B : Block) (g : B.A → ℝ) (δ : ℝ) :=
  (∑ a, g a) = B.W - δ ∧ Common B true (fine B) B.w 1 g

variable {P : Block} {p : ℕ} {δ : ℝ} {g : P.A → ℝ}

lemma all_of_common (hf : Full P g δ) :
    ∀ s, All P true s P.w g (1 - δ) := by
  intro s
  have hf' := hf.2.2 {s} ⟨s,rfl⟩
  have he : capacity P P.w 1 g = fun _ => 1-δ := by
    ext
    unfold capacity
    rw [hf.1,Block.W];ring
  rw [he] at hf'
  have h0 : 0 ≤ 1-δ := by
    obtain ⟨f,hh⟩ := hf'
    refine le_trans ?_ (hh.fee s)
    refine sum_nonneg fun i _ => sum_nonneg fun a _ => mul_nonneg (hh.nn i a) ?_
    rcases a with _ | ⟨a,_|b⟩ <;> simp [SparseBatch.charge]; split <;> norm_num
  exact (flow P true s P.w g _ P.w0 h0).mp hf'

lemma trunc (hf : Full P g δ) (p : ℕ) : Level P p g δ :=
  ⟨hf.2.1,hf.1,fun s _ _ _ _ hr => all_of_common hf s _ _ _ hr⟩

lemma introduce (hg : ∀ a, 0 ≤ g a) (he : ∑ a, g a = P.W - δ)
    (h1 : δ ≤ 1) (ha : ∀ s, All P true s P.w g (1 - δ)) : Full P g δ := by
  refine ⟨he,hg,?_⟩
  rintro _ ⟨s,rfl⟩
  have hm : capacity P P.w 1 g = fun _ => 1-δ := by
    ext
    unfold capacity
    rw [he,Block.W]; ring
  rw [hm]
  exact (flow P true s P.w g _ P.w0 (sub_nonneg.mpr h1)).mpr (ha s)

lemma interval (s : P.A) (hp : 0 < p) (h : Level P p g δ) : 0 ≤ δ ∧ δ ≤ 1 := by
  have h0 := h.test s 0 (by omega) (fun _ => 1) (fun _ => 1)
    ⟨by norm_num,by simp,by simp,by simp,by norm_num⟩
  have h1 := h.test s 1 hp (fun _ => 0) (fun _ => 0)
    ⟨by norm_num,by simp,by simp,by intro i a _;split <;> norm_num,by norm_num⟩
  simp [dot,h.mass,Block.W] at h0 h1
  have hm := h.mass
  unfold Block.W at hm
  constructor <;> linarith

variable {k R : ℕ}
def extend (v : Fin R) (X : SparseStairs.Name k → ℕ) (M : ℕ) : A k R → ℕ
  | none => M
  | some (u,j) => if u = v then X j.castSucc else M

def liftPay (v : Fin R) (I : Bool → ℕ) (M : ℕ) (i : V R) : ℕ :=
  if i.1 = v then I i.2 else M

lemma local_price (v : Fin R) {X : SparseStairs.Name k → ℕ} {M : ℕ}
    (hx : X (SparseStairs.last k) = M) (j : SparseStairs.Name k) :
    extend v X M (embed v j) = X j := by
  unfold embed
  split
  · simp [extend,Fin.castSucc]
  next h =>
    have he : j = SparseStairs.last k := by
      apply Fin.ext
      have := j.isLt
      simp only [SparseStairs.last]; omega
    simp [extend,he,hx]

lemma dichotomy (v : Fin R) (i : Bool) (X : SparseStairs.Name k → ℕ) (M : ℕ)
    (a : A k R) :
    (∃ j, embed v j = a) ∨ rank (v,i) a = 0 ∧ extend v X M a = M := by
  rcases a with _|⟨u,j⟩
  · exact .inl ⟨_,final k v⟩
  by_cases he : u = v
  · subst u; exact .inl ⟨_,local_name v j⟩
  exact .inr (by simp [rank,extend,he,Ne.symm he])

lemma lifted (hk : 0 < k) (v : Fin R) {X : SparseStairs.Name k → ℕ} {I : Bool → ℕ} {M d : ℕ}
    (hx : X (SparseStairs.last k) = M) (hb : ∀ j, X j ≤ M)
    (hr : Row (SparseStairs.B k (cpos hk).le) true 0 d (fun j => X j) (fun i => I i)) :
    Row (B hk R) true (some (v,0)) d (fun a => extend v X M a) (fun i => liftPay v I M i) := by
  have hu (a) : extend v X M a ≤ M := by
    rcases a with _|⟨u,j⟩
    · exact le_rfl
    simp only [extend]; split <;> [apply hb;exact le_rfl]
  refine ⟨by positivity,fun a => by positivity,fun i => by positivity,?_,?_⟩
  · rintro ⟨u,i⟩ a ha
    change 0 < rank (u,i) a at ha
    change (extend v X M a:ℝ) ≤ liftPay v I M (u,i) +
      if rank (u,i) a < rank (u,i) (some (v,0)) then (d:ℝ) else 0
    by_cases h : u = v
    · subst u
      rcases dichotomy v i X M a with ⟨j,rfl⟩ | ⟨hz,_⟩
      · rw [← zero,copy,copy,local_price _ hx]
        simp only [liftPay,↓reduceIte]
        exact hr.listed i j (SparseStairs.reported _ _ _)
      exact False.elim (ha.ne' hz)
    simp only [liftPay,h,↓reduceIte]
    exact le_add_of_le_of_nonneg (by exact_mod_cast hu a) (by split <;> positivity)
  rintro _ ⟨u,i⟩ a b ha hba
  change 0 < rank (u,i) a at ha
  change rank (u,i) b ≤ rank (u,i) a at hba
  by_cases h : u = v
  · subst u
    simp only [liftPay,↓reduceIte]
    rcases dichotomy v i X M b with ⟨l,rfl⟩ | ⟨_,hz⟩
    · rcases dichotomy v i X M a with ⟨j,rfl⟩ | ⟨hz,_⟩
      · rw [copy,copy] at hba
        rw [local_price _ hx,local_price _ hx]
        exact hr.relay rfl i j l (SparseStairs.reported _ _ _) hba
      exact False.elim (ha.ne' hz)
    rw [hz]
    exact le_add_of_nonneg_of_le (by positivity) (by exact_mod_cast hu a)
  simp only [liftPay,h,↓reduceIte]
  exact le_add_of_le_of_nonneg (by exact_mod_cast hu a) (by positivity)

lemma sum_exception (v : Fin R) (f : Fin R → ℝ) (z : ℝ)
    (h : ∀ u, u ≠ v → f u = z) : ∑ u, f u = f v + ((R: ℝ) - 1) * z := by
  have he : ∀ u, f u = (if u = v then f v-z else 0)+z := by
    intro u
    by_cases hu : u = v <;> simp [hu,h]
  rw [sum_congr rfl (fun u _ => he u),sum_add_distrib]
  simp
  ring

lemma payment (k : ℕ) (v : Fin R) (I : Bool → ℕ) (M : ℕ) :
    dot (wt (R := R) k) (fun i => liftPay v I M i) =
      c k * I false + 2 * c k * I true + (W k R - 3 * c k) * M := by
  rw [dot,Fintype.sum_prod_type]
  rw [sum_exception v _ (3*c k * M) (by intro u hu; simp [wt,liftPay,SparseStairs.w,hu];ring)]
  simp [wt,liftPay,SparseStairs.w,W];ring

lemma revenue (v : Fin R) {g : A k R → ℝ} (hg : ∀ a, 0 ≤ g a)
    {X : SparseStairs.Name k → ℕ} (M L : ℕ) (hx : ∀ j, L ≤ X j) :
    (M: ℝ) * ((∑ a, g a) - group g v) + L * group g v ≤ dot g (fun a => extend v X M a) := by
  rw [gamma,dot,Fintype.sum_option,Fintype.sum_prod_type]
  have he (u : Fin R) :
      M * group g u + (if u = v then ((L:ℝ)-M)*group g v else 0) ≤
        ∑ j : Local k, g (some (u,j)) * extend v X M (some (u,j)) := by
    by_cases h : u = v
    · subst u
      rw [ite_eq_left rfl,
        show (M:ℝ)*group g v+((L:ℝ)-M)*group g v = L*group g v by ring,group,mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_comm]
      simp only [extend,↓reduceIte]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx _) (hg _)
    simp only [ite_eq_right h,add_zero,extend,group,← sum_mul]
    exact le_of_eq (mul_comm _ _)
  have ht := sum_le_sum (s:=univ) fun u _ => he u
  rw [sum_add_distrib,← mul_sum] at ht
  simp only [sum_ite_eq',mem_univ,↓reduceIte] at ht
  change _ ≤ g none * (M:ℝ) + _
  linarith only [ht]

end TopKVoting.StairLevel
