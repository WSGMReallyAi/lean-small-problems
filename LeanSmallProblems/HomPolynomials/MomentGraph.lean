module
public import LeanSmallProblems.HomPolynomials.Curve

/-! # Removing the vertex weights simultaneously for all graphs

The edge set indexes edge instances. No injectivity of the pair of
incidence maps is required. -/

@[expose] public section
noncomputable section
namespace HomMomentGraph
open Finset HomCurve
variable {K L R E : Type*} [Field K] {b k q : ℕ}

def Matches {D : Type*} (k : ℕ) (lam : Fin b → K) (y : Fin b → D → K)
    (x : Fin q → D → K) : Prop :=
  ∀ (s : Finset (Fin k)) (_ : s.Nonempty) (f : Fin k → D),
    ∑ i, ∏ a ∈ s, x i (f a) = ∑ j, lam j * ∏ a ∈ s, y j (f a)

theorem fiber (s : Finset E) (nz : s.Nonempty) (size : s.card ≤ k)
    {D : Type*} {lam : Fin b → K} {y : Fin b → D → K} {x : Fin q → D → K}
    (matchXY : Matches k lam y x) (g : E → D) :
    ∑ i, ∏ a ∈ s, x i (g a) = ∑ j, lam j * ∏ a ∈ s, y j (g a) := by
  classical
  have ne : Nonempty (↥s) := by simpa [Finset.Nonempty] using nz
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥s) ≤ Fintype.card (Fin k) by simpa)
  let f := fun j => g (Function.invFun e j).val
  have h (u : D → K) : ∏ a ∈ s, u (g a) = ∏ j ∈ univ.map e, u (f j) := by
    rw [prod_map,← prod_attach]
    simp only [f,univ_eq_attach]
    exact prod_congr rfl fun a _ => by rw [Function.leftInverse_invFun e.injective a]
  simp_rw [h]
  exact matchXY _ (univ_nonempty.map) _

variable [Fintype E] [Fintype L] [DecidableEq L]

def Bounded (k : ℕ) (l : E → L) : Prop :=
  ∀ v, (univ.filter fun a => l a = v).Nonempty ∧ (univ.filter fun a => l a = v).card ≤ k

theorem factor {D : Type*} (lam : Fin b → K) (x : Fin b → D → K) (g : E → D) (l : E → L) :
    ∑ f : L → Fin b, (∏ i, lam (f i)) * ∏ a, x (f (l a)) (g a) =
      ∏ i, ∑ j, lam j * ∏ a with l a = i, x j (g a) := by
  rw [Fintype.prod_sum (κ := fun _ => Fin b)]
  refine sum_congr rfl fun f _ => ?_
  rw [prod_mul_distrib]
  congr 1
  rw [← univ.prod_fiberwise l (fun a => x (f (l a)) (g a))]
  exact prod_congr rfl fun i _ => prod_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

theorem half {D : Type*} {lam : Fin b → K} {y : Fin b → D → K} {x : Fin q → D → K}
    (matchXY : Matches k lam y x) {l : E → L} (hl : Bounded k l) (g : E → D) :
    ∑ f : L → Fin q, ∏ a, x (f (l a)) (g a) =
    ∑ f : L → Fin b, (∏ i, lam (f i)) * ∏ a, y (f (l a)) (g a) := by
  have X := factor (fun _ => (1 : K)) x g l
  have Y := factor lam y g l
  simp only [prod_const_one,one_mul] at X
  rw [X,Y]
  exact prod_congr rfl fun i _ => fiber _ (hl i).1 (hl i).2 matchXY g

variable [Fintype R] [DecidableEq R]

def graph {p : ℕ} (l : E → L) (r : E → R)
    (y : Fin b → Fin p → K) (lam : Fin b → K) (mu : Fin p → K) : K :=
  ∑ g : R → Fin p, (∏ j, mu (g j)) *
    ∑ f : L → Fin b, (∏ i, lam (f i)) * ∏ a, y (f (l a)) (g (r a))

theorem swap {p : ℕ} (l : E → L) (r : E → R)
    (y : Fin b → Fin p → K) (lam : Fin b → K) (mu : Fin p → K) :
    graph l r y lam mu = graph r l (fun i j => y j i) mu lam := by
  unfold graph
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem eraseLeft {p : ℕ} {l : E → L} (r : E → R)
    {y : Fin b → Fin p → K} {lam : Fin b → K} (mu : Fin p → K)
    {x : Fin q → Fin p → K} (h : Matches k lam y x) (hl : Bounded k l) :
    graph l r x 1 mu = graph l r y lam mu := by
  unfold graph
  refine sum_congr rfl fun g _ => congrArg (_ * ·) ?_
  simpa using half h hl (g ∘ r)

theorem common [IsAlgClosed K] (hk : 1 ≤ k)
    (size : q = (k - 1) * b + 1) (y : Fin b → Fin b → K) (lam mu : Fin b → K)
    (left : NoCancel (weights lam q)) (right : NoCancel (weights mu q)) :
    ∃ z : Fin q → Fin q → K, ∀ {E L R : Type} [Fintype E] [Fintype L]
      [DecidableEq L] [Fintype R] [DecidableEq R] (l : E → L) (r : E → R),
      Bounded k l → Bounded k r → graph l r z 1 1 = graph l r y lam mu := by
  obtain ⟨x,hx⟩ := simulate hk lam y size left
  obtain ⟨z,hz⟩ := simulate hk mu (fun i j => x j i) size right
  refine ⟨fun i j => z j i,?_⟩
  intro E L R _ _ _ _ _ l r hl hr
  rw [← eraseLeft r mu hx hl,swap l r x,← eraseLeft (y := fun i j => x j i) l 1 hz hr,swap]

theorem scale [IsAlgClosed K] {p d : ℕ} (hd : 0 < d) (le : b ≤ q)
    (mu : Fin b → K) (x : Fin b → Fin p → K) :
    ∃ z : Fin q → Fin p → K, ∀ {E : Type} (s : Finset E) (_ : s.card = d) (g : E → Fin p),
      ∑ i, ∏ a ∈ s, z i (g a) = ∑ j, mu j * ∏ a ∈ s, x j (g a) := by
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (mu i) hd
  let z (i : Fin q) (j : Fin p) :=
    if h : i.val < b then u ⟨i,h⟩ * x ⟨i,h⟩ j else 0
  refine ⟨z,?_⟩
  intro E s eq g
  let e : Fin b ↪ Fin q := Fin.castLEEmb le
  rw [← sum_subset (s₁ := univ.map e) (subset_univ _) ?_,sum_map]
  · apply sum_congr rfl
    intro i _
    have h (j) : z (e i) j = u i * x i j := by simp [z,e,i.isLt]
    simp_rw [h,prod_mul_distrib,prod_const,eq,hu]
  · intro i _ hi
    have h : ¬i.val < b := fun lt =>
      hi (mem_map.mpr ⟨⟨i.val,lt⟩,mem_univ _,Fin.ext rfl⟩)
    obtain ⟨a,ha⟩ := card_pos.mp (hd.trans_eq eq.symm)
    exact prod_eq_zero ha (by simp [z,h])

/-- The opposite side may have one arbitrary positive common degree. -/
theorem oneSide [IsAlgClosed K] {d : ℕ} (hd : 0 < d) (hk : 2 ≤ k)
    (size : q = (k - 1) * b + 1) (y : Fin b → Fin b → K) (lam mu : Fin b → K)
    (left : NoCancel (weights lam q)) :
    ∃ z : Fin q → Fin q → K, ∀ {E L R : Type} [Fintype E] [Fintype L]
      [DecidableEq L] [Fintype R] [DecidableEq R] (l : E → L) (r : E → R),
      Bounded k l → (∀ j, (univ.filter fun a => r a = j).card = d) →
      graph l r z 1 1 = graph l r y lam mu := by
  have le : b ≤ q := by
    have := Nat.mul_le_mul_right b (show 1 ≤ k-1 by omega)
    rw [one_mul] at this
    omega
  obtain ⟨x,hx⟩ := simulate (by omega : 1 ≤ k) lam y size left
  obtain ⟨z,hz⟩ := scale hd le mu (fun i j => x j i)
  refine ⟨fun i j => z j i,?_⟩
  intro E L R _ _ _ _ _ l r hl hr
  rw [← eraseLeft r mu hx hl,swap l r x,swap l r]
  unfold graph
  refine sum_congr rfl fun g _ => congrArg (_ * ·) ?_
  have H := factor (fun _ => (1 : K)) z (g ∘ l) r
  have X := factor mu (fun i j => x j i) (g ∘ l) r
  simp only [prod_const_one,one_mul] at H
  simp only [Pi.one_apply,prod_const_one,one_mul]
  exact H.trans ((prod_congr rfl fun i _ => hz _ (hr i) (g ∘ l)).trans X.symm)

end HomMomentGraph
