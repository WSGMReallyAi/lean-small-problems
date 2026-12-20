module

public import LeanSmallProblems.TopKVoting.Donate

/-! # Removing the copy masks from the quota test
Two ordinary capacities may overlap. Placing their windows at opposite ends
simultaneously minimizes the forced load for every cut.
-/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Quota
open Paper Load

variable {n k D : ℕ} {σ : Profile k n} {a b : Fin n}
  {p q : ℕ} {T : Finset (Slot n)}

def window (a b : Fin n) (p q : ℕ) (j : Fin D) :=
  (if j.val < p then ({a} : Finset _) else ∅) ∪
  (if D - q ≤ j.val then ({b} : Finset _) else ∅)

lemma interval (D l r : ℕ) :
    (univ.filter fun j : Fin D => l ≤ j.val ∧ j.val < D - r).card = D - (l + r) := by
  have e : (univ.filter fun j : Fin D => l ≤ j.val ∧ j.val < D-r).map
      Fin.valEmbedding = Ico l (D-r) := by
    ext t
    simp only [mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply,mem_Ico]
    constructor
    · rintro ⟨j,h,rfl⟩; exact h
    exact fun h => ⟨⟨t,by omega⟩,h,rfl⟩
  rw [← card_map (f := Fin.valEmbedding),e,Nat.card_Ico]
  omega

lemma window_lim (ne : a ≠ b) (c : Fin n) (P : Fin n → ℕ) :
    (univ.filter fun j : Fin D => c ∈ window a b (P a) (P b) j).card ≤ P c := by
  by_cases h : c = a
  · subst c
    have z := interval D 0 (D - P a)
    apply le_trans _ (show D - (0 + (D - P a)) ≤ P a by omega)
    rw [← z]
    apply card_le_card
    intro j hj
    have hh : j.val < P a := by
      by_contra hn
      replace hj := (mem_filter.mp hj).2
      unfold window at hj
      split_ifs at hj <;> simp_all
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  by_cases e : c = b
  · subst c
    have z := interval D (D - P b) 0
    apply le_trans _ (show D - (D - P b + 0) ≤ P b by omega)
    rw [← z]
    apply card_le_card
    intro j hj
    have hh : D - P b ≤ j.val := by
      by_contra hn
      replace hj := (mem_filter.mp hj).2
      unfold window at hj
      split_ifs at hj <;> simp_all
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have no (j : Fin D) : c ∉ window a b (P a) (P b) j := by
    unfold window; split_ifs <;> simp [h,e]
  simp [no]

def trapped (D : ℕ) (a b : Fin n) (p q : ℕ) (T : Finset (Slot n)) :=
  if (a,true) ∈ T ∧ (b,true) ∈ T then
    D - ((if (a,false) ∈ T then 0 else p) + (if (b,false) ∈ T then 0 else q))
  else 0

lemma row_iff {i : σ.voters} (eq : missing σ i = {a,b})
    (A : Copies σ D → Finset (Fin n)) (j : Fin D) :
    menu σ A (i, j) ⊆ T ↔
      ((a,true) ∈ T ∧ (b,true) ∈ T) ∧
      (a ∈ A (i, j) → (a,false) ∈ T) ∧ (b ∈ A (i, j) → (b,false) ∈ T) := by
  constructor
  · intro h
    refine ⟨⟨h ?_,h ?_⟩,fun ha => h ?_,fun hb => h ?_⟩ <;> simp_all [menu]
  intro h
  rintro ⟨c,e⟩ he
  simp only [menu,mem_filter,mem_univ,true_and,eq,mem_insert,mem_singleton] at he
  rcases he with ⟨rfl|rfl,hc⟩ <;> cases e <;> simp_all

lemma row_bound {i : σ.voters} (eq : missing σ i = {a,b})
    (A : Copies σ D → Finset (Fin n))
    (ha : (univ.filter fun j => a ∈ A (i, j)).card ≤ p)
    (hb : (univ.filter fun j => b ∈ A (i, j)).card ≤ q) :
    trapped D a b p q T ≤ (univ.filter fun j => menu σ A (i, j) ⊆ T).card := by
  classical
  unfold trapped
  split
  next hit =>
    let R (w : Fin n) := univ.filter fun j => w ∈ A (i, j) ∧ (w,false) ∉ T
    have hA : (R a).card ≤ if (a,false) ∈ T then 0 else p := by
      split <;> simp_all only [R,not_true_eq_false,and_false,filter_false,card_empty,
        le_refl,not_false_eq_true,and_true]
    have hB : (R b).card ≤ if (b,false) ∈ T then 0 else q := by
      split <;> simp_all only [R,not_true_eq_false,and_false,filter_false,card_empty,
        le_refl,not_false_eq_true,and_true]
    have sub : (univ : Finset (Fin D)) ⊆
        (univ.filter fun j => menu σ A (i, j) ⊆ T) ∪ (R a ∪ R b) := by
      intro j _
      simp only [R,mem_union,mem_filter,mem_univ,true_and,row_iff eq]
      tauto
    have u := (card_le_card sub).trans (card_union_le _ _)
    have v := card_union_le (R a) (R b)
    rw [card_univ,Fintype.card_fin] at u
    omega
  exact Nat.zero_le _

lemma row_sharp {i : σ.voters} (eq : missing σ i = {a,b})
    (A : Copies σ D → Finset (Fin n)) (h : ∀ j, A (i, j) = window a b p q j) :
    (univ.filter fun j => menu σ A (i, j) ⊆ T).card ≤ trapped D a b p q T := by
  unfold trapped
  split
  next hit =>
    rw [← interval]
    apply card_le_card
    intro j hj
    obtain ⟨_,ha,hb⟩ := (row_iff eq _ _).mp (mem_filter.mp hj).2
    rw [h] at ha hb
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · split
      · omega
      next hn => exact not_lt.mp fun ht => hn (ha (by simp [window,ht]))
    split
    · omega
    next hn => exact not_le.mp fun ht => hn (hb (by simp [window,ht]))
  next no =>
    have hn (j : Fin D) : ¬ menu σ A (i, j) ⊆ T := fun e => no ((row_iff eq _ _).mp e).1
    simp [hn]

def Region (σ : Profile k n) (D : ℕ) (P : σ.voters → Fin n → ℕ)
    (Q : Slot n → ℕ) (f : Copies σ D → Slot n) :=
  (∀ j, (f j).1 ∈ missing σ j.1) ∧
  (∀ i w, (univ.filter fun j => f (i,j) = (w,false)).card ≤ P i w) ∧
  ∀ c, (univ.filter fun j => f j = c).card ≤ Q c

lemma flatten (σ : Profile k n) (A : Copies σ D → Finset (Fin n)) (T : Finset (Slot n)) :
    (univ.filter fun j => menu σ A j ⊆ T).card =
      ∑ i, (univ.filter fun j => menu σ A (i, j) ⊆ T).card := by
  simp only [card_filter,Fintype.sum_prod_type]

/-- No masks or copy-indexed variables on the left side. The local capacity
may vary freely with the voter as well as the candidate. -/
theorem region_iff (D : ℕ) (P : σ.voters → Fin n → ℕ) (Q : Slot n → ℕ)
    (l r : σ.voters → Fin n) (ne : ∀ i, l i ≠ r i)
    (pair : ∀ i, missing σ i = {l i,r i}) :
    (∀ T, (∑ i, trapped D (l i) (r i) (P i (l i)) (P i (r i)) T) ≤ ∑ c ∈ T, Q c) ↔
    ∃ f, Region σ D P Q f := by
  classical
  constructor
  · intro h
    let A : Copies σ D → Finset (Fin n) := fun j =>
      window (l j.1) (r j.1) (P j.1 (l j.1)) (P j.1 (r j.1)) j.2
    have cut : Cut (menu σ A) Q := by
      intro T
      rw [flatten]
      exact le_trans (sum_le_sum fun i _ => row_sharp (pair i) A (fun _ => rfl)) (h T)
    obtain ⟨f,hf,cap⟩ := (cut_iff _ _).mp cut
    refine ⟨f,fun j => (mem_filter.mp (hf j)).2.1,?_,cap⟩
    intro i w
    apply le_trans _ (window_lim (D := D) (ne i) w (P i))
    apply card_le_card
    intro j hj
    have use := (mem_filter.mp (hf (i,j))).2.2
    rw [(mem_filter.mp hj).2] at use
    exact mem_filter.mpr ⟨mem_univ _,use.resolve_left (by simp)⟩
  rintro ⟨f,hf,hp,cap⟩ T
  let A : Copies σ D → Finset (Fin n) :=
    fun j => univ.filter fun w => f j = (w,false)
  have lim (i w) : (univ.filter fun j => w ∈ A (i, j)).card ≤ P i w := by
    simpa [A] using hp i w
  have ok : Fits (menu σ A) Q f := by
    refine ⟨fun j => mem_filter.mpr ⟨mem_univ _,hf j,?_⟩,cap⟩
    simp only [A,mem_filter,mem_univ,true_and]
    cases f j with | mk a b => cases b <;> simp
  have h := (cut_iff _ _).mpr ⟨f,ok⟩ T
  rw [flatten] at h
  exact le_trans (sum_le_sum fun i _ => row_bound (pair i) A (lim i _) (lim i _)) h

/-- A single criterion combining the structural exclusion and redistribution. -/
theorem combined [NeZero n] (hk : k + 2 = n) (hn : 5 ≤ n)
    (ok : ∀ (S : Finset (Fin n)) (g : Fin n → Fin n), 3 ≤ S.card →
      (∀ a ∈ S, g a ∈ S ∧ g a ≠ a ∧ 1 / 2 < TwoOmissions.cov σ a ∧
        Paths.test σ (4 / 3) a (g a) < 1) →
      (∀ T ⊂ S, T.Nonempty → ∃ a ∈ T, g a ∉ T) →
      (∃ w ∈ S, ∃ a ∈ S, Narrow σ w a (g a)) → Budgeted σ S g) :
    ∃ w, distortion σ w ≤ ENNReal.ofReal (11 / 3) := by
  have ac (T) : ¬ Cut.Bad σ (4 / 3) T := by
    intro bad
    obtain ⟨S,g,h⟩ := RingCut.core_of_bad bad
    have sub : Cut.Bad σ (4 / 3) S := ⟨h.1,fun a ha => ⟨_,h.2.1 a ha⟩⟩
    have size := Pairs.size_one (by norm_num) sub
    have cl (T) (ht : T ⊂ S) (nt : T.Nonempty) : ∃ a ∈ T, g a ∉ T := by
      by_contra! no
      exact h.2.2 T ht ⟨nt,fun a ha => ⟨g a,no a ha,(h.2.1 a (ht.1 ha)).2⟩⟩
    obtain ⟨w,hw,he⟩ := prune hk size
      (fun a ha => ⟨(h.2.1 a ha).1,(RingCut.floor_half hk h ha).le⟩)
      (ok S g size (fun a ha => ⟨(h.2.1 a ha).1,
        (Cycles.ne (by norm_num) (h.2.1 a ha).2).symm,RingCut.floor_half hk h ha,
        AllSizes.weak_edge (by norm_num) (h.2.1 a ha).2⟩) cl (obstruction hk h))
    exact he (h.2.1 w hw).2
  obtain ⟨w,h⟩ := RingCut.winner σ hk hn (by norm_num : (4:ℝ)/3 ≤ 4/3) ac
  refine ⟨w,?_⟩
  rwa [← Biased.pointwise,show (11 / 3 : ℝ) = 1 + 2 * (4 / 3) by norm_num]

end TopKVoting.Quota
