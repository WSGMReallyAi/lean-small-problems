module

public import LeanSmallProblems.FairSceneBinary

/-! Neither closeness of bundles nor participation of a proper coalition
can be imposed on utility-preserving moves between marked outcomes. -/
@[expose] public section
namespace FairMany.Deletion
open Set Function
variable {I G T : Type} {X : T → I → Set G} {K : T → Masks I G}
  {p : T → Table I} {b : ℕ} {w : T → I → ℕ} {u : I → Set G → ℕ}

theorem partition_count [Finite I] [Finite G] (full : ∀ t, Partitioned (X t))
    (inj : Injective X) : Nat.card T ≤ Nat.card I ^ Nat.card G := by
  classical
  choose a h using fun t ↦ (full t).2
  have one : Injective a := by
    intro s t e
    apply inj
    funext i
    ext x
    constructor
    · intro m
      have z := (full s).1 (h s x) m
      rw [e] at z
      exact z ▸ h t x
    intro m
    have z := (full t).1 (h t x) m
    rw [← e] at z
    exact z ▸ h s x
  rw [← Nat.card_fun]
  exact Nat.card_le_card_of_injective a one

theorem Menu.count [Finite I] [Finite G] (h : Menu X p w u)
    (diff : Injective fun t ↦ (p t, w t)) :
    Nat.card T ≤ Nat.card I ^ Nat.card G := by
  apply partition_count h.full
  intro s t e
  apply diff
  apply Prod.ext
  · exact (record h.strict _).unique (h.records s) (by rw [e]; exact h.records t)
  funext i
  exact le_antisymm ((h.order i s t).mp (by rw [e])) ((h.order i t s).mp (by rw [e]))

variable [Nontrivial I]

lemma Frame.apart [Finite G] (f : Frame X p K b) {s t : T} (e : s ≠ t) (i : I) :
    2 * b < (X s i \ X t i).ncard := by
  obtain ⟨j,a⟩ := exists_ne i
  exact (f.wide s i t j (.inl e)).trans_le (ncard_le_ncard
    (fun _ m ↦ ⟨m.1,fun n ↦ a ((f.full t).1 m.2 n)⟩))

variable [Finite I]

theorem distant_menu [Finite T] (v : ∀ t, Valid (p t)) (R : ℕ) :
    ∃ G : Type, Finite G ∧ ∃ (X : T → I → Set G) (u : I → Set G → ℕ),
      Menu X p (fun _ _ ↦ 0) u ∧ (∀ t, Market u (X t)) ∧
      (∀ s t i, u i (X s i) = u i (X t i)) ∧
      ∀ s Y, Feasible Y → (∀ i, u i (X s i) ≤ u i (Y i)) →
        Y = X s ∨ ∀ i, R < (X s i \ Y i).ncard := by
  classical
  obtain ⟨a,bound⟩ := (finite_range (fun x : T × I ↦ p x.1 x.2 univ)).bddAbove
  let b := a + R + 1
  let r (t : T) (c : Option T) := decide (c = some t)
  have inj : Injective r := by
    intro s t e
    simpa [r] using congrFun e (some s)
  have f : Frame (Code.block b r) p (Code.masks b p) b :=
    Code.frame inj v fun t j S ↦
      (((v t).rows j).mono (subset_univ S)).trans
        ((bound (mem_range_self (t,j))).trans (by unfold b; omega))
  obtain ⟨u,h⟩ := f.menu (fun _ _ ↦ 0)
  refine ⟨_,inferInstance,_,u,h,fun t ↦ ⟨h.strict,h.zero,h.dr,h.full t,
    (h.efficient_iff t).mpr (fun _ _ _ ↦ le_rfl)⟩,?_,?_⟩
  · exact fun s t i ↦ le_antisymm ((h.order i s t).mpr le_rfl) ((h.order i t s).mpr le_rfl)
  intro s Y y e
  obtain ⟨t,rfl⟩ := h.exhaustive Y y fun i ↦ ⟨s,e i⟩
  by_cases d : s = t
  · exact .inl (by rw [d])
  exact .inr fun i ↦ lt_of_le_of_lt (by unfold b; omega) (f.apart d i)

/-- A prescribed vector is locally isolated, even in the presence of
an envy-free allocation with exactly the same utility vector. -/
theorem isolated (d : I → ℕ) (zero : ∃ i, d i = 0) (R : ℕ) :
    ∃ G : Type, Finite G ∧ ∃ (u : I → Set G → ℕ) (A B : I → Set G),
      Market u A ∧ Market u B ∧ Same u A B ∧ UniformEF 0 u B ∧
      (∀ k : I → ℕ, Common (fun j D ↦ D.ncard ≤ k j) A (contours u A) ↔ d ≤ k) ∧
      ∀ Y, Feasible Y → (∀ i, u i (A i) ≤ u i (Y i)) →
        (∃ i, (A i \ Y i).ncard ≤ R) → Y = A := by
  obtain ⟨p,v,e⟩ := (uniform_iff d).mpr zero
  obtain ⟨q,g,z⟩ := (uniform_iff (fun _ : I ↦ 0)).mpr ⟨Classical.arbitrary I,rfl⟩
  let P (t : Bool) := if t then q else p
  have ok : ∀ t, Valid (P t) := by rintro (_|_) <;> simp [P,v,g]
  obtain ⟨G,l,X,u,h,m,s,a⟩ := distant_menu ok R
  refine ⟨G,l,u,X false,X true,m _,m _,s true false,?_,?_,?_⟩
  · exact ((h.records true).common (fun _ ↦ 0)).mpr (fun j ↦ (congrFun z j).le)
  · intro k; rw [(h.records false).common,← e]; rfl
  rintro Y y w ⟨i,b⟩
  exact (a false Y y w).resolve_right fun c ↦ (c i).not_ge b

end FairMany.Deletion
