module

public import LeanSmallProblems.FairFrontierFace

/-! The strengthened single-agent rows are distinct from ordinary owner
rows. One coordinate binds for every simultaneous move. Other permitted
owners cannot even recover their floors alone at that point. -/
@[expose] public section
namespace FairMany.Front
open Set Growing

variable {I G R : Type*} [LinearOrder R] {u : I → Set G → R} {E : Policy I G}
  {K : I → ℕ} {F X Y W : I → Set G} {b k : ℕ} {i j : I}

lemma Face.member (p : Face u E b F {i} Y) : i ∈ E Y := by
  obtain ⟨W,w⟩ := p.witness
  obtain ⟨l,⟨rfl,a⟩,_⟩ := p.hit w
  exact a

lemma Face.exact (p : Face u E b F {i} Y) (w : Move u E b F Y W) :
    u i (W i) = u i (F i) := by
  obtain ⟨l,⟨rfl,_⟩,g⟩ := p.hit w
  exact g

theorem Face.owner (p : Face u E b F {i} Y) (v : Valid u K E) :
    OwnerRow u (K i) F i b Y := by
  refine ⟨p.part,p.po,p.base,v.sound Y p.member,fun W w ↦ le_of_not_gt fun z ↦ ?_⟩
  exact z.ne' (p.exact (Move.from_one w p.base z.le p.member))

theorem Face.alone (p : Face u E b F {i} Y) (e : j ∈ E Y) (n : i ≠ j)
    (w : Reflow u Y j b W) : u j (W j) < u j (F j) := by
  apply lt_of_not_ge
  intro h
  have eq := p.exact (Move.from_one w p.base h e)
  exact (p.up i rfl).not_ge ((w.2.2 i n).trans eq.le)

variable [Finite G]

theorem Face.trim (p : Face u E b F {i} Y) (e : j ∈ E Y) (n : i ≠ j)
    {A : Set G} (a : A ⊆ Y j) (size : A.ncard + b ≤ (Y j).ncard) :
    u j A < u j (F j) := by
  obtain ⟨W,w,z⟩ := reflow_trim (u := u) p.part.1 a size
  exact z ▸ p.alone e n w

variable [Finite I]

theorem Face.tight (p : Face u E b F {i} Y) (hu : ∀ i, StrictMono (u i))
    (w : Move u E b F Y W) : (Free W).ncard = b := by
  have c := p.count hu ⟨w.feasible,Nat.zero_le _,w.paid,w.keep⟩
  have r := ncard_le_ncard (show {i} ∩ E Y ⊆ ({i} : Set I) from inter_subset_left)
  rw [ncard_singleton] at r
  exact le_antisymm (by omega) w.spare

/-- A single profile and the same policy govern all the rows and all
simultaneously attainable sets of strict improvements. -/
structure System (u : I → Set G → R) (E : Policy I G) (b : ℕ) (F : I → Set G)
    (M : I → I → Set G) : Prop where
  peak : Peak u E b F
  row : ∀ i, Face u E b F {i} (M i)

variable {M : I → I → Set G}

omit [Finite I] [Finite G] in
lemma System.schedule (h : System u E 1 F M) (v : Valid u (fun _ ↦ k) E) :
    Schedule u k F M := ⟨fun i ↦ (h.row i).owner v⟩

theorem system [Nonempty I] (hu : ∀ i, StrictMono (u i)) (v : Valid u K E)
    (pos : 0 < b) (cap : ∀ i, b ≤ K i + 1)
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ BudgetEF K u Y) :
    ∃ F M, System u E b F M := by
  obtain ⟨F,p⟩ := exists_peak hu v cap
  have rows (i : I) : ∃ Y, Face u E b F {i} Y :=
    p.group hu v no (singleton_nonempty i) (by rw [ncard_singleton]; exact pos)
  choose M r using rows
  exact ⟨F,M,p,r⟩

theorem joined [Nonempty I] (hu : ∀ i, StrictMono (u i))
    (no : ¬ ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y) :
    ∃ F M, System u (failures u (fun _ ↦ k)) 1 F M ∧ Schedule u k F M := by
  obtain ⟨F,M,h⟩ := system hu (all_valid u (fun _ ↦ k)) (by omega : 0 < 1)
    (fun _ ↦ by omega) no
  exact ⟨F,M,h,h.schedule (all_valid _ _)⟩

end FairMany.Front
