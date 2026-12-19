module

public import LeanSmallProblems.FairPivot

/-! Free an ordinary good by rotating favorite proper subsets. -/
@[expose] public section
namespace FairMany.Growing
open Set Function

variable {I G R : Type*} [LinearOrder R] [Finite I] [Finite G]
  {u : I → Set G → R} {Z Y : I → Set G} {j t : I} {x : G} {k r : ℕ}

omit [Finite G] in
private lemma cycle_in {S : Set I} (ne : S.Nonempty) (f : I → I) (closed : MapsTo f S S) :
    ∃ T ⊆ S, T.Nonempty ∧ MapsTo f T T ∧ InjOn f T := by
  obtain ⟨T,⟨sub,a,b⟩,small⟩ := Set.Finite.exists_minimalFor id
    {T | T ⊆ S ∧ T.Nonempty ∧ MapsTo f T T} (by toFinite_tac) ⟨S,Subset.rfl,ne,closed⟩
  have back : T ⊆ f '' T := small (j := f '' T)
    ⟨b.image_subset.trans sub,a.image _,fun _ h ↦ ⟨_,b.image_subset h,rfl⟩⟩ b.image_subset
  exact ⟨T,sub,a,b,
    injOn_of_ncard_image_eq (congrArg Set.ncard (Subset.antisymm b.image_subset back))⟩


/-- A closed group can exchange favorite proper subsets when every
member values one such subset above all singletons. -/
theorem rotate (hu : ∀ i, StrictMono (u i)) (h : Short u Z x r)
    (stuck : Stuck u) (old : Z t = {x}) (no : ∀ i, i ≠ t → u i {x} < u i (Z i))
    {S : Set I} (ne : S.Nonempty) (big : S ⊆ Big Z)
    (pick : ∀ i ∈ S, ∃ l ∈ S, ∃ A, A ⊂ Z l ∧ (∀ y, u i {y} < u i A) ∧
      ∀ m ∈ Big Z, ∀ D, D ⊂ Z m → u i D ≤ u i A) : False := by
  classical
  let : Nonempty I := ⟨t⟩
  choose! f bf C sub top best using pick
  obtain ⟨T,inc,⟨q,hq⟩,cl,inj⟩ := cycle_in ne f (fun i b ↦ bf i b)
  let W (i : I) := if i ∈ T then C i else Z i
  have wt : W t = {x} := by
    have nt : t ∉ T := fun a ↦ (h.blocks old _).mp (big (inc a)) rfl
    simp [W,nt,old]
  have low (y) (e : y ≠ x) (i) : u i {y} < u i (W i) := by
    unfold W; split
    · rename_i a; exact top i (inc a) _
    exact h.lowOrd y e i
  have safe (l) (b : l ∈ Big Z) (A) (a : A ⊂ Z l) : Safe u W A := by
    intro m
    unfold W; split
    · rename_i e; exact best m (inc e) l b A a
    exact h.proper l b _ a m
  have feas : Feasible W := by
    intro i l y a b
    unfold W at a b
    split at a <;> split at b
    · rename_i m n; exact inj m n (h.alloc ((sub _ (inc m)).1 a) ((sub _ (inc n)).1 b))
    · rename_i m n; exact False.elim (n (h.alloc ((sub _ (inc m)).1 a) b ▸ cl m))
    · rename_i m n; exact False.elim (m (h.alloc ((sub _ (inc n)).1 b) a ▸ cl n))
    exact h.alloc a b
  have nw (i) : (W i).Nonempty := by
    unfold W; split
    · rename_i a
      exact ne_empty_iff_nonempty.mp fun z ↦ (top i (inc a) x).not_ge
        ((hu i).monotone (by simp [z]))
    exact h.ne i
  have good : Short u W x (Nat.card G) := by
    refine ⟨⟨feas,nw,?_,?_⟩,fun _ ↦ ncard_le_card _,low⟩
    · intro i bi A a
      unfold W at a
      split at a
      · rename_i e; exact safe _ (big (inc (cl e))) _ (a.trans (sub i (inc e)))
      rename_i e
      have v : W i = Z i := ite_eq_right e
      exact safe i (show (Z i).ncard ≠ 1 by rw [← v]; exact bi) A a
    intro i bi y a
    exact low y fun e ↦ (show (W i).ncard ≠ 1 from bi)
      (by rw [feas a (show y ∈ W t by rw [wt,e]; simp),wt,ncard_singleton])
  obtain ⟨z,m,out⟩ := exists_of_ssubset (sub q (inc hq))
  have free : z ∈ Free W := by
    intro l a
    unfold W at a
    split at a
    · rename_i e
      exact out (by rwa [inj hq e (h.alloc m ((sub l (inc e)).1 a))])
    rename_i e
    exact e (h.alloc m a ▸ cl hq)
  obtain ⟨l,e,g⟩ := good.access hu stuck wt ⟨z,free⟩
  apply g.not_gt
  unfold W; split
  · rename_i a; exact top l (inc a) _
  exact no l e


/-- When there is no free good, two missing roots consume the entire
deficit. All other blocks are full, and each missing root has at least
one item outside the stock. -/
theorem tight_two (hu : ∀ l, StrictMono (u l)) (hz : Good u Z)
    (hy : Feasible Y) (hv : ∀ l, u l (Z l) ≤ u l (Y l))
    (bad : Fails u Y k (Y j)) (size : (Y j).ncard = k + r)
    (no : ¬ (Free Z).Nonempty) (stocked : Y j ⊆ Items Z (Big Z))
    (budget : (Big Z).ncard * r = k + r + 2) (hr : 3 ≤ r) (n : 3 ≤ (Big Z).ncard)
    (S : Set I) (s : S ⊆ Big Z) (two : S.ncard = 2)
    (small : ∀ i ∈ S, (Y j ∩ Z i).ncard < r) :
    (∀ i ∈ Big Z, i ∉ S → Z i ⊆ Y j ∧ (Z i).ncard = r) ∧
      ∀ i ∈ S, r ≤ (Z i).ncard := by
  let L := {i ∈ Big Z | ¬ (Z i ⊆ Y j ∧ (Z i).ncard = r)}
  let U := {i ∈ Big Z | ¬ Z i ⊆ Y j}
  have lim : L.ncard ≤ 2 := by
    have b := deficit hz hv bad size (by omega)
    rw [inter_eq_self_of_subset_left stocked] at b
    unfold L; omega
  have eq : S = L := by
    refine eq_of_subset_of_ncard_le (fun i a ↦ ⟨s a,fun e ↦ ?_⟩) (by omega)
    have v := small i a
    rw [inter_eq_self_of_subset_right e.1,e.2] at v
    exact v.false
  have full (i) (b : i ∈ Big Z) (e : i ∉ S) : Z i ⊆ Y j ∧ (Z i).ncard = r :=
    by_contradiction fun a ↦ e (eq.symm ▸ (show i ∈ L from ⟨b,a⟩))
  have all : U = L := by
    refine eq_of_subset_of_ncard_le (fun _ a ↦ ⟨a.1,fun g ↦ a.2 g.1⟩) ?_
    by_contra! e
    have c := uncovered_slots hu hz hy hv (show U.ncard ≤ 1 by omega)
    rw [not_nonempty_iff_eq_empty.mp no,ncard_empty] at c
    omega
  have card := ncard_sdiff_add_ncard_of_subset s
  have step := congrArg (fun a ↦ a * r) card
  change ((Big Z \ S).ncard + S.ncard) * r = (Big Z).ncard * r at step
  rw [two,Nat.add_mul] at step
  refine ⟨full,fun i a ↦ ?_⟩
  have out : ¬ Z i ⊆ Y j := (show i ∈ U by rwa [all,← eq]).2
  have cover : Y j ⊆ (Y j ∩ Z i) ∪ Items (fun l ↦ Y j ∩ Z l) (S \ {i}) ∪
      Items Z (Big Z \ S) := by
    intro y v
    obtain ⟨l,b,t⟩ := stocked v
    by_cases z : l ∈ S
    · by_cases g : l = i
      · exact .inl (.inl ⟨v,g ▸ t⟩)
      exact .inl (.inr ⟨l,⟨z,g⟩,v,t⟩)
    exact .inr ⟨l,⟨b,z⟩,t⟩
  have c := (ncard_le_ncard cover).trans ((ncard_union_le _ _).trans
    (Nat.add_le_add (ncard_union_le _ _) (count Z (Big Z \ S) r
      (fun l g ↦ (full _ g.1 g.2).2.le))))
  have b := count (fun l ↦ Y j ∩ Z l) (S \ {i}) (r - 1)
    (fun l g ↦ Nat.le_sub_one_of_lt (small l g.1))
  rw [ncard_sdiff_singleton_of_mem a,two,show 2 - 1 = 1 by omega,one_mul] at b
  have lt := ncard_lt_ncard (show Y j ∩ Z i ⊂ Z i from
    ⟨inter_subset_right,fun g ↦ out (g.trans inter_subset_left)⟩)
  omega

end FairMany.Growing
