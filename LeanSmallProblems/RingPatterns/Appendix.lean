module
public import LeanSmallProblems.RingPatterns.Profiles
import Mathlib.Tactic.FinCases

/-! 附录 A、B 的支撑数、构造数与交集。用度数矩证明二十个代表互不等价。 -/
@[expose] public section
namespace RingPatterns
open Cert

def degree (r : Word) (i : Fin 5) : ℕ := ∑ j, if r i = r j then 1 else 0

def moments (r c : Word) : ℕ × ℕ :=
  (∑ i, degree r i ^ 2 * degree c i, ∑ i, degree r i)

private theorem degree_eq {r a : Word} {e : Order5} (h : Same r (a ∘ e)) (i : Fin 5) :
    degree r i = degree a (e i) := by
  unfold degree
  rw [← Equiv.sum_comp e (fun j => if a (e i) = a j then (1 : ℕ) else 0)]
  exact Finset.sum_congr rfl fun j _ => if_congr (h i j) rfl rfl

private theorem moments_eq {r c a b : Word} {e : Order5}
    (h : Same r (a ∘ e)) (g : Same c (b ∘ e)) : moments r c = moments a b := by
  unfold moments
  simp only [degree_eq h, degree_eq g]
  exact Prod.ext (Equiv.sum_comp e fun i => degree a i ^ 2 * degree b i)
    (Equiv.sum_comp e (degree a))

private theorem distinguish : ∀ i j : Fin 20,
    (moments (rows i) (cols i) = moments (rows j) (cols j) ∧
      moments (cols i) (rows i) = moments (cols j) (rows j)) ∨
    (moments (rows i) (cols i) = moments (cols j) (rows j) ∧
      moments (cols i) (rows i) = moments (rows j) (cols j)) → i = j := by
  intro i
  fin_cases i <;> decide +kernel

theorem supports_distinct {i j : Fin 20} {s t : Word}
    (u : Rel (rows i) (cols i) s (rows j) (cols j) t) : i = j := by
  obtain ⟨e,_,rc⟩ := u
  apply distinguish
  rcases rc with ⟨r,c⟩ | ⟨r,c⟩
  · exact .inl ⟨moments_eq r c,moments_eq c r⟩
  · exact .inr ⟨moments_eq r c,moments_eq c r⟩

theorem supports_valid : ∀ i, Valid (rows i) (cols i) := by
  unfold Valid
  decide +kernel

theorem support_mem (i j : Fin 52) : (i,j) ∈ supportList ↔ Valid (words i) (words j) := by
  simp [supportList,List.mem_finRange,Valid]

/-- 普通的 1019 个代表各有两套构造。A 和两个 B 由引理 2 直接补入。 -/
theorem appendix_records : ∀ i : Fin 6,
    ((List.finRange 20).map fun d => block d i).sum = ![1019,2,2,2,5,10] i := by
  intro i
  fin_cases i <;> decide +kernel

theorem appendix_counts : compareCounts (cases5 2) (cases5 0) = (59206,240,480) ∧
    total (cases5 2).accept = 59446 ∧ total (cases5 0).accept = 59686 := by
  unfold compareCounts
  simp only [total_eq]
  decide +kernel


theorem supports_nodup : supportList.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact ((List.nodup_finRange _).filter _).map (fun _ _ e => (Prod.mk.inj e).2)
  · apply List.Pairwise.imp _ (List.nodup_finRange 52)
    intro i j h
    apply List.disjoint_left.mpr
    rintro ⟨a,b⟩ u v
    simp only [List.mem_map, Prod.mk.injEq] at u v
    obtain ⟨_,_,rfl,_⟩ := u
    obtain ⟨_,_,rfl,_⟩ := v
    exact h rfl

/-- 每个有效支撑依次列出 52 个符号词对应的类型。 -/
def tags : List (Fin 6) :=
  supportList.flatMap fun ij =>
    (List.finRange 52).map fun z => Fin.ofNat 6 (wit (rep (red ij.1 ij.2)) z >>> 80)

theorem tags_count (t : Fin 6) : (tags.filter (· == t)).length = count t := by
  unfold tags count
  rw [List.filter_flatMap, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro ij _
  rw [List.filter_map, List.length_map]
  unfold block
  congr 2
  funext z
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, beq_iff_eq, Fin.ext_iff, Fin.val_ofNat,
    Nat.mod_eq_of_lt (bound _ _)]

private theorem by_tag (keep : Fin 6 → Bool) (l : List (Fin 6)) :
    (l.filter keep).length = ((List.finRange 6).map fun i =>
      if keep i then (l.filter (· == i)).length else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have step (i : Fin 6) :
        (if keep i then ((a::l).filter (· == i)).length else 0) =
        (if keep i then (l.filter (· == i)).length else 0) +
          (if a = i ∧ keep i then 1 else 0) := by
      by_cases h : a = i <;> cases keep i <;> simp [h]
    simp only [step, List.sum_map_add, ← ih]
    have one : ((List.finRange 6).map fun i =>
        if a = i ∧ keep i then (1 : ℕ) else 0).sum = if keep a then 1 else 0 := by
      rw [Finset.sum_list_map_count]
      simp [List.count_eq_one_of_mem (List.nodup_finRange _), List.mem_finRange, ite_and]
    rw [one]
    cases e : keep a <;> simp [e]

theorem total_filter (keep : Fin 6 → Bool) : total keep = (tags.filter keep).length := by
  rw [by_tag]
  simp only [total, tags_count]


/-- §4 的样例。两组行列标签分别为 (1,t; 1,t,0) 与 (x+y,-y; x-y,y,-y)。 -/
def sample : Pattern 5 :=
  ⟨![0,0,0,1,1], ![0,1,2,0,1], ![0,1,2,1,2], by decide +kernel⟩

theorem sample_occurs {T : Type} [CommRing T] (h : RegularPair T) : Occurs T sample := by
  rcases models h with m | m
  · apply use_hit (r := sample.row) (c := sample.col) (s := sample.sym) (k := 0x0280200222) _ m
    unfold Hit Same
    decide +kernel
  · apply use_hit (r := sample.row) (c := sample.col) (s := sample.sym) (k := 0x0510511444) _ m
    unfold Hit Same
    decide +kernel

theorem order_121 : ∃ a b, Describes (Rp 11) a ∧ Describes (Sp 11) b ∧
    compareCounts a b = (59236,240,480) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact prime_counts (p := 11) (by decide)


/-- 由五个测试的真值，逐个判定任意五格图案。 -/
theorem classification {T : Type} [CommRing T] {f : Flags} (h : RegularPair T)
    (hf : Describes T f) (p : Pattern 5) :
    Occurs T p ↔ ∀ i : Fin 5, Equivalent p (exceptional i) → f.accept i.succ := by
  constructor
  · exact fun g i e => (exceptional_iff hf i).mp (e.occurs.mp g)
  · intro g
    rcases theorem4 p with all | ⟨i,e⟩
    · exact all T h
    · exact e.occurs.mpr ((exceptional_iff hf i).mpr (g i e))

theorem six_distinct {T U : Type} [CommRing T] [CommRing U] {i j : Fin 6}
    (ht : Describes T (cases5 i)) (hu : Describes U (cases5 j))
    (eq : ∀ p : Pattern 5, Occurs T p ↔ Occurs U p) : i = j := by
  have a := ht.tests.1.symm.trans ((eq testA).trans hu.tests.1)
  have b := ht.tests.2.1.symm.trans ((eq testB₁).trans hu.tests.2.1)
  have u := ht.tests.2.2.2.1.symm.trans ((eq testU).trans hu.tests.2.2.2.1)
  have v := ht.tests.2.2.2.2.symm.trans ((eq testV).trans hu.tests.2.2.2.2)
  have sep : ∀ x y : Fin 6, ((cases5 x).nil ↔ (cases5 y).nil) →
      ((cases5 x).prod ↔ (cases5 y).prod) → ((cases5 x).ann ↔ (cases5 y).ann) →
      ((cases5 x).image ↔ (cases5 y).image) → x = y := by decide +kernel
  exact sep i j a b u v

end RingPatterns
