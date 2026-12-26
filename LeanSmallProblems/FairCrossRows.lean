module

public import LeanSmallProblems.FairCrossMarket
public import LeanSmallProblems.FairJointMany

/-! Recoverability and a simultaneous system of failed owner rows
can coexist with a solution, even at the conjectured endpoint. -/
@[expose] public section
namespace FairMany.CrossMarket
open Set Growing Atlas

variable {k : ℕ} {a : Bool} {i j : Player} {A : Set (Item k)}
  {t : Bool → Bool} {W : Player → Set (Item k)}

lemma second_size (f : Feasible W) (l : ∀ q, (W q).Nonempty)
    (s : 1 ≤ (Free W).ncard) (big : k + 1 ≤ (W j).ncard) (d : i ≠ j) :
    (W i).ncard ≤ k := by
  obtain ⟨X,x,_,_,rest,more⟩ := boost f (strict k) {i} (by rwa [ncard_singleton])
  obtain ⟨z,r,e⟩ := more i rfl
  have full : live X = univ := eq_univ_of_forall fun q ↦ by
    change (X q).Nonempty
    by_cases h : q = i
    · rw [h,e]; exact insert_nonempty _ _
    rw [rest q h]
    exact l q
  have y := Joint.pair_size x full (q := 2 * k) (by rw [goods,players]) d
  rw [e,ncard_insert_of_notMem (r i),rest j d.symm] at y
  omega

lemma limit (hk : 0 < k) (own : i.2 = t i.1)
    (h : Reflow (value k) (seat k t) i 1 W) : value k i (W i) ≤ value k i (base k i) := by
  obtain ⟨f,s,g⟩ := h
  rw [standard]
  by_cases z : W i = ∅
  · rw [z]
    exact ((strict k i).monotone (empty_subset _)).trans (standard k i).le
  have l (q) : (W q).Nonempty := by
    by_cases e : q = i
    · exact e.symm ▸ ne_empty_iff_nonempty.mp z
    have u := (paid k t q).trans (g q e)
    rw [standard] at u
    by_contra! w
    rw [w] at u
    have lo : grade k q ∅ = 0 :=
      plain (short (by simp)) (fun _ ↦ by simp) (by simp)
    simp [value,lo] at u
    omega
  let j : Player := (!i.1, t (!i.1))
  have jn : ∀ b, (i.1, b) ≠ j := fun b ↦ by simp [j]
  have ij : i ≠ j := fun e ↦ jn i.2 (by simpa using e)
  have other : block k (!i.1) ⊆ W j := reserved (g j ij.symm)
  have large := ncard_le_ncard other
  rw [count] at large
  have small (b) : (W (i.1, b)).ncard ≤ k := second_size f l s large (jn b)
  have miss (b) : ¬ block k i.1 ⊆ W (i.1, b) := by
    intro p
    have a := (ncard_le_ncard p).trans (small b)
    rw [count] at a
    omega
  let q : Player := (i.1, !(t i.1))
  have qi : q ≠ i := fun e ↦ (by simp : (!(t i.1)) ≠ t i.1)
    ((congrArg Prod.snd e).trans own)
  have rq := g q qi
  change value k q (seat k t (i.1, !(t i.1))) ≤ _ at rq
  rw [in_key] at rq
  have keyq : key k i.1 ∈ W q := locked (i := q) rq (fun _ ↦ avoids f other (jn _)) (miss _)
  have u : grade k i (W i) = 0 :=
    plain (miss i.2) (fun _ ↦ avoids f other ij) fun v ↦ qi (f keyq v)
  rw [value,u,mul_zero,zero_add]
  exact small _

lemma one_claim (a : Bool) (x : Item k) (p : x ∈ block k a) :
    value k (!a, true) {key k (!a)} < value k (!a, true) {x} := by
  apply beats
  rw [token]
  have z : (({x} : Set (Item k)) ∩ block k a).Nonempty := ⟨x,rfl,p⟩
  simp only [grade, Bool.not_not,true_and,z,ite_true]
  split <;> omega

lemma fails (own : i.2 = t i.1) (other : t (!i.1) = false) :
    Fails (value k) (seat k t) k (seat k t i) := by
  rintro ⟨D,_,c,s⟩
  have e : seat k t i = block k i.1 := by simp [seat,own]
  obtain ⟨x,p,q⟩ := not_subset.mp (show ¬ seat k t i ⊆ D by
    intro a
    have b := (ncard_le_ncard a).trans c
    rw [e,count] at b
    omega)
  have v := (strict k (!i.1, true)).monotone
    (singleton_subset_iff.mpr (show x ∈ seat k t i \ D from ⟨p,q⟩))
  have bad := (one_claim i.1 x (e ▸ p)).trans_le (v.trans (s _))
  simp [seat,other] at bad

def who (i : Player) (a : Bool) : Bool := if a = i.1 then i.2 else false
def rows (k : ℕ) (i : Player) := seat k (who i)

theorem schedule (hk : 0 < k) : Schedule (value k) k (base k) (rows k) := by
  refine ⟨fun i ↦ ⟨part _ _, efficient _ _, paid _ _,?_,?_⟩⟩
  · exact fails (t := who i) (by simp [who]) (by simp [who])
  exact fun W ↦ limit hk (t := who i) (by simp [who])

theorem recover (k : ℕ) : Recoverable (value k) k (fun _ ↦ 1) (base k) := by
  intro Y h _ _ i bad
  have big : k < (Y i).ncard := fail_large (strict k) bad
  obtain ⟨A,p,c⟩ := exists_subset_card_eq (show k ≤ (Y i).ncard by omega)
  obtain ⟨W,r,e⟩ := reflow_trim (u := value k) (b := 1) h.1 p (by omega)
  refine ⟨W,r,?_⟩
  rw [standard,e,value,c]
  omega

def tip (k : ℕ) (a : Bool) : Item k := (a, some 0)

lemma passive (a : Bool) (hk : 0 < k) :
    grade k (a, false) {key k a,tip k a} = 1 := by
  have e : ¬ block k a ⊆ {key k a,tip k a} := by
    have x : (a,some (⟨1,by omega⟩ : Fin (k+1))) ∈ block k a := ⟨rfl,by simp⟩
    intro h
    have p := h x
    simp [key,tip, Fin.ext_iff] at p
  simp [grade, e]

lemma observers (a : Bool) (k : ℕ) : grade k (a, true) (block k a) = 3 := by simp [grade]

lemma plain_grade (i : Player) (A : Set (Item k)) (h : ¬ block k i.1 ⊆ A) :
    grade k i A ≤ 2 := by
  unfold grade
  split_ifs <;> grind

lemma safe_low (k : ℕ) (i : Player) (off : i.2 = false) {A : Set (Item k)}
    (small : A.ncard ≤ k) (none : key k i.1 ∉ A) :
    value k i A ≤ k := by
  have u : ¬ block k i.1 ⊆ A := fun h ↦ by
    have e := (ncard_le_ncard h).trans small
    rw [count] at e
    omega
  rw [value,plain u (fun e ↦ by simp [off] at e) none, mul_zero,zero_add]
  exact small

theorem fair_one (k : ℕ) : UniformEF 1 (value k) (seat k (fun _ ↦ true)) := by
  intro j
  by_cases h : j.2 = true
  · have s : seat k (fun _ ↦ true) j = block k j.1 := by simp [seat,h]
    rw [s]
    have p : tip k j.1 ∈ block k j.1 := ⟨rfl, by simp [tip]⟩
    refine ⟨{tip k j.1},singleton_subset_iff.mpr p,by simp,fun i ↦ ?_⟩
    have c : (block k j.1 \ {tip k j.1}).ncard = k := by
      rw [ncard_sdiff_singleton_of_mem p,count]
      omega
    by_cases b : i.2 = false
    · have g := paid k (fun _ ↦ true) i
      rw [standard] at g
      exact (safe_low k i b c.le (fun z ↦ key_off _ _ _ z.1)).trans g
    have e : i.2 = true := by simpa using b
    have small : ¬ block k i.1 ⊆ block k j.1 \ {tip k j.1} := by
      intro sub
      have l := ncard_le_ncard sub
      rw [count,c] at l
      omega
    apply le_of_lt
    apply beats
    rw [show seat k (fun _ ↦ true) i = block k i.1 by simp [seat,e],
      show grade k i (block k i.1) = 3 by simp [grade]]
    exact Nat.lt_succ_of_le (plain_grade i _ small)
  refine ⟨_,Subset.rfl,by simp [seat,h],fun i ↦ (strict k i).monotone ?_⟩
  simp

end FairMany.CrossMarket
