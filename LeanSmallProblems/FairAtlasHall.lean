module

public import LeanSmallProblems.FairAtlasProtect
public import LeanSmallProblems.FairAccessHall

/-! Exact inference from individual failures against arbitrary target sets.
The thresholds need not come from the same outcome. -/
@[expose] public section
namespace FairMany.Atlas
open Set Access
variable {I G R : Type*} [LinearOrder R] {S : Set I}
  {A : I → Set G} {d : I → ℕ} {u : I → Set G → R} {v : I → R}

def wants (d : I → ℕ) := {i | 0 < d i}

def evidence (A : I → Set G) (d : I → ℕ) (u : I → Set G → R) (v : I → R) :=
  ∀ i ∈ wants d, ∀ B ⊆ A i, B.ncard = d i → v i < u i B

def reached (S : Set I) (d : I → ℕ) (u : I → Set G → R) (v : I → R) :=
  ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = S ∧
    ∀ i ∈ wants d, v i < u i (Y i)

variable [Fintype I] [Finite G]

theorem hall_gain (m : ∀ i, StrictMono (u i)) (s : S.Nonempty) (j : wants d ⊆ S)
    (e : evidence A d u v) (h : Hall A d)
    (c : (∑ i, d i) + (S \ wants d).ncard ≤ Nat.card G) : reached S d u v := by
  obtain ⟨D,f,b,r⟩ := hall_iff.mp h
  have l : live D = wants d := by
    ext i
    change (D i).Nonempty ↔ 0 < d i
    rw [← ncard_pos (toFinite _),r]
  obtain ⟨Y,y,p,t,z⟩ := (project m s j (fun i ↦ u i (D i))).mpr
    ⟨D,f,l,by simpa only [used,← f.sum_sizes,r] using c,fun _ _ ↦ le_rfl⟩
  exact ⟨Y,y,p,t,fun i a ↦ (e i a _ (b i) (r i)).trans_le (z i a)⟩

/-- Exact for the given lower-comparison evidence alone. For necessity,
a large bonus singles out exactly those bundles meeting the quota. -/
theorem hall_gain_iff (s : S.Nonempty) (j : wants d ⊆ S) :
    Hall A d ∧ (∑ i, d i) + (S \ wants d).ncard ≤ Nat.card G ↔
      ∀ (u : I → Set G → ℕ) (v : I → ℕ), (∀ i, StrictMono (u i)) →
        evidence A d u v → reached S d u v := by
  refine ⟨fun a _ _ m e ↦ hall_gain m s j e a.1 a.2,?_⟩
  classical
  let bonus (i : I) (B : Set G) :=
    if d i ≤ (B ∩ A i).ncard then Nat.card G + 1 else 0
  let val (i : I) (B : Set G) := B.ncard + bonus i B
  have m (i) : StrictMono (val i) := by
    intro B C r
    have le : bonus i B ≤ bonus i C := by
      have z := ncard_le_ncard (inter_subset_inter_left (A i) r.1)
      unfold bonus
      split_ifs <;> omega
    exact Nat.add_lt_add_of_lt_of_le (ncard_lt_ncard r) le
  have e : evidence A d val (fun _ ↦ Nat.card G) := by
    intro i _ B b l
    simp only [val,bonus,inter_eq_self_of_subset_left b,l,le_refl,ite_true]
    omega
  intro test
  obtain ⟨Y,y,_,t,z⟩ := test val _ m e
  let D i := Y i ∩ A i
  have f : Feasible D := fun _ _ _ a b ↦ y.1 a.1 b.1
  have lo (i) : d i ≤ (D i).ncard := by
    by_contra! n
    have a := z i (show 0 < d i by omega)
    have b := ncard_le_card (Y i)
    change (Y i ∩ A i).ncard < d i at n
    simp [val,bonus,not_le_of_gt n] at a
    exact a.not_ge b
  refine ⟨supports f (fun _ ↦ inter_subset_right) lo,?_⟩
  let W i := if i ∈ wants d then Y i else ∅
  have le (i) : d i ≤ (W i).ncard := by
    by_cases b : i ∈ wants d
    · simpa [W,b] using (lo i).trans (ncard_le_ncard
        (show D i ⊆ Y i from inter_subset_left))
    exact (Nat.eq_zero_of_not_pos b) ▸ Nat.zero_le _
  have w : Feasible W := by
    have a (i) : W i ⊆ Y i := by unfold W; split <;> simp
    exact fun _ _ _ b c ↦ y.1 (a _ b) (a _ c)
  have c := spent (J := wants d) y.1
  rw [t] at c
  have b := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ le i
  rw [w.sum_sizes] at b
  exact (Nat.add_le_add_right b _).trans c

end FairMany.Atlas
