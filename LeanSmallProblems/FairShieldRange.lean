module

public import LeanSmallProblems.FairShieldCount

/-! A variable population and budget, without an arity bound. -/
@[expose] public section
namespace FairMany.Atlas.Joint
open Set Deletion
variable {I G R : Type*} [LinearOrder R] [Finite G] [Finite I]
  {u : I → Set G → R} {d k r : ℕ}

omit [Finite I] [Finite G] in
lemma price {n : ℕ} (pop : 2 ≤ n)
    (budget : (2 * n - 3) * d + 2 * (n - r) ≤ 2 * k) :
    (d + 3) / 2 + (n - 2) * (d + 1) + 1 ≤ k + r := by
  have eq : (2 * n - 3) * d = 2 * ((n - 2) * d) + d := by
    rw [show 2 * n - 3 = 2 * (n - 2) + 1 by omega,add_mul,one_mul,mul_assoc]
  rw [Nat.mul_add, Nat.mul_one]
  omega

omit [Finite G] in
lemma wide.fair {Y : I → Set G} (a : wide k r u Y) (x : Feasible Y) (l : live Y = univ)
    (width : r < Nat.card I) : UniformEF k u Y := by
  intro j
  have p : Pass u Y j univ k := by
    by_contra b
    obtain ⟨i,_,h⟩ := a Y x l j univ
      (by rw [ncard_sdiff (subset_univ _),ncard_univ,ncard_singleton]; omega) b
    exact h.false
  obtain ⟨D,d,c,b⟩ := p
  exact ⟨D,d,c,fun i ↦ b i trivial⟩

theorem simultaneous (m : ∀ i, StrictMono (u i)) (pos : 0 < d)
    (size : Nat.card G = Nat.card I + k + d)
    (lo : 1 ≤ r) (hi : r < Nat.card I)
    (budget : (2 * Nat.card I - 3) * d + 2 * (Nat.card I - r) ≤ 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y ∧ wide k r u Y := by
  classical
  let := Fintype.ofFinite I
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card]; omega)
  obtain ⟨a,b,ne⟩ := exists_pair_ne I
  have cost := price (by omega : 2 ≤ Nat.card I) budget
  obtain ⟨Z,V,z,l,h,e,_,rest,first,_⟩ := serial m ne (L := d + 1) (t := (d + 3) / 2)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨Y,y,po,w,v⟩ := extend_face m z (by rw [l]; exact univ_nonempty)
  have liveY := w.trans l
  have test := h.wide (k := k) (q := k + d) (r := r) m (by omega) (by omega)
    (by omega) (by omega : 2 ≤ (d + 3) / 2) (by omega) first rest v
  exact ⟨Y,y,po,liveY,test.fair y.1 liveY hi,test⟩

theorem all_tests (m : ∀ i, StrictMono (u i)) (n : 2 ≤ Nat.card I) (pos : 0 < d)
    (size : Nat.card G = Nat.card I + k + d)
    (budget : (2 * Nat.card I - 3) * d + 2 * (Nat.card I - 1) ≤ 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y ∧ universal k u Y := by
  obtain ⟨Y,y,e,l,f,g⟩ := simultaneous m pos size (by omega : 1 ≤ 1) (by omega) budget
  refine ⟨Y,y,e,l,f,fun X x c j O bad ↦ g X x c j O ?_ bad⟩
  obtain ⟨i,p,a,_⟩ := outside bad
  exact (ncard_pos (toFinite _)).mpr ⟨i,p,a⟩

theorem full_groups (m : ∀ i, StrictMono (u i)) (n : 2 ≤ Nat.card I) (pos : 0 < d)
    (size : Nat.card G = Nat.card I + k + d)
    (budget : (2 * Nat.card I - 3) * d + 2 ≤ 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ live Y = univ ∧ UniformEF k u Y ∧
      wide k (Nat.card I - 1) u Y :=
  simultaneous m pos size (by omega) (by omega)
    (by rw [show Nat.card I - (Nat.card I - 1) = 1 by omega]; omega)

theorem surplus [Nonempty I] (m : ∀ i, StrictMono (u i)) (n : 2 ≤ Nat.card I)
    (hk : 0 < k) (size : Nat.card G ≤ Nat.card I + k + d)
    (budget : (2 * Nat.card I - 3) * d + 2 ≤ 2 * k) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  by_cases small : Nat.card G ≤ Nat.card I + k + 1
  · obtain ⟨X,x,h,e,f⟩ := extra_goods hk small m
    exact ⟨X,⟨x,h⟩,e,f⟩
  let b := Nat.card G - (Nat.card I + k)
  have le := Nat.mul_le_mul_left (2 * Nat.card I - 3) (show b ≤ d by unfold b; omega)
  obtain ⟨Y,y,e,_,f,_⟩ := full_groups m n (by unfold b; omega : 0 < b)
    (k := k) (by unfold b; omega) (by omega)
  exact ⟨Y,y,e,f⟩

theorem ratio [Nonempty I] (m : ∀ i, StrictMono (u i)) (n : 2 ≤ Nat.card I)
    (hk : 0 < k) (size : Nat.card G ≤ Nat.card I + k + (2 * k - 2) / (2 * Nat.card I - 3)) :
    ∃ Y, Partitioned Y ∧ Efficient u Y ∧ UniformEF k u Y := by
  apply surplus m n hk size
  have := Nat.div_mul_le_self (2 * k - 2) (2 * Nat.card I - 3)
  rw [Nat.mul_comm]
  omega

end FairMany.Atlas.Joint
