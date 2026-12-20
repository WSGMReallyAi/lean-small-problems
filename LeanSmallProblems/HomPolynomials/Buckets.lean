module

public import LeanSmallProblems.HomPolynomials.Routing
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

/-! # Sparse recovery from a shared edge histogram
See notes/hom-buckets.md for the graph construction and code length estimates. -/
@[expose] public section
namespace HomBuckets
open Finset
variable {I V C A : Type*}

/-- One offset of levels modulo the period is inexpensive. -/
theorem offset (s : Finset V) {m : ℕ} (hm : 0 < m) (f : V → Fin m) :
    ∃ a, m * (s.filter fun x => f x = a).card ≤ s.card := by
  have total := sum_card_fiberwise_eq_card_filter s univ f
  simp only [mem_univ, filter_true] at total
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty (s := univ)
    (univ_nonempty_iff.mpr (show Nonempty (Fin m) from ⟨⟨0,hm⟩⟩))
    (fun i _ => h i)
  rw [← mul_sum, total, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-- A descending local certificate bounds the number of occupied components. -/
theorem descent [DecidableEq C] (s : Finset V) (c : V → C) (level : V → ℕ)
    (step : ∀ x ∈ s, 0 < level x → ∃ y ∈ s, c y = c x ∧ level y < level x) :
    (s.image c).card ≤ (s.filter fun x => level x = 0).card := by
  have find (n : ℕ) (x : V) (hx : x ∈ s) (hn : level x ≤ n) :
      ∃ y ∈ s, level y = 0 ∧ c y = c x := by
    induction n generalizing x with
    | zero => exact ⟨x,hx,by omega,rfl⟩
    | succ n ih =>
      by_cases h : level x = 0
      · exact ⟨x,hx,h,rfl⟩
      obtain ⟨y,hy,eq,lt⟩ := step x hx (by omega)
      obtain ⟨z,hz,h0,hc⟩ := ih y hy (by omega)
      exact ⟨z,hz,h0,hc.trans eq⟩
  apply le_trans _ (card_image_le (f := c))
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,h0,eq⟩ := find _ x hx le_rfl
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h0⟩,eq⟩

/-- Select disjoint sets of centres from a bounded conflict relation. -/
theorem packing [DecidableEq V] (s : Finset I) (p : I → Finset V) (B : ℕ)
    (bound : ∀ i ∈ s, (s.filter fun j => ¬ Disjoint (p i) (p j)).card ≤ B)
    (ne : ∀ i ∈ s, (p i).Nonempty) :
    ∃ t ⊆ s, (∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (p i) (p j)) ∧
      s.card ≤ t.card * B := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    let u := s.filter fun j => Disjoint (p i) (p j)
    have sub := filter_subset (fun j => Disjoint (p i) (p j)) s
    have no : i ∉ u := fun h => (ne i hi).ne_empty (disjoint_self.mp (mem_filter.mp h).2)
    have lt : u.card < s.card := card_lt_card ⟨sub,fun h => no (h hi)⟩
    obtain ⟨t,ht,hp,hc⟩ := packing u p B
      (fun j hj => (card_le_card (filter_subset_filter _ sub)).trans (bound j (sub hj)))
      (fun j hj => ne j (sub hj))
    refine ⟨insert i t,insert_subset hi (ht.trans sub),?_,?_⟩
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · exact (hab rfl).elim
      · exact (mem_filter.mp (ht hb')).2
      · exact (mem_filter.mp (ht ha')).2.symm
      · exact hp a ha' b hb' hab
    · rw [card_insert_of_notMem (fun h => no (ht h)),Nat.succ_mul]
      exact (card_filter_add_card_filter_not (s := s)
        (fun j => Disjoint (p i) (p j))).symm.le.trans (Nat.add_le_add hc (bound i hi))
  · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp hs]⟩
termination_by s.card

/-- Given the exposed coordinates and a transcript, the hidden colours
are determined. No independence is required between different transcripts. -/
theorem code [Fintype V] [Fintype A]
    (s : Finset (V → A)) (x : Finset V) {W : Type*} [Fintype W] (msg : (V → A) → W)
    (recover : ∀ f ∈ s, ∀ g ∈ s, msg f = msg g →
      (∀ i ∉ x, f i = g i) → ∀ i ∈ x, f i = g i) :
    s.card ≤ Fintype.card W * Fintype.card A ^ (Fintype.card V - x.card) := by
  classical
  let enc := fun f : V → A => (msg f, fun i : ↥(univ \ x) => f i.val)
  have h := card_le_card_of_injOn (s := s) (t := univ) enc
    (fun _ _ => mem_univ _) (by
      intro f hf g hg eq
      have out : ∀ i ∉ x, f i = g i := fun i hi =>
        congrFun (congrArg Prod.snd eq) ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
      funext i
      by_cases hi : i ∈ x
      · exact recover f hf g hg (congrArg Prod.fst eq) out i hi
      · exact out i hi)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,
    card_sdiff_of_subset (subset_univ x)] using h

/-- Union bound on codes, relative to a reservoir of balanced colourings. -/
theorem avoid [Fintype V] [Fintype A]
    (pool : Finset (V → A)) (s : Finset I) (bad : I → Finset (V → A))
    (x : I → Finset V) {W : I → Type*} [∀ i, Fintype (W i)]
    (msg : ∀ i, (V → A) → W i)
    (recover : ∀ i ∈ s, ∀ f ∈ bad i, ∀ g ∈ bad i, msg i f = msg i g →
      (∀ v ∉ x i, f v = g v) → ∀ v ∈ x i, f v = g v)
    (cost : (∑ i ∈ s, Fintype.card (W i) *
      Fintype.card A ^ (Fintype.card V - (x i).card)) < pool.card) :
    ∃ f ∈ pool, ∀ i ∈ s, f ∉ bad i := by
  classical
  by_contra! fail
  have sub : pool ⊆ s.biUnion bad := fun f hf => mem_biUnion.mpr (fail f hf)
  exact cost.not_ge ((card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun i hi => code _ _ (msg i) (recover i hi))))

variable {E K : Type*} [Field K]
/-- A product of differences expands into joint intact-star tests. -/
theorem turn (s : Finset E) (J : Finset I)
    (c : E → K) (a : E → I → K)
    (nz : ∑ e ∈ s, c e * ∏ i ∈ J, (a e i - 1) ≠ 0) :
    ∃ u ⊆ J, ∑ e ∈ s, c e * ∏ i ∈ u, a e i ≠ 0 := by
  classical
  by_contra! h
  apply nz
  simp_rw [sub_eq_add_neg, prod_add, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro u hu
  simp_rw [← mul_assoc]
  rw [← sum_mul,h u (mem_powerset.mp hu),zero_mul]

/-- Exact recovery of a designated term, even with signed competitors. -/
theorem recover [DecidableEq K] (s : Finset E) (v : Finset I)
    (c : E → K) (a : E → I → K) (b : ℕ)
    (small : ∀ e ∈ s, (v.filter fun i => a e i ≠ 1).card ≤ b)
    (nz : ∑ e ∈ s, c e * ∏ i ∈ v, a e i ≠ 0) :
    ∃ u ⊆ v, u.card ≤ b ∧ ∑ e ∈ s, c e * ∏ i ∈ u, a e i ≠ 0 := by
  classical
  have eq (e : E) : ∏ i ∈ v, a e i =
      ∑ J ∈ v.powerset, ∏ i ∈ J, (a e i - 1) := by
    rw [← prod_one_add]
    simp
  simp_rw [eq, mul_sum] at nz
  rw [sum_comm] at nz
  obtain ⟨J,hJ,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  obtain ⟨u,hu,good⟩ := turn s J c a hit
  obtain ⟨e,he,hprod⟩ := exists_ne_zero_of_sum_ne_zero hit
  have sub : J ⊆ v.filter fun i => a e i ≠ 1 := by
    intro i hi
    refine mem_filter.mpr ⟨mem_powerset.mp hJ hi,fun h => hprod ?_⟩
    rw [prod_eq_zero hi (by rw [h,sub_self]),mul_zero]
  exact ⟨u,hu.trans (mem_powerset.mp hJ),
    (card_le_card (hu.trans sub)).trans (small e he),good⟩

/-- Join the coding and recovery arguments. Every interpretation violating
the short-test budget must have one of the listed codes. -/
theorem bridge [Fintype V] [Fintype A] [DecidableEq K]
    (pool : Finset (V → A)) (s : Finset I) (bad : I → Finset (V → A))
    (x : I → Finset V) {W : I → Type*} [∀ i, Fintype (W i)]
    (msg : ∀ i, (V → A) → W i)
    (decode : ∀ i ∈ s, ∀ f ∈ bad i, ∀ g ∈ bad i, msg i f = msg i g →
      (∀ v ∉ x i, f v = g v) → ∀ v ∈ x i, f v = g v)
    (cost : (∑ i ∈ s, Fintype.card (W i) *
      Fintype.card A ^ (Fintype.card V - (x i).card)) < pool.card)
    (runs : (V → A) → Finset E) (c : E → K) (a : E → V → K) (b : ℕ)
    (cover : ∀ f ∈ pool, ∀ e ∈ runs f, b < (univ.filter fun i => a e i ≠ 1).card →
      ∃ j ∈ s, f ∈ bad j)
    (nz : ∀ f ∈ pool, ∑ e ∈ runs f, c e * ∏ i, a e i ≠ 0) :
    ∃ f ∈ pool, ∃ u : Finset V, u.card ≤ b ∧
      ∑ e ∈ runs f, c e * ∏ i ∈ u, a e i ≠ 0 := by
  classical
  obtain ⟨f,hf,avoidance⟩ := avoid pool s bad x msg decode cost
  obtain ⟨u,_,small,hit⟩ := recover (runs f) univ c a b (fun e he => by
  classical
    by_contra! h
    obtain ⟨j,hj,mem⟩ := cover f hf e he h
    exact avoidance j hj mem) (nz f hf)
  exact ⟨f,hf,u,small,hit⟩

end HomBuckets
