module

public import LeanSmallProblems.TopKVoting.Atoms
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fin.Tuple.Embedding

/-! # Exact projection of a joint attack at fixed omission count -/

@[expose] public section
noncomputable section
open Finset
namespace TopKVoting.Price
open Paper Biased Ballots Simultaneous TwoOmissions

variable {n m k t h : ℕ} {s : Fin m ↪ Fin n} {w : Fin t → Fin m}
  {y : Fin t → Fin m → ℝ} {x : Fin t → Fin n → ℝ} {l : Fin t → ℝ}

/-- One common extension for every ballot and every threshold. -/
def pad (s : Fin m ↪ Fin n) (y : Fin t → Fin m → ℝ) (i : Fin t) :=
  Function.extend s (y i) (fun _ => (0 : ℝ))

lemma pad_eq (s : Fin m ↪ Fin n) (y : Fin t → Fin m → ℝ) (i j) :
    pad s y i (s j) = y i j := s.injective.extend_apply _ _ _

lemma pad_nn (s : Fin m ↪ Fin n) (hy : ∀ i j, 0 ≤ y i j) (i z) :
    0 ≤ pad s y i z := by
  unfold pad Function.extend
  split
  · exact hy i _
  · exact le_rfl

/-- Keep the first h reported members of the subset. All the comparisons
made on the shorter ballot were made on the original one. -/
theorem restrict (s : Fin m ↪ Fin n) (hk : n + h ≤ k + m) (b : Report k n) :
    ∃ c : Report h m, ∀ u v, Above c u v → Above b (s u) (s v) := by
  let U := univ.filter fun i => b i ∈ univ.map s
  have size : h ≤ U.card := by
    have sub : (univ.filter fun i => b i ∉ univ.map s).map b ⊆ (univ.map s)ᶜ := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hz
      exact mem_compl.mpr (mem_filter.mp hi).2
    have hc := card_le_card sub
    rw [card_map,card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin] at hc
    have ht := card_filter_add_card_filter_not (s := univ) (fun i => b i ∈ univ.map s)
    rw [card_univ,Fintype.card_fin] at ht
    have := Fintype.card_le_of_injective s s.injective
    simp at this
    unfold U
    omega
  let e := U.orderEmbOfFin rfl
  have ex (r : Fin h) : ∃ j, s j = b (e (Fin.castLE size r)) := by
    obtain ⟨j,_,hj⟩ := mem_map.mp (mem_filter.mp (U.orderEmbOfFin_mem rfl
      (Fin.castLE size r))).2
    exact ⟨j,hj⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro i j he
    have := e.injective (b.injective ((hf i).symm.trans ((congrArg s he).trans (hf j))))
    exact Fin.ext (congrArg (@Fin.val U.card) this)
  refine ⟨⟨f,inj⟩,?_⟩
  rintro u v ⟨i,rfl,hv⟩
  refine ⟨e (Fin.castLE size i),(hf i).symm,?_⟩
  rcases hv with ⟨j,rfl,hij⟩|hv
  · exact Or.inl ⟨_,(hf j).symm,e.strictMono hij⟩
  by_cases hb : ∃ z, b z = s v
  · obtain ⟨z,hz⟩ := hb
    have hu : z ∈ Set.range e := by
      unfold e
      rw [range_orderEmbOfFin]
      exact mem_filter.mpr ⟨mem_univ _,mem_map.mpr ⟨v,mem_univ _,hz.symm⟩⟩
    obtain ⟨j,rfl⟩ := hu
    refine Or.inl ⟨_,hz,e.strictMono ?_⟩
    by_contra! hj
    let r : Fin h := ⟨j.val,lt_of_le_of_lt hj i.isLt⟩
    exact hv ⟨r,s.injective ((hf r).trans hz)⟩
  · exact Or.inr hb

variable [NeZero n] [NeZero m]

lemma compare {b : Report k n} {c : Report h m}
    (hc : ∀ u v, Above c u v → Above b (s u) (s v))
    (he : ∀ i j, x i (s j) = y i j) (hl : ∀ i, 0 ≤ l i) (i : Fin t) :
    scores (s ∘ w) x l b i ≤ scores w y l c i := by
  classical
  have hd : inversion c (y i) ≤ inversion b (x i) := by
    apply max_le (le_max_left _ _)
    apply sup'_le
    rintro ⟨u,v⟩ _
    simp only
    split
    next hu => rw [← he,← he]; exact inversion_ge (hc u v hu)
    next => exact le_max_left _ _
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left hd (hl i))
  apply le_inf'
  intro z hz
  rw [← he]
  exact suffix_le (Or.imp (congrArg s) (hc _ _) (mem_filter.mp hz).2)

theorem project (hk : n + h ≤ k + m) (he : ∀ i j, x i (s j) = y i j)
    (hl : ∀ i, 0 ≤ l i) {p : Fin t → ℝ} (hp : Blocker (scores (k := h) w y l) p) :
    Blocker (scores (k := k) (s ∘ w) x l) p := by
  refine ⟨hp.1,hp.2.1,fun b => ?_⟩
  obtain ⟨c,hc⟩ := restrict s hk b
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (compare (w := w) hc he hl i) (hp.1 i)).trans (hp.2.2 c)

omit [NeZero m] [NeZero n] in
lemma outside (s : Fin m ↪ Fin n) {z : Fin n} (hz : z ∉ univ.map s) (i : Fin t) :
    pad s y i z = 0 := by
  have he : ¬ ∃ j, s j = z := fun ⟨j,hj⟩ => hz (mem_map.mpr ⟨j,mem_univ _,hj⟩)
  unfold pad Function.extend
  rw [dite_eq_right he]

omit [NeZero m] [NeZero n] in
lemma prepend (s : Fin m ↪ Fin n) (hk : n + h = k + m) (c : Report h m) :
    ∃ b : Report k n, ∀ u z, Above b (s u) z → ∃ v, z = s v ∧ Above c u v := by
  have hm := Fintype.card_le_of_injective s s.injective
  simp at hm
  have ek : k = n - m + h := by omega
  subst k
  let U := (univ.map s)ᶜ
  have hc : Fintype.card U = n - m := by
    rw [Fintype.card_coe]
    unfold U
    rw [card_compl,card_map,card_univ,Fintype.card_fin,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ U))
  have sep (i : Fin (n-m)) (j : Fin m) : f i ≠ s j := by
    intro h'
    exact mem_compl.mp (e i).property (mem_map.mpr ⟨j,mem_univ _,h'.symm⟩)
  let b : Report (n - m + h) n := ⟨Fin.append f (c.trans s),
    Fin.append_injective_iff.mpr ⟨f.injective,(c.trans s).injective,fun i j => sep i (c j)⟩⟩
  have left (i) : b (Fin.castAdd h i) = f i := Fin.append_left _ _ _
  have right (i) : b (Fin.natAdd (n-m) i) = s (c i) := Fin.append_right _ _ _
  refine ⟨b,?_⟩
  rintro u z ⟨i,ei,hi⟩
  induction i using Fin.addCases with
  | left i => exact (sep i u ((left i).symm.trans ei)).elim
  | right i =>
    have eu := s.injective ((right i).symm.trans ei)
    rcases hi with ⟨j,ej,hij⟩|hn
    · induction j using Fin.addCases with
      | left j => simp [Fin.lt_def] at hij; omega
      | right j =>
        exact ⟨c j,ej.symm.trans (right j),i,eu,
          Or.inl ⟨j,rfl,(Fin.natAdd_lt_natAdd_iff _).mp hij⟩⟩
    · have hz : z ∈ univ.map s := by
        by_contra hv
        obtain ⟨j,hj⟩ := e.surjective ⟨z,mem_compl.mpr hv⟩
        exact hn ⟨_,(left j).trans (congrArg Subtype.val hj)⟩
      obtain ⟨v,_,rfl⟩ := mem_map.mp hz
      refine ⟨v,rfl,i,eu,Or.inr ?_⟩
      rintro ⟨j,rfl⟩
      exact hn ⟨_,right j⟩

lemma reverse_bound (s : Fin m ↪ Fin n) (hk : n + h = k + m) (hl : ∀ i, 0 ≤ l i)
    (hy : ∀ i j, 0 ≤ y i j) (c : Report h m) :
    ∃ b : Report k n, ∀ i, scores w y l c i ≤ scores (s ∘ w) (pad s y) l b i := by
  classical
  obtain ⟨b,hb⟩ := prepend s hk c
  refine ⟨b,fun i => ?_⟩
  have hd : inversion b (pad s y i) ≤ inversion c (y i) := by
    apply max_le (le_max_left _ _)
    apply sup'_le
    rintro ⟨u,v⟩ _
    simp only
    split
    next hu =>
      by_cases ha : u ∈ univ.map s
      · obtain ⟨a,_,rfl⟩ := mem_map.mp ha
        obtain ⟨d,rfl,hcd⟩ := hb _ _ hu
        rw [pad_eq,pad_eq]
        exact inversion_ge hcd
      · rw [outside s ha]
        exact (sub_nonpos.mpr (pad_nn s hy i v)).trans (le_max_left _ _)
    next => exact le_max_left _ _
  apply sub_le_sub _ (mul_le_mul_of_nonneg_left hd (hl i))
  apply le_inf'
  intro z hz
  rcases (mem_filter.mp hz).2 with rfl|hu
  · rw [Function.comp_apply,pad_eq]; exact suffix_le (.inl rfl)
  · obtain ⟨v,rfl,hv⟩ := hb _ _ hu
    rw [pad_eq]; exact suffix_le (.inr hv)

theorem exact_prices (s : Fin m ↪ Fin n) (hk : n + h = k + m) (hl : ∀ i, 0 ≤ l i)
    (hy : ∀ i j, 0 ≤ y i j) (p : Fin t → ℝ) :
    Blocker (scores (k := k) (s ∘ w) (pad s y) l) p ↔ Blocker (scores (k := h) w y l) p := by
  refine ⟨fun hp => ⟨hp.1,hp.2.1,fun c => ?_⟩,project hk.le (pad_eq s y) hl⟩
  obtain ⟨b,hb⟩ := reverse_bound (w := w) s hk hl hy c
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hp.1 i)).trans (hp.2.2 b)

theorem extension [NeZero t] (s : Fin m ↪ Fin n) (hk : n + h = k + m)
    (hl : ∀ i, 0 ≤ l i) (hy : ∀ i j, 0 ≤ y i j) :
    (∃ x : Fin t → Fin n → ℝ, (∀ i j, 0 ≤ x i j) ∧ (∀ i j, x i (s j) = y i j) ∧
      ∃ σ : Profile k n, All σ (s ∘ w) x l) ↔ ∃ τ : Profile h m, All τ w y l := by
  rw [Simultaneous.possible hl hy]
  constructor
  · rintro ⟨x,hx,he,hσ⟩ ⟨p,hp⟩
    exact (Simultaneous.possible hl hx).mp hσ ⟨p,project hk.le he hl hp⟩
  · intro hf
    refine ⟨pad s y,pad_nn s hy,pad_eq s y,(Simultaneous.possible hl (pad_nn s hy)).mpr ?_⟩
    rintro ⟨p,hp⟩
    exact hf ⟨p,(exact_prices s hk hl hy p).mp hp⟩

/-- Any chosen subfamily of attacks descends to the smaller election,
preserving the electorate and allowing arbitrary (also repeated) winners. -/
theorem descend (s : Fin m ↪ Fin n) (hk : n + h ≤ k + m) (σ : Profile k n) :
    ∃ τ : Profile h m, ∀ (a : Fin m) (z : Fin n → ℝ) (L : ℝ), 0 ≤ L → (∀ j, 0 ≤ z j) →
      ENNReal.ofReal (1 + 2 * L) < value σ z (s a) →
      ENNReal.ofReal (1 + 2 * L) < value τ (z ∘ s) a := by
  choose c hc using fun i => restrict s hk (σ.report i)
  let τ : Profile h m := ⟨σ.voters,c⟩
  refine ⟨τ,fun a z L hl hz hf => ?_⟩
  rw [← not_le,Joint.test hl hz,not_le] at hf
  rw [← not_le,Joint.test (x := z ∘ s) hl (fun j => hz (s j)),not_le]
  refine hf.trans_le (mono σ fun i => ?_)
  exact compare (w := fun _ : Fin 1 => a) (x := fun _ => z) (y := fun _ => z ∘ s)
    (l := fun _ => L) (hc i) (fun _ _ => rfl) (fun _ => hl) 0

/-- An edge has no coverage condition. Its endpoint can be any zero
of any strict attack against the given winner. -/
def Fails (σ : Profile k n) (L : ℝ) (a d : Fin n) :=
  ∃ z : Fin n → ℝ, (∀ j, 0 ≤ z j) ∧ z d = 0 ∧ ENNReal.ofReal (1 + 2 * L) < value σ z a

variable {L : ℝ}

/-- A set with a failure target inside for each of its members suffices. -/
theorem closed (s : Fin m ↪ Fin n) (hk : n + h ≤ k + m)
    (hl : 0 ≤ L) {σ : Profile k n} (hf : ∀ i, ∃ j, Fails σ L (s i) (s j)) :
    ENNReal.ofReal (1 + 2 * L) < Biased.W h m := by
  obtain ⟨τ,hτ⟩ := descend s hk σ
  unfold Biased.W
  rw [lt_iSup_iff]
  refine ⟨τ,beats.mpr fun i => ?_⟩
  obtain ⟨j,z,hz,he,ha⟩ := hf i
  simp only [worst,lt_iSup_iff]
  exact ⟨z ∘ s,fun u => hz _,⟨j,he⟩,hτ i z L hl hz ha⟩

omit [NeZero n] in
theorem forced (hl : 0 ≤ L) (small : Biased.W k m ≤ ENNReal.ofReal (1 + 2 * L))
    (σ : Profile (k + 1) (m + 1)) (d : Fin (m + 1)) :
    ∃ i, i ≠ d ∧ ∀ j, Fails σ L i j → j = d := by
  by_contra! bad
  let s : Fin m ↪ Fin (m + 1) := ⟨d.succAbove,Fin.succAbove_right_injective⟩
  apply small.not_gt (closed s (by omega : m + 1 + k ≤ k + 1 + m) hl (σ := σ) ?_)
  intro a
  obtain ⟨j,hj,hn⟩ := bad (s a) (Fin.succAbove_ne d a)
  obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hn
  exact ⟨b,hj⟩

omit [NeZero n] in
/-- If the bound holds one size below, *all* failure edges of any
counterexample form the graph of a single fixed-point-free permutation. -/
theorem permutation (hl : 0 ≤ L) (small : Biased.W k m ≤ ENNReal.ofReal (1 + 2 * L))
    {σ : Profile (k + 1) (m + 1)} (bad : ∀ i, ENNReal.ofReal (1 + 2 * L) < worst σ i) :
    ∃ f : Equiv.Perm (Fin (m + 1)), (∀ i, f i ≠ i) ∧ ∀ i j, Fails σ L i j ↔ j = f i := by
  have all (i) : ∃ j, Fails σ L i j := by
    have hb := bad i
    simp only [worst,lt_iSup_iff] at hb
    obtain ⟨z,hz,⟨j,hj⟩,ha⟩ := hb
    exact ⟨j,z,hz,hj,ha⟩
  choose f hn hf using forced hl small σ
  have inj : Function.Injective f := by
    intro i j he
    obtain ⟨u,hu⟩ := all (f i)
    exact (hf i u hu).symm.trans (hf j u (he ▸ hu))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm,?_,?_⟩
  · intro i he
    have : f i = i := (congrArg e he.symm).trans (e.apply_symm_apply i)
    exact hn i this
  · intro i j
    have he : f (e.symm i) = i := e.apply_symm_apply i
    have hp : ∀ j, Fails σ L i j → j = e.symm i := by
      have ht := hf (e.symm i)
      rw [he] at ht
      exact ht
    obtain ⟨u,hu⟩ := all i
    exact ⟨hp j,fun hj => (hj.trans (hp u hu).symm) ▸ hu⟩

open Linear Cycles

omit [NeZero m] in
lemma low {σ : Profile k n} (hl : 0 ≤ L) {a d : Fin n} (hne : d ≠ a)
    (ha : ¬ High σ L a) : Fails σ L a d := by
  classical
  let z : Fin n → ℝ := fun j => if j = a then 1 else 0
  have hz (j) : 0 ≤ z j := by unfold z; split <;> norm_num
  refine ⟨z,hz,by simp [z,hne],?_⟩
  rw [← not_le,Joint.test hl hz,not_le]
  have ht : 0 < share σ (fun i => 1 - (1 + L) * hit (listed σ.report) a i) := by
    rw [avg_sub,avg_const,avg_mul]
    exact sub_pos.mpr (not_le.mp ha)
  apply ht.trans_le
  apply mono
  intro i
  have hh : inversion (σ.report i) z ≤ hit (listed σ.report) a i := by
    have nn : 0 ≤ hit (listed σ.report) a i := by unfold hit; split <;> norm_num
    apply max_le nn
    apply sup'_le
    rintro ⟨u,v⟩ _
    simp only
    split
    next hu =>
      apply (sub_le_self _ (hz v)).trans
      by_cases e : u = a
      · subst u
        simp [hit,z,above_mem hu]
      · simpa [z,e] using nn
    next => exact nn
  have hs : 1 - hit (listed σ.report) a i ≤ suffix (σ.report i) z a := by
    apply le_inf'
    intro v hv
    rcases (mem_filter.mp hv).2 with rfl|ha'
    · simp only [z,ite_true]; unfold hit; split <;> norm_num
    · rw [hit,ite_eq_left (above_mem ha'),sub_self]
      exact hz v
  linarith only [hs,mul_le_mul_of_nonneg_left hh hl]

omit [NeZero n] in
/-- At a new record, each attack has exactly one zero, its target is
independent of the attack, and all candidates have high coverage. -/
theorem record (hm : 2 ≤ m) (hl : 0 ≤ L)
    (small : Biased.W k m ≤ ENNReal.ofReal (1 + 2 * L))
    {σ : Profile (k + 1) (m + 1)} (bad : ∀ i, ENNReal.ofReal (1 + 2 * L) < worst σ i) :
    (∀ i, High σ L i) ∧ ∃ f : Equiv.Perm (Fin (m + 1)), (∀ i, f i ≠ i) ∧
      ∀ i j, Fails σ L i j ↔ j = f i := by
  have hp := permutation hl small bad
  refine ⟨fun i => ?_,hp⟩
  obtain ⟨f,_,hf⟩ := hp
  by_contra h
  have hs : ¬ univ ⊆ ({i,f i} : Finset _) := by
    intro he
    have ht := (card_le_card he).trans (card_insert_le _ _)
    simp at ht
    omega
  obtain ⟨j,_,hj⟩ := not_subset.mp hs
  simp only [mem_insert,mem_singleton,not_or] at hj
  exact hj.2 ((hf i j).mp (low hl hj.1 h))

end TopKVoting.Price
