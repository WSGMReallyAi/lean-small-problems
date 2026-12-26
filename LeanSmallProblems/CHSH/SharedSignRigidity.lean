module
public import LeanSmallProblems.CHSH.SharedSignSection

/-! # Rigidity above the diagonal capacity threshold

The proof does not assume a number of columns. It only uses the scaled
endpoint masses of SharedSignSection. -/
@[expose] public section
noncomputable section
open Finset
namespace CHSH.Quantum.Shared.SignSection

variable {I J : Type*} [Fintype I] [DecidableEq I] (d : Section I J)

theorem common_large (h : Large d) {a b : J} {i j c : I}
    (hi : i ∈ d.cut a) (hj : j ∉ d.cut b) (hv : d.v i = 0) (hu : d.u j = 0)
    (hs : d.cut b \ d.cut a = {c}) : 1 < d.u c + d.u c := by
  have hc : c ∈ d.cut b ∧ c ∉ d.cut a := mem_sdiff.mp (hs.symm ▸ mem_singleton_self c)
  have hn : ∃ t, t ∉ d.cut a ∧ t ≠ c := by
    by_contra! he
    have hsub : (d.cut a)ᶜ ⊆ ({c} : Finset I) := by
      intro t ht
      exact mem_singleton.mpr (he t (mem_compl.mp ht))
    have ht := sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => d.hu t)
    rw [sum_singleton] at ht
    linarith [sum_add_sum_compl (d.cut a) d.u, d.uneg a, d.ut, u_le d c]
  obtain ⟨t, ht, hne⟩ := hn
  have htb : t ∉ d.cut b := by
    intro e
    have hx := mem_sdiff.mpr ⟨e, ht⟩
    rw [hs] at hx
    exact hne (mem_singleton.mp hx)
  have hut := outside d h hi hv ht hc.2 hne
  obtain ⟨k, hk⟩ := d.neg t
  have hck : c ∉ d.cut k := fun e => hut.not_ge (neg_pair d hk e hne)
  have hsub : (d.cut b).erase c ⊆ (d.cut k).erase t := by
    intro x hx
    obtain ⟨hxc, hxb⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨fun e => htb (e ▸ hxb), ?_⟩
    by_contra hxk
    exact (inside d h hj hu hxb hc.1 hxc).not_ge (pos_pair d hxk hck hxc)
  have hm := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => d.hu x)
  rw [sum_erase_eq_sub hc.1, sum_erase_eq_sub hk, d.uneg, d.uneg] at hm
  linarith

theorem pure (h : Large d) (i : I) (hv : d.v i = 0) : d.u i = 1 := by
  obtain ⟨a, hi⟩ := d.neg i
  obtain ⟨j, hu⟩ := d.uz
  obtain ⟨b, hj⟩ := d.pos j
  obtain ⟨c, he, hs, hci, _⟩ := exchange d h hi hj hv hu
  have hcc := common_large d h hi hj hv hu hs
  have hc : c ∈ d.cut b ∧ c ∉ d.cut a := mem_sdiff.mp (hs.symm ▸ mem_singleton_self c)
  have hin : i ∉ d.cut b := fun e => hj (exclude d h e hv hu)
  have hz (x : I) (hxa : x ∈ d.cut a) (hxi : x ≠ i) : d.u x = 0 := by
    by_cases hxj : x = j
    · rw [hxj, hu]
    have hxb : x ∈ d.cut b := by
      by_contra hn
      have hm : x ∈ d.cut a \ d.cut b := mem_sdiff.mpr ⟨hxa, hn⟩
      rw [he, mem_insert, mem_singleton] at hm
      exact hm.elim hxi hxj
    have hxc : x ≠ c := fun e => hc.2 (e ▸ hxa)
    obtain ⟨k, hxk⟩ := d.pos x
    have hck : c ∈ d.cut k := by
      by_contra hn
      exact (inside d h hj hu hxb hc.1 hxc).not_ge (pos_pair d hxk hn hxc)
    have hik : i ∉ d.cut k := by
      intro h1
      have h2 := neg_pair d h1 hck (show i ≠ c from fun e => hin (e.symm ▸ hc.1))
      linarith
    have hsub : (d.cut k).erase j ⊆ (d.cut b).erase x := by
      intro t ht
      obtain ⟨htj, htk⟩ := mem_erase.mp ht
      refine mem_erase.mpr ⟨fun e => hxk (e ▸ htk), ?_⟩
      by_contra htb
      have htc : t ≠ c := fun e => htb (e.symm ▸ hc.1)
      have hta : t ∈ d.cut a := by
        by_contra hn
        exact (outside d h hi hv hn hc.2 htc).not_ge (neg_pair d htk hck htc)
      have ht' : t ∈ d.cut a \ d.cut b := mem_sdiff.mpr ⟨hta, htb⟩
      rw [he, mem_insert, mem_singleton] at ht'
      exact ht'.elim (fun e => hik (e ▸ htk)) htj
    have hm := sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => d.hu y)
    rw [sum_erase_eq_sub hxb, d.uneg] at hm
    have ht : ∑ y ∈ (d.cut k).erase j, d.u y = 1 := by
      by_cases hjk : j ∈ d.cut k
      · rw [sum_erase_eq_sub hjk, hu, sub_zero, d.uneg]
      rw [erase_eq_of_notMem hjk, d.uneg]
    linarith [d.hu x]
  simpa only [sum_eq_single i hz (fun hn => (hn hi).elim)] using d.uneg a

/-- Scaled weights are all zero or one, with a unique common vertex. -/
theorem central (h : Large d) :
    ∃ c, d.u c = 1 ∧ d.v c = 1 ∧
      ∀ x, x ≠ c → (d.u x = 1 ∧ d.v x = 0) ∨ (d.u x = 0 ∧ d.v x = 1) := by
  obtain ⟨i, hv⟩ := d.vz
  obtain ⟨a, hi⟩ := d.neg i
  obtain ⟨j, hu⟩ := d.uz
  obtain ⟨b, hj⟩ := d.pos j
  obtain ⟨c, _, hs, hci, hcj⟩ := exchange d h hi hj hv hu
  have h1 := pure d h i hv
  have h2 : d.v j = 1 := pure (dual d) (dual_large d h) j hu
  refine ⟨c, hci.trans h1, hcj.trans h2, ?_⟩
  intro x hx
  by_cases hvx : d.v x = 0
  · exact Or.inl ⟨pure d h x hvx, hvx⟩
  by_cases hux : d.u x = 0
  · exact Or.inr ⟨hux, pure (dual d) (dual_large d h) x hux⟩
  exfalso
  have hxi : x ≠ i := fun e => hvx (e.symm ▸ hv)
  have hxj : x ≠ j := fun e => hux (e.symm ▸ hu)
  have hxa : x ∉ d.cut a := by
    intro hxa'
    exact hux (by linarith [neg_pair d hxa' hi hxi, d.hu x])
  have hxb : x ∈ d.cut b := by
    by_contra hn
    exact hvx (by linarith [pos_pair d hn hj hxj, d.hv x])
  have hmem : x ∈ d.cut b \ d.cut a := mem_sdiff.mpr ⟨hxb, hxa⟩
  rw [hs, mem_singleton] at hmem
  exact hx hmem

def ExceptionAt (a : J) (x : I) : Prop :=
  (x ∈ d.cut a ∧ d.v x = 0) ∨ (x ∉ d.cut a ∧ d.u x = 0)

theorem unit_loss {a : J} {x : I} (h : ExceptionAt d a x) : loss d a x = 1 := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [loss, h1, h2]

theorem exception_unique (h : Large d) (a : J) : ∃! x, ExceptionAt d a x := by
  obtain ⟨c, _, _, hc⟩ := central d h
  have he : ∃ x, ExceptionAt d a x := by
    by_cases ha : c ∈ d.cut a
    · by_contra! h0
      have hvx : ∑ x ∈ (d.cut a)ᶜ, d.v x = 0 := by
        refine sum_eq_zero fun x hx => ?_
        have hx' := mem_compl.mp hx
        exact (hc x (fun e => hx' (e.symm ▸ ha))).elim And.right
          (fun g => (h0 x (Or.inr ⟨hx',g.1⟩)).elim)
      linarith [d.vpos a]
    · by_contra! h0
      have hux : ∑ x ∈ d.cut a, d.u x = 0 := by
        refine sum_eq_zero fun x hx => ?_
        exact (hc x (fun e => ha (e ▸ hx))).elim
          (fun g => (h0 x (Or.inl ⟨hx,g.2⟩)).elim) And.left
      linarith [d.uneg a]
  obtain ⟨x,hx⟩ := he
  refine ⟨x,hx, fun y hy => ?_⟩
  by_contra hne
  have e := exceptional d h (unit_loss d hx)
  have hle := single_le_sum (f := loss d a) (fun k _ => loss_nonneg d a k)
    (mem_erase.mpr ⟨hne, mem_univ y⟩ : y ∈ univ.erase x)
  linarith [unit_loss d hy]

theorem center_cut (h : Large d) {c : I} (hu : d.u c = 1) (hv : d.v c = 1)
    {a : J} {i : I} (he : ExceptionAt d a i) : c ∈ d.cut a ↔ d.u i = 0 := by
  rcases he with ⟨hi,hv'⟩|⟨hi,hu'⟩
  · have hu' := pure d h i hv'
    have hn : c ≠ i := by intro e; rw [e] at hv; linarith
    exact iff_of_false (fun hc => by linarith [neg_pair d hc hi hn]) (by linarith)
  · have hv' : d.v i = 1 := pure (dual d) (dual_large d h) i hu'
    have hn : c ≠ i := by intro e; rw [e] at hu; linarith
    exact iff_of_true (by by_contra hc; linarith [pos_pair d hc hi hn]) hu'

theorem exceptional_index (h : Large d) {c : I} (hu : d.u c = 1) (hv : d.v c = 1)
    (hc : ∀ x, x ≠ c → (d.u x = 1 ∧ d.v x = 0) ∨ (d.u x = 0 ∧ d.v x = 1)) :
    ∃ e : J → {x // x ≠ c}, Function.Surjective e ∧
      ∀ a x, (e a).val = x ↔ ExceptionAt d a x := by
  have ex (a : J) : ∃ x : {x // x ≠ c}, ExceptionAt d a x.val := by
    obtain ⟨x,hx,_⟩ := exception_unique d h a
    have hxne : x ≠ c := by
      rintro rfl
      rcases hx with ⟨_,hx⟩|⟨_,hx⟩ <;> linarith
    exact ⟨⟨x,hxne⟩,hx⟩
  choose e he using ex
  have eq (a : J) (x : I) : (e a).val = x ↔ ExceptionAt d a x := by
    constructor
    · rintro rfl
      exact he a
    exact fun hx => (exception_unique d h a).unique (he a) hx
  refine ⟨e, ?_, eq⟩
  intro x
  rcases hc x.val x.property with ⟨_,hx⟩ | ⟨hx,_⟩
  · obtain ⟨a,ha⟩ := d.neg x
    exact ⟨a, Subtype.ext ((eq a x).mpr (Or.inl ⟨ha,hx⟩))⟩
  · obtain ⟨a,ha⟩ := d.pos x
    exact ⟨a, Subtype.ext ((eq a x).mpr (Or.inr ⟨ha,hx⟩))⟩

/-- In the simplex dimensions the columns are in bijection with the
noncentral vertices. Each noncentral row has only one exceptional sign. -/
theorem classification [Fintype J] (h : Large d) (hd : Fintype.card I = Fintype.card J + 1) :
    ∃ (c : I) (e : J ≃ {x // x ≠ c}), d.u c = 1 ∧ d.v c = 1 ∧
      (∀ a, c ∈ d.cut a ↔ d.u (e a) = 0) ∧
      ∀ x, x ≠ c →
        (d.u x = 1 ∧ d.v x = 0 ∧ ∀ a, x ∈ d.cut a ↔ (e a).val = x) ∨
        (d.u x = 0 ∧ d.v x = 1 ∧ ∀ a, x ∉ d.cut a ↔ (e a).val = x) := by
  obtain ⟨c,hu,hv,hc⟩ := central d h
  obtain ⟨e,he,eq⟩ := exceptional_index d h hu hv hc
  have hb : Function.Bijective e := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨he, by simp [Fintype.card_subtype_compl, hd]⟩
  refine ⟨c, Equiv.ofBijective e hb,hu,hv, fun a =>
    center_cut d h hu hv ((eq a (e a)).mp rfl), fun x hx => ?_⟩
  change (d.u x = 1 ∧ d.v x = 0 ∧ ∀ a, x ∈ d.cut a ↔ (e a).val = x) ∨
    (d.u x = 0 ∧ d.v x = 1 ∧ ∀ a, x ∉ d.cut a ↔ (e a).val = x)
  rcases hc x hx with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact Or.inl ⟨h1,h2, fun a => by simp [eq, ExceptionAt, h1, h2]⟩
  exact Or.inr ⟨h1,h2, fun a => by simp [eq, ExceptionAt, h1, h2]⟩

end CHSH.Quantum.Shared.SignSection
