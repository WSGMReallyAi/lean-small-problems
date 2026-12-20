module

public import LeanSmallProblems.Erdos677.Profile

/-!
# 任意删格规则下的扩张、严格 Hall 条件和连通性

每个破坏扩张的删法必包含一个矩形的全部有效边。任意向下封闭的
删格规则只需检验这些障碍，包含按格数、乘积、直线族给出的规则。
-/

@[expose] public section
namespace Erdos677.Robust
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
  {E D : Finset (α × α)} {r : ℕ}

def neighbors (E : Finset (α × α)) (I : Finset α) :=
  univ.filter fun j ↦ ∃ i ∈ I, (i, j) ∈ E

def expands (E : Finset (α × α)) (r : ℕ) :=
  ∀ I : Finset α, I.Nonempty → min (Fintype.card α) (#I + r) ≤ #(neighbors E I)

def critical (I J : Finset α) (r : ℕ) :=
  I.Nonempty ∧ J.Nonempty ∧ Fintype.card α < #I + #J + r

lemma touch {i j : α} {I : Finset α} (hi : i ∈ I) (he : (i, j) ∈ E) :
    j ∈ neighbors E I := mem_filter.mpr ⟨mem_univ _,i,hi,he⟩

theorem after_delete :
    expands (E \ D) r ↔ ∀ I J : Finset α, critical I J r → ¬ E ∩ (I ×ˢ J) ⊆ D := by
  constructor
  · intro h I J hc hd
    obtain ⟨hi,hj,hc⟩ := hc
    have hs : neighbors (E \ D) I ⊆ Jᶜ := by
      intro j hj'
      obtain ⟨i,hi',he⟩ := (mem_filter.mp hj').2
      exact mem_compl.mpr fun hjt ↦ (mem_sdiff.mp he).2
        (hd (mem_inter.mpr ⟨(mem_sdiff.mp he).1,mem_product.mpr ⟨hi',hjt⟩⟩))
    have hu := (h I hi).trans (card_le_card hs)
    rw [card_compl] at hu
    have := card_pos.mpr hj
    have := card_le_univ J
    omega
  · intro h I hi
    by_contra! hl
    let N := neighbors (E \ D) I
    have hh : #(Nᶜ) = Fintype.card α - #N := card_compl _
    change #N < _ at hl
    apply h I Nᶜ ⟨hi,card_pos.mp (by omega),by omega⟩
    rintro ⟨i,j⟩ hz
    obtain ⟨he,hij⟩ := mem_inter.mp hz
    obtain ⟨hi',hj⟩ := mem_product.mp hij
    by_contra hd
    exact mem_compl.mp hj (touch hi' (mem_sdiff.mpr ⟨he,hd⟩))

theorem hereditary {allow : Finset (α × α) → Prop}
    (down : ∀ {A B}, A ⊆ B → allow B → allow A) :
    (∀ D, allow D → expands (E \ D) r) ↔
      ∀ I J : Finset α, critical I J r → ¬ allow (E ∩ (I ×ˢ J)) := by
  constructor
  · intro h I J hc ha
    exact after_delete.mp (h _ ha) I J hc Subset.rfl
  · intro h D hd
    exact after_delete.mpr fun I J hc hs ↦ h I J hc (down hs hd)

theorem product_budget (u : α × α → ℕ) (hu : ∀ z, 0 < u z) (B : ℕ) :
    (∀ D, (∏ z ∈ D, u z) ≤ B → expands (E \ D) r) ↔
      ∀ I J : Finset α, critical I J r → B < ∏ z ∈ E ∩ (I ×ˢ J), u z := by
  simp only [← not_le]
  apply hereditary
  exact fun hs hb ↦ (prod_le_prod_of_subset_of_one_le hs (fun i _ _ ↦ hu i)).trans hb

def graph (E : Finset (α × α)) : SimpleGraph (α ⊕ α) :=
  SimpleGraph.fromRel fun u v ↦ match u,v with
  | .inl i, .inr j => (i, j) ∈ E
  | _, _ => False

omit [Fintype α] [DecidableEq α] in
lemma reach {i j : α} (he : (i, j) ∈ E) :
    (graph E).Reachable (.inl i) (.inr j) :=
  SimpleGraph.Adj.reachable ⟨by simp,Or.inl he⟩

theorem connected [Nonempty α] (h : expands E 1) : (graph E).Connected := by
  classical
  let v : α ⊕ α := Sum.inl (Classical.arbitrary α)
  let I := univ.filter fun i ↦ (graph E).Reachable v (.inl i)
  have hi : I.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl v⟩⟩
  have step (j) (hj : j ∈ neighbors E I) : (graph E).Reachable v (.inr j) := by
    obtain ⟨i,hit,he⟩ := (mem_filter.mp hj).2
    exact (mem_filter.mp hit).2.trans (reach he)
  have hh : I = univ := by
    by_contra hne
    have ht := (card_eq_iff_eq_univ I).not.mpr hne
    have hc := card_le_univ I
    have hd : Disjoint (neighbors E I) (neighbors E Iᶜ) := by
      refine disjoint_left.mpr fun j hj hj' ↦ ?_
      obtain ⟨i,hit,he⟩ := (mem_filter.mp hj').2
      exact mem_compl.mp hit (mem_filter.mpr ⟨mem_univ _,(step _ hj).trans (reach he).symm⟩)
    have he := card_le_univ (neighbors E I ∪ neighbors E Iᶜ)
    rw [card_union_of_disjoint hd] at he
    have ha := h I hi
    have hb := h Iᶜ (card_pos.mp (by rw [card_compl]; omega))
    rw [card_compl] at hb
    omega
  have hn : neighbors E I = univ := by
    have ha := h I hi
    rw [hh,card_univ] at ha
    rw [hh,← card_eq_iff_eq_univ]
    have := card_le_univ (neighbors E univ)
    omega
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v,?_⟩
  rintro (i|j)
  · exact (mem_filter.mp (show i ∈ I by rw [hh]; simp)).2
  · exact step j (by rw [hn]; simp)

/-- 任意格权。对所有容许删除的严格裕度，矩形乘积判据是充要的。 -/
theorem occupied (u : α × α → ℕ) (hu : ∀ z, 0 < u z) (B : ℕ) :
    (∀ D, (∏ z ∈ D, u z) ≤ B →
      expands ((univ.filter fun z ↦ 1 < u z) \ D) r) ↔
      ∀ I J : Finset α, critical I J r → B < ∏ z ∈ I ×ˢ J, u z := by
  rw [product_budget u hu]
  have eq (I J : Finset α) : (∏ z ∈ (univ.filter fun z ↦ 1 < u z) ∩ (I ×ˢ J), u z) =
      ∏ z ∈ I ×ˢ J, u z := by
    apply prod_subset inter_subset_right
    intro z hz hn
    have ht : ¬ 1 < u z := fun h ↦ hn (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,hz⟩)
    have := hu z
    omega
  simp only [eq]

omit [DecidableEq α] in
lemma area {I J : Finset α} (hc : critical I J r) :
    max 1 (Fintype.card α - r) ≤ #(I ×ˢ J) := by
  obtain ⟨hi,hj,hc⟩ := hc
  have hu := card_pos.mpr hi
  have hv := card_pos.mpr hj
  rw [card_product]
  have hh : #I + #J ≤ #I * #J + 1 := by
    nlinarith [Nat.mul_le_mul_right (#J - 1) (show 1 ≤ #I by omega),
      Nat.sub_add_cancel (show 1 ≤ #J by omega)]
  exact max_le (Nat.mul_pos hu hv) (by rw [Nat.sub_le_iff_le_add]; omega)

open Packets
open scoped Nat
abbrev Axis (k : ℕ) := ↥(Ioc 0 k)
def coord {k : ℕ} (z : Axis k × Axis k) := (z.1.val,z.2.val)
def active (m n k : ℕ) := univ.filter fun z : Axis k × Axis k ↦ 1 < packet m n k (coord z)

lemma coord_mem {k : ℕ} (z : Axis k × Axis k) : coord z ∈ grid k :=
  mem_product.mpr ⟨z.1.property,z.2.property⟩

/-- 从任意区域的统一下界，得删格后的任意阶邻域扩张。 -/
theorem expansion {m n k B : ℕ}
    (hb : ∀ S ⊆ grid k, max 1 (k - r) ≤ #S → B < Overlap.mass m n k S)
    (D : Finset (Axis k × Axis k)) (hd : (∏ z ∈ D, packet m n k (coord z)) ≤ B) :
    expands (active m n k \ D) r := by
  have hu (z : Axis k × Axis k) := packet_pos m n k (coord_mem z)
  refine (occupied (r := r) _ hu B).mpr ?_ D hd
  intro I J hc
  have ht := area hc
  rw [Fintype.card_coe,Nat.card_Ioc,Nat.sub_zero] at ht
  have hi : Function.Injective (@coord k) :=
    fun _ _ h ↦ Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hs : (I ×ˢ J).image coord ⊆ grid k := by
    intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact coord_mem t
  have hh := hb _ hs (by rwa [card_image_of_injective _ hi])
  rwa [Overlap.mass,prod_image hi.injOn] at hh

/-- 高阶估计只需给出大区域补集的非零整数证书。 -/
theorem deletion_bound {m n k s B H d : ℕ} (hk : 0 < k)
    (hd : lcmInterval m k ∣ lcmInterval n k)
    (hw : ∀ S ⊆ grid k, max 1 (k - r) ≤ #S →
      ∃ a : ℤ, a ≠ 0 ∧ a.natAbs ≤ H * m ^ d ∧
        ∀ z ∈ grid k \ S, (cell m n z : ℤ) ^ s ∣ a)
    (ht : ((k - 1)! * Nat.lcmUpto k) ^ s * (H * m ^ d * B ^ s) < (m + 1) ^ (k * s))
    (D : Finset (Axis k × Axis k)) (hD : (∏ z ∈ D, packet m n k (coord z)) ≤ B) :
    expands (active m n k \ D) r := by
  refine expansion ?_ D hD
  intro S hs hc
  obtain ⟨a,ha,hb,he⟩ := hw S hs hc
  have hu := joint_bound (H := k) le_rfl sdiff_subset ha hb he
  by_contra! hl
  have hh := Nat.pow_le_pow_left (Packets.mass k hk hd) s
  rw [mul_pow,← prod_sdiff (f := packet m n k) hs,mul_pow (∏ z ∈ grid k \ S, _),← pow_mul] at hh
  exact ht.not_ge (hh.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (Nat.pow_le_pow_left hl _))))

/-- 对任意顶点二分，所有跨越二分的有效格形成恰能切断这两侧的删集。 -/
def boundary (E : Finset (α × α)) (P : Finset (α ⊕ α)) :=
  E.filter fun z ↦ ¬ (Sum.inl z.1 ∈ P ↔ Sum.inr z.2 ∈ P)

theorem connected_iff [Nonempty α] :
    (graph (E \ D)).Connected ↔
      ∀ P : Finset (α ⊕ α), P.Nonempty → P ≠ univ → ¬ boundary E P ⊆ D := by
  classical
  constructor
  · intro h P hp hn hd
    have hv {i j} (he : (i, j) ∈ E \ D) : Sum.inl i ∈ P ↔ Sum.inr j ∈ P := by
      by_contra hh
      exact (mem_sdiff.mp he).2 (hd (mem_filter.mpr ⟨(mem_sdiff.mp he).1,hh⟩))
    have he {v w} (ha : (graph (E \ D)).Adj v w) : v ∈ P ↔ w ∈ P := by
      rcases ha with ⟨_,ha|ha⟩ <;> cases v <;> cases w <;>
        first | exact False.elim ha | exact hv ha | exact (hv ha).symm
    have same {v w} (path : (graph (E \ D)).Walk v w) : v ∈ P ↔ w ∈ P := by
      induction path with
      | nil => rfl
      | cons a _ ih => exact (he a).trans ih
    obtain ⟨v,hv⟩ := hp
    apply hn
    apply eq_univ_of_forall
    intro w
    obtain ⟨path⟩ := h.preconnected v w
    exact (same path).mp hv
  · intro h
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    let v : α ⊕ α := Sum.inl (Classical.arbitrary α)
    let P := univ.filter fun w ↦ (graph (E \ D)).Reachable v w
    have hp : P.Nonempty := ⟨v,mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl v⟩⟩
    have hd : boundary E P ⊆ D := by
      rintro ⟨i,j⟩ hz
      obtain ⟨he,hn⟩ := mem_filter.mp hz
      by_contra hh
      have e := reach (mem_sdiff.mpr ⟨he,hh⟩)
      apply hn
      simp only [P,mem_filter,mem_univ,true_and]
      exact ⟨fun a ↦ a.trans e,fun a ↦ a.trans e.symm⟩
    have hu : P = univ := by by_contra hn; exact h P hp hn hd
    exact ⟨v,fun w ↦ (mem_filter.mp (show w ∈ P by rw [hu]; simp)).2⟩

theorem connected_hereditary [Nonempty α] {allow : Finset (α × α) → Prop}
    (down : ∀ {A B}, A ⊆ B → allow B → allow A) :
    (∀ D, allow D → (graph (E \ D)).Connected) ↔
      ∀ P : Finset (α ⊕ α), P.Nonempty → P ≠ univ → ¬ allow (boundary E P) := by
  constructor
  · intro h P hp hn ha
    exact connected_iff.mp (h _ ha) P hp hn Subset.rfl
  · intro h D hd
    exact connected_iff.mpr fun P hp hn hs ↦ h P hp hn (down hs hd)

end Erdos677.Robust
