module

public import LeanSmallProblems.Erdos677.Cuts

/-!
# Erdős 677 的两组配对

用 Hall 定理把全部割条件转换为同时存在的两组不共边的匹配。
-/

@[expose] public section
namespace Erdos677.Cuts
open Finset
open scoped Nat

private abbrev Slot := ℕ × Bool
private abbrev Edge := ℕ × ℕ

/-- 允许在任意给定的二部图上配对。 -/
def choices (n k : ℕ) (P : ℕ → ℕ → Bool) (x : ℕ) (T : Finset ℕ) :=
  (Ioc n (n+k)).filter fun y ↦ y ∉ T ∧ P x y = true

def edges (n k : ℕ) (P : ℕ → ℕ → Bool) (S T : Finset ℕ) :=
  ∑ x ∈ S, #(choices n k P x T)

private def options (n k L : ℕ) (P : ℕ → ℕ → Bool) (A : Finset ℕ) :
    (↥A × Bool) ⊕ Edge → Finset (Edge ⊕ Slot)
  | .inl (x, _) => ({x.val} ×ˢ choices n k P x.val ∅).disjSum
      (Ioc (n + k) (n + k + L) ×ˢ univ)
  | .inr e => ({e} : Finset Edge).disjSum ({e.2} ×ˢ univ)

/-- 行的两个副本各请求一个格，格本身也提出申请。若格被占用，
它的申请必须转给其列的两个位置之一。另设 L 个备用列。 -/
private theorem route {n k L : ℕ} {P : ℕ → ℕ → Bool} {A : Finset ℕ}
    (hc : ∀ S ⊆ A, ∀ T ⊆ Ioc n (n + k), 2 * #S ≤ 2 * #T + edges n k P S T + 2 * L) :
    ∃ f, Function.Injective f ∧ ∀ i, f i ∈ options n k L P A i := by
  apply (all_card_le_biUnion_card_iff_exists_injective _).mp
  intro W
  let S := W.toLeft.image fun z ↦ z.1.val
  let T := W.toRight.image Prod.snd ∩ Ioc n (n + k)
  let N := W.biUnion (options n k L P A)
  have hs : S ⊆ A := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.1.property
  have hf : W.toRight ⊆ N.toLeft := by
    intro e he
    apply mem_toLeft.mpr
    exact mem_biUnion.mpr ⟨.inr e,mem_toRight.mp he, by simp [options]⟩
  have hw : #W.toLeft + #W.toRight = #W := card_toLeft_add_card_toRight
  have hn : #N.toLeft + #N.toRight = #N := card_toLeft_add_card_toRight
  change #W ≤ #N
  rcases W.toLeft.eq_empty_or_nonempty with h | ⟨w,hw'⟩
  · rw [h, card_empty] at hw
    have := card_le_card hf
    omega
  have hr : #W.toLeft ≤ #(S ×ˢ (univ : Finset Bool)) := by
    apply card_le_card_of_injOn (fun z ↦ (z.1.val,z.2))
    · exact fun z hz ↦ mem_product.mpr ⟨mem_image_of_mem _ hz,mem_univ _⟩
    · intro x _ y _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd ℕ Bool) h)
  let C := Ioc (n + k) (n + k + L)
  have hc' : (T ∪ C) ×ˢ (univ : Finset Bool) ⊆ N.toRight := by
    rintro ⟨y,b⟩ h
    apply mem_toRight.mpr
    apply mem_biUnion.mpr
    rcases mem_union.mp (mem_product.mp h).1 with ht | hd
    · obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_inter.mp ht).1
      exact ⟨.inr e,mem_toRight.mp he,by simp [options]⟩
    · exact ⟨.inl w,mem_toLeft.mp hw',by simpa [options,C] using hd⟩
  have dc : Disjoint T C := by
    apply disjoint_left.mpr
    intro y hy hy'
    exact (mem_Ioc.mp hy').1.not_ge (mem_Ioc.mp (mem_inter.mp hy).2).2
  have hcol := card_le_card hc'
  rw [card_product,card_union_of_disjoint dc, show #C = L by simp [C],card_univ,
    Fintype.card_bool] at hcol
  rw [card_product,card_univ,Fintype.card_bool] at hr
  let E := S.sigma fun x ↦ choices n k P x T
  have he : #E ≤ #(N.toLeft \ W.toRight) := by
    apply card_le_card_of_injOn (fun z ↦ (z.1,z.2))
    · rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy⟩ := mem_sigma.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨hy₁,hy₂,hy₃⟩ := mem_filter.mp hy
      apply mem_sdiff.mpr
      refine ⟨mem_toLeft.mpr (mem_biUnion.mpr ⟨.inl u,mem_toLeft.mp hu,?_⟩),?_⟩
      · exact inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_singleton_self _,
          mem_filter.mpr ⟨hy₁,notMem_empty _,hy₃⟩⟩)
      · intro h
        exact hy₂ (mem_inter.mpr ⟨mem_image_of_mem Prod.snd h,hy₁⟩)
    · intro x _ y _ h
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  rw [card_sdiff_of_subset hf, show #E = edges n k P S T by exact card_sigma _ _] at he
  have := hc S hs T inter_subset_right
  have := card_le_card hf
  omega

private theorem slots {n k L : ℕ} {P : ℕ → ℕ → Bool} {A : Finset ℕ}
    (hc : ∀ S ⊆ A, ∀ T ⊆ Ioc n (n + k), 2 * #S ≤ 2 * #T + edges n k P S T + 2 * L) :
    ∃ g : ↥A × Bool → Slot, Function.Injective g ∧
      (∀ i, (g i).1 ∈ Ioc n (n + k + L)) ∧
      ∀ i, (g i).1 ≤ n + k → (g i).1 ∈ choices n k P i.1.val ∅ ∧
        ∀ j, i.1 = j.1 → (g i).1 = (g j).1 → i = j := by
  obtain ⟨f,hf,hm⟩ := route hc
  have h (i : ↥A × Bool) : ∃ j s, f j = Sum.inr s ∧ s.1 ∈ Ioc n (n + k + L) ∧
      ((j = Sum.inl i ∧ n + k < s.1) ∨ (j = Sum.inr (i.1.val,s.1) ∧
        f (.inl i) = Sum.inl (i.1.val,s.1) ∧ s.1 ∈ choices n k P i.1.val ∅)) := by
    have h₀ := hm (.inl i)
    cases h₁ : f (.inl i) with
    | inr s =>
      rw [h₁] at h₀
      obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_product.mp (inr_mem_disjSum.mp h₀)).1
      exact ⟨_,s,h₁,mem_Ioc.mpr ⟨by omega,hu⟩,.inl ⟨rfl,hl⟩⟩
    | inl e =>
      rw [h₁] at h₀
      obtain ⟨hx,hy⟩ := mem_product.mp (inl_mem_disjSum.mp h₀)
      have he : e.1 = i.1.val := mem_singleton.mp hx
      have h₂ := hm (.inr e)
      cases h₃ : f (.inr e) with
      | inl e' =>
        rw [h₃] at h₂
        have he' : e' = e := mem_singleton.mp (inl_mem_disjSum.mp h₂)
        subst e'
        cases hf (h₃.trans h₁.symm)
      | inr s =>
        rw [h₃] at h₂
        have hy' : s.1 = e.2 := mem_singleton.mp (mem_product.mp (inr_mem_disjSum.mp h₂)).1
        have eq : e = (i.1.val,s.1) := Prod.ext he hy'.symm
        have hmem := mem_Ioc.mp (mem_filter.mp hy).1
        exact ⟨_,s,h₃,mem_Ioc.mpr (by omega),.inr ⟨by rw [eq],by rw [eq],
          by rw [hy']; exact hy⟩⟩
  choose j g hj hg hh using h
  have aux (i u : ↥A × Bool) (he : j i = j u) : i = u := by
    rcases hh i with ⟨h₁,_⟩ | ⟨h₁,h₂,_⟩ <;>
      rcases hh u with ⟨h₃,_⟩ | ⟨h₃,h₄,_⟩ <;> rw [h₁,h₃] at he
    · exact Sum.inl.inj he
    · contradiction
    · contradiction
    · exact Sum.inl.inj (hf (h₂.trans ((congrArg Sum.inl (Sum.inr.inj he)).trans h₄.symm)))
  refine ⟨g,fun i u hu ↦ aux i u (hf (by rw [hj,hj,hu])),hg,?_⟩
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := (hh i).resolve_left fun h ↦ h.2.not_ge hi
  refine ⟨h₂,?_⟩
  intro u hx hy
  obtain ⟨_,h₃,_⟩ := (hh u).resolve_left fun h ↦ h.2.not_ge (hy ▸ hi)
  exact Sum.inl.inj (hf (by rw [h₁,h₃,hx,hy]))

/-- 一个从双份行到双份列的单射可以给每行的两个位置重新排序，
使两个位置分别给出列上的单射。先补成置换，再用 Hall 选第一组。 -/
private theorem split_slots {α β : Type} [Finite α] [Finite β]
    (g : α × Bool → β × Bool) (hg : Function.Injective g) :
    ∃ b : α → Bool, Function.Injective (fun x ↦ (g (x,b x)).1) ∧
      Function.Injective (fun x ↦ (g (x,!(b x))).1) := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hc := Fintype.card_le_of_injective _ hg
  simp only [Fintype.card_prod,Fintype.card_bool] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (by omega : Fintype.card α ≤ Fintype.card β)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun z : α × Bool ↦ (e z.1,z.2)) g
    (by
      intro x y h
      exact Prod.ext (e.injective (congrArg Prod.fst h))
        (congrArg (@Prod.snd β Bool) h)) hg
  let t (x : β) := (univ : Finset Bool).image fun b ↦ (p (x,b)).1
  have hall (s : Finset β) : #s ≤ #(s.biUnion t) := by
    have h : #((s ×ˢ (univ : Finset Bool)).image p) ≤ #((s.biUnion t) ×ˢ
        (univ : Finset Bool)) := by
      apply card_le_card
      intro z hz
      obtain ⟨⟨x,b⟩,hx,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_biUnion.mpr ⟨x,(mem_product.mp hx).1,
        mem_image.mpr ⟨b,mem_univ _,rfl⟩⟩,mem_univ _⟩
    rw [card_image_of_injective _ p.injective,card_product,card_product,
      card_univ,Fintype.card_bool] at h
    omega
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  choose b _ hb using fun x ↦ mem_image.mp (hm x)
  have h₂ : Function.Injective (fun x ↦ (p (x,!(b x))).1) := by
    intro x y h
    obtain ⟨z,hz⟩ := Finite.surjective_of_injective hf (p (x,!(b x))).1
    have ne (w : β) : p (z,b z) ≠ p (w,!(b w)) := by
      intro he
      obtain ⟨rfl,hb'⟩ := Prod.mk.inj (p.injective he)
      simp at hb'
    have hx : (p (z,b z)).2 ≠ (p (x,!(b x))).2 :=
      fun he ↦ ne x (Prod.ext ((hb z).trans hz) he)
    have hy : (p (z,b z)).2 ≠ (p (y,!(b y))).2 :=
      fun he ↦ ne y (Prod.ext (((hb z).trans hz).trans h) he)
    have he : (p (x,!(b x))).2 = (p (y,!(b y))).2 := by
      revert hx hy
      generalize (p (z,b z)).2 = a
      generalize (p (x,!(b x))).2 = c
      generalize (p (y,!(b y))).2 = d
      cases a <;> cases c <;> cases d <;> simp
    exact (Prod.mk.inj (p.injective (Prod.ext h he))).1
  have h₁ : Function.Injective (fun x ↦ (p (x,b x)).1) := by
    simpa only [show (fun x ↦ (p (x,b x)).1) = f from funext hb] using hf
  refine ⟨fun x ↦ b (e x),?_,?_⟩
  · intro x y he
    apply e.injective
    apply h₁
    simpa only [← hp] using he
  · intro x y he
    apply e.injective
    apply h₂
    simpa only [← hp] using he

/-- 从一个带备用列的单射取出真实部分。 -/
private theorem restrict_real {A : Finset ℕ} {n k L : ℕ}
    (f : ↥A → ℕ) (hf : Function.Injective f) (hu : ∀ x, f x ≤ n + k + L) :
    ∃ S ⊆ A, #A ≤ #S + L ∧ ∃ g : ℕ → ℕ, Set.InjOn g S ∧
      ∀ x ∈ S, ∃ h : x ∈ A, g x = f ⟨x,h⟩ ∧ g x ≤ n + k := by
  let g (x : ℕ) := if h : x ∈ A then f ⟨x,h⟩ else 0
  have hg (x : ℕ) (hx : x ∈ A) : g x = f ⟨x,hx⟩ := by simp [g,hx]
  have hi : Set.InjOn g A := by
    intro x hx y hy he
    rw [hg x hx,hg y hy] at he
    exact congrArg Subtype.val (hf he)
  let S := A.filter fun x ↦ g x ≤ n + k
  refine ⟨S,filter_subset _ _,?_,g,hi.mono (show S ⊆ A from filter_subset _ _),?_⟩
  · have hh : #(A \ S) ≤ #(Ioc (n + k) (n + k + L)) := by
      apply card_le_card_of_injOn g _ (hi.mono (show A \ S ⊆ A from sdiff_subset))
      intro x hx
      obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      exact mem_Ioc.mpr ⟨lt_of_not_ge fun h ↦ hn (mem_filter.mpr ⟨hx,h⟩),
        by rw [hg x hx]; exact hu _⟩
    rw [card_sdiff_of_subset (show S ⊆ A from filter_subset _ _),Nat.card_Ioc] at hh
    omega
  · intro x hx
    exact ⟨(mem_filter.mp hx).1,hg x (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩

/-- 一组配对。每行每列至多出现一次，每对有超过 H 的共同素数幂。 -/
def Matching (m r n k H : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  S ⊆ Ioc m (m + r) ∧ Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ Ioc n (n + k) ∧
    ∃ p e : ℕ, p.Prime ∧ H < p ^ e ∧ p ^ e ∣ x ∧ p ^ e ∣ f x

def Supported (m r n k : ℕ) (P : ℕ → ℕ → Bool) (S : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  S ⊆ Ioc m (m+r) ∧ Set.InjOn f S ∧ ∀ x ∈ S, f x ∈ Ioc n (n+k) ∧ P x (f x) = true

/-- 任意二部图的割条件推出两组不共边的匹配。 -/
theorem pack_graph {m n k r D : ℕ} {P : ℕ → ℕ → Bool} {A : Finset ℕ} (ha : A ⊆ Ioc m (m + r))
    (hcut : ∀ S ⊆ A, ∀ T ⊆ Ioc n (n + k), 2 * #S ≤ 2 * #T + edges n k P S T + D) :
    ∃ S T : Finset ℕ, ∃ f g : ℕ → ℕ, Supported m r n k P S f ∧ Supported m r n k P T g ∧
      (∀ x ∈ S, x ∈ T → f x ≠ g x) ∧
      #A ≤ #S + (D + 1) / 2 ∧ #A ≤ #T + (D + 1) / 2 := by
  let L := (D + 1) / 2
  obtain ⟨v,hv,hu,hw⟩ := slots (n := n) (k := k) (P := P) (L := L) (A := A)
    (fun S hs T hT ↦ (hcut S hs T hT).trans (by unfold L; omega))
  let Y := Ioc n (n + k + L)
  let z (i : ↥A × Bool) : ↥Y × Bool := (⟨(v i).1, hu i⟩,(v i).2)
  have hz : Function.Injective z := by
    intro i j h
    exact hv (Prod.ext (congrArg (fun a : ↥Y × Bool ↦ a.1.val) h)
      (congrArg (@Prod.snd (↥Y) Bool) h))
  obtain ⟨b,h₁,h₂⟩ := split_slots z hz
  have get (c : ↥A → Bool) (hi : Function.Injective (fun x ↦ (z (x,c x)).1)) :
      ∃ S : Finset ℕ, ∃ f : ℕ → ℕ, Supported m r n k P S f ∧ #A ≤ #S + L ∧
        ∀ x ∈ S, ∃ h : x ∈ A, f x = (v (⟨x,h⟩,c ⟨x,h⟩)).1 := by
    obtain ⟨S,hs,hl,f,hf,hg⟩ := restrict_real (n := n) (k := k) (L := L)
      (fun x : ↥A ↦ (v (x,c x)).1) (fun _ _ h ↦ hi (Subtype.ext h))
      (fun x ↦ (mem_Ioc.mp (hu (x,c x))).2)
    refine ⟨S,f,⟨hs.trans ha,hf,?_⟩,hl,?_⟩
    · intro x hx
      obtain ⟨h,he,hle⟩ := hg x hx
      rw [he] at hle ⊢
      have hmem := (hw (⟨x,h⟩,c ⟨x,h⟩) hle).1
      exact ⟨(mem_filter.mp hmem).1,(mem_filter.mp hmem).2.2⟩
    · intro x hx
      obtain ⟨h,he,_⟩ := hg x hx
      exact ⟨h,he⟩
  obtain ⟨S,f,hs,hl,hf⟩ := get b h₁
  obtain ⟨T,g,ht',hl',hg⟩ := get (fun x ↦ !(b x)) h₂
  refine ⟨S,T,f,g,hs,ht',?_,hl,hl'⟩
  intro x hx hy he
  obtain ⟨h,h₁'⟩ := hf x hx
  obtain ⟨_,h₂'⟩ := hg x hy
  have hle := (mem_Ioc.mp (hs.2.2 x hx).1).2
  rw [h₁'] at hle he
  rw [h₂'] at he
  have heq := (hw (⟨x,h⟩,b ⟨x,h⟩) hle).2 (⟨x,h⟩,!(b ⟨x,h⟩)) rfl he
  simpa using (Prod.mk.inj heq).2

private theorem pack {m n k r H D : ℕ} {A : Finset ℕ} (ha : A ⊆ Ioc m (m + r))
    (hcut : ∀ S ⊆ A, ∀ T ⊆ Ioc n (n + k), 2 * #S ≤ 2 * #T + count n k H S T + D) :
    ∃ S T : Finset ℕ, ∃ f g : ℕ → ℕ, Matching m r n k H S f ∧ Matching m r n k H T g ∧
      (∀ x ∈ S, x ∈ T → f x ≠ g x) ∧
      #A ≤ #S + (D + 1) / 2 ∧ #A ≤ #T + (D + 1) / 2 := by
  let P (x y : ℕ) := decide (¬ Nat.gcd x y ∣ Nat.lcmUpto H)
  have hc : ∀ S ⊆ A, ∀ T ⊆ Ioc n (n+k), 2 * #S ≤ 2 * #T + edges n k P S T + D := by
    simpa only [edges,choices,P,decide_eq_true_eq,count,links] using hcut
  obtain ⟨S,T,f,g,hs,ht,hne,hl,hu⟩ := pack_graph ha hc
  have real {U : Finset ℕ} {v : ℕ → ℕ} (h : Supported m r n k P U v) :
      Matching m r n k H U v := by
    refine ⟨h.1,h.2.1,fun x hx ↦ ⟨(h.2.2 x hx).1,witness ?_⟩⟩
    exact of_decide_eq_true (h.2.2 x hx).2
  exact ⟨S,T,f,g,real hs,real ht,hne,hl,hu⟩

/-- 在同一组参数下得到两组不共边的匹配。允许共用行或列。 -/
theorem two_matchings {m n k r H t D : ℕ} (hr : 2 ≤ r) (hk : 0 < k) (hkr : k ≤ r)
    (hm : n + k ≤ m) (hd : lcmInterval m r ∣ lcmInterval n k)
    (ht : 0 < t) (htall : (r - 1)! * 4 ^ (2 * t * r) < (m + 1) ^ (r / 2))
    (hD : ((r - 1)! * Nat.lcmUpto H) ^ 2 * (2 * r ^ 2) ^ (2 * r) ≤ (m + 1) ^ D) :
    ∃ S T : Finset ℕ, ∃ f g : ℕ → ℕ, Matching m r n k H S f ∧ Matching m r n k H T g ∧
      (∀ x ∈ S, x ∈ T → f x ≠ g x) ∧
      r ≤ #S + (D + 1) / 2 + ((r - 1) / t + 1) ∧
      r ≤ #T + (D + 1) / 2 + ((r - 1) / t + 1) := by
  obtain ⟨A,ha,hc,hcut⟩ := all_cuts hr hk hkr hm hd ht htall hD
  obtain ⟨S,T,f,g,hs,ht',hne,hl,hl'⟩ := pack ha hcut
  exact ⟨S,T,f,g,hs,ht',hne,by omega,by omega⟩

/-- 显式高度条件下两组配对都覆盖所有行。由于等长，也分别覆盖所有列。 -/
theorem two_perfect {m n k H : ℕ} (hk : 2 ≤ k) (hm : n + k ≤ m)
    (hd : lcmInterval m k = lcmInterval n k)
    (ht : (k - 1)! * 4 ^ (2 * k * k) < (m + 1) ^ (k / 2))
    (hbig : ((k - 1)! * Nat.lcmUpto H) ^ 2 * (Nat.lcmUpto k) ^ 3 *
      (2 * k ^ 2) ^ (2 * k) ≤ m) :
    ∃ f g : ℕ → ℕ, Matching m k n k H (Ioc m (m + k)) f ∧
      Matching m k n k H (Ioc m (m + k)) g ∧ ∀ x ∈ Ioc m (m + k), f x ≠ g x := by
  obtain ⟨S,T,f,g,hs,ht',hne,hl,hl'⟩ := pack (m := m) (n := n) (r := k) (k := k)
    (H := H) (D := 0) Subset.rfl (fun S hs T hT ↦ exact_cut hk hm hd ht hbig S hs T hT)
  have hs' : S = Ioc m (m + k) := eq_of_subset_of_card_le hs.1 (by omega)
  have ht'' : T = Ioc m (m + k) := eq_of_subset_of_card_le ht'.1 (by omega)
  subst S T
  exact ⟨f,g,hs,ht',fun x hx ↦ hne x hx hx⟩

end Erdos677.Cuts
