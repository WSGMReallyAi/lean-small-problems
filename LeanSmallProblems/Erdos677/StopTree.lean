module

public import LeanSmallProblems.Erdos677.SpectrumBlock

/-!
# 连续因数段的二阶容斥

固定任意中心 x。对每个上界 d，最小公倍数整除 d 的区间组成一个矩形。
同一棵树使容斥在二阶精确截断，同时适用于所有区间子集和长度。
-/

@[expose] public section
namespace Erdos677.StopTree
open Finset SpectrumBlock

variable {g x a b d e p q : ℕ} {S : Finset ℕ}
abbrev Windows := Finset (ℕ × ℕ)

def left (x d : ℕ) := (Icc 1 x).filter fun a => mass a x ∣ d
def right (g x d : ℕ) := (Icc x g).filter fun b => mass x b ∣ d
def box (g x d : ℕ) := left x d ×ˢ right g x d

lemma mem_box :
    (a,b) ∈ box g x d ↔ 1 ≤ a ∧ a ≤ x ∧ x ≤ b ∧ b ≤ g ∧ mass a b ∣ d := by
  simp only [box,left,right,mem_product,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha,h₁⟩,hl⟩,⟨⟨h₂,hb⟩,hr⟩⟩
    refine ⟨ha,h₁,h₂,hb,all_dvd.mpr fun t ht hu => ?_⟩
    rcases le_total t x with h|h
    · exact all_dvd.mp hl t ht h
    exact all_dvd.mp hr t h hu
  rintro ⟨ha,h₁,h₂,hb,hd⟩
  exact ⟨⟨⟨ha,h₁⟩,(part le_rfl h₂).trans hd⟩,⟨⟨h₂,hb⟩,(part h₁ le_rfl).trans hd⟩⟩

lemma inter (g x d e : ℕ) : box g x d ∩ box g x e = box g x (d.gcd e) := by
  ext ⟨a,b⟩
  simp only [mem_inter,mem_box,Nat.dvd_gcd_iff]
  tauto

lemma left_le (h : #(left x d) ≤ #(left x e)) : left x d ⊆ left x e := by
  by_contra hn
  obtain ⟨i,hi,hie⟩ := not_subset.mp hn
  suffices left x e ⊂ left x d from h.not_gt (card_lt_card this)
  refine ⟨fun j hj => ?_,hn⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hj
  rcases le_total i j with hij|hji
  · exact mem_filter.mpr ⟨h₃,(part hij le_rfl).trans h₂⟩
  exact (hie (mem_filter.mpr ⟨h₁,(part hji le_rfl).trans h₄⟩)).elim

lemma right_le (h : #(right g x d) ≤ #(right g x e)) : right g x d ⊆ right g x e := by
  by_contra hn
  obtain ⟨i,hi,hie⟩ := not_subset.mp hn
  suffices right g x e ⊂ right g x d from h.not_gt (card_lt_card this)
  refine ⟨fun j hj => ?_,hn⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hj
  rcases le_total j i with hji|hij
  · exact mem_filter.mpr ⟨h₃,(part le_rfl hji).trans h₂⟩
  exact (hie (mem_filter.mpr ⟨h₁,(part le_rfl hij).trans h₄⟩)).elim

def tree : Finset ℕ → List (ℕ × ℕ) → Prop
  | S, [] => #S ≤ 1
  | S, (p,q) :: T => p ∈ S ∧ q ∈ S.erase p ∧ tree (S.erase p) T

lemma size {T : List (ℕ × ℕ)} (h : tree S T) : T.length = #S - 1 := by
  induction T generalizing S with
  | nil => simp only [tree] at h; simp [Nat.sub_eq_zero_of_le h]
  | cons z T ih =>
    obtain ⟨p,q⟩ := z
    obtain ⟨hp,hq,ht⟩ := h
    have hh := card_pos.mpr (show (S.erase p).Nonempty from ⟨_,hq⟩)
    rw [List.length_cons,ih ht]
    have := card_erase_add_one hp
    omega

def cover (g x : ℕ) (D : ℕ → ℕ) (W : Windows) (S : Finset ℕ) :=
  S.biUnion fun p => W ∩ box g x (D p)

def count (g x : ℕ) (W : Windows) (d : ℕ) := #(W ∩ box g x d)

def pairs (g x : ℕ) (D : ℕ → ℕ) (W : Windows) (T : List (ℕ × ℕ)) :=
  (T.map fun z => count g x W ((D z.1).gcd (D z.2))).sum

lemma link (D : ℕ → ℕ) (W : Windows) (hq : q ∈ S)
    (hl : ∀ t ∈ S, #(left x (D p)) ≤ #(left x (D t)))
    (hr : ∀ t ∈ S, #(right g x (D t)) ≤ #(right g x (D q))) :
    (W ∩ box g x (D p)) ∩ cover g x D W S = W ∩ box g x ((D p).gcd (D q)) := by
  rw [← inter]
  ext z
  simp only [mem_inter,cover,mem_biUnion]
  constructor
  · rintro ⟨⟨hz,hp⟩,t,ht,_,hu⟩
    exact ⟨hz,hp,mem_product.mpr ⟨left_le (hl _ hq) (mem_product.mp hp).1,
      right_le (hr _ ht) (mem_product.mp hu).2⟩⟩
  rintro ⟨hz,hp,hu⟩
  exact ⟨⟨hz,hp⟩,q,hq,hz,hu⟩

/-- 先确定树，随后任取 W。D 可以是任意一批整数。 -/
theorem telescope (g x : ℕ) (D : ℕ → ℕ) (S : Finset ℕ) :
    ∃ T, tree S T ∧ ∀ W, #(cover g x D W S) + pairs g x D W T =
      ∑ p ∈ S, count g x W (D p) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨p,hp,hl⟩ := S.exists_min_image (fun t => #(left x (D t))) hn
      by_cases h : (S.erase p).Nonempty
      · obtain ⟨q,hq,hr⟩ := (S.erase p).exists_max_image (fun t => #(right g x (D t))) h
        obtain ⟨T,ht,he⟩ := ih _ (erase_ssubset hp)
        refine ⟨(p,q) :: T,⟨hp,hq,ht⟩,fun W => ?_⟩
        have hu : cover g x D W S = (W ∩ box g x (D p)) ∪ cover g x D W (S.erase p) := by
          conv_lhs => rw [← insert_erase hp]
          simp only [cover,biUnion_insert]
        have hc := card_union_add_card_inter (W ∩ box g x (D p)) (cover g x D W (S.erase p))
        rw [← hu,link D W hq (fun t h => hl t (mem_erase.mp h).2) hr] at hc
        have hx : pairs g x D W ((p,q) :: T) =
            count g x W ((D p).gcd (D q)) + pairs g x D W T := by simp [pairs]
        rw [hx,← add_assoc,← sum_erase_add _ _ hp,← he W]
        unfold count
        omega
      have he : S = {p} := by rw [← insert_erase hp,not_nonempty_iff_eq_empty.mp h]; rfl
      subst S
      exact ⟨[],by simp [tree],fun W => by simp [cover,pairs,count]⟩
    rw [not_nonempty_iff_eq_empty.mp hn]
    exact ⟨[],by simp [tree],fun W => by simp [cover,pairs]⟩

/-- 任意其他树给出的二阶修正量都不超过真实修正量。 -/
theorem bound (g x : ℕ) (D : ℕ → ℕ) (W : Windows) {T : List (ℕ × ℕ)} (h : tree S T) :
    #(cover g x D W S) + pairs g x D W T ≤ ∑ p ∈ S, count g x W (D p) := by
  induction T generalizing S with
  | nil =>
    simp only [pairs,List.map_nil,List.sum_nil,add_zero]
    exact card_biUnion_le
  | cons z T ih =>
    obtain ⟨p,q⟩ := z
    obtain ⟨hp,hq,ht⟩ := h
    have hu : cover g x D W S = (W ∩ box g x (D p)) ∪ cover g x D W (S.erase p) := by
      conv_lhs => rw [← insert_erase hp]
      simp only [cover,biUnion_insert]
    have hc := card_union_add_card_inter (W ∩ box g x (D p)) (cover g x D W (S.erase p))
    rw [← hu] at hc
    have hl : W ∩ box g x ((D p).gcd (D q)) ⊆
        (W ∩ box g x (D p)) ∩ cover g x D W (S.erase p) := by
      rw [← inter]
      intro z hz
      obtain ⟨hz,h₁,h₂⟩ := by simpa only [mem_inter] using hz
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨hz,h₁⟩,mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hz,h₂⟩⟩⟩
    have hx : pairs g x D W ((p,q) :: T) =
        count g x W ((D p).gcd (D q)) + pairs g x D W T := by simp [pairs]
    have hh := card_le_card hl
    have hh' := ih ht
    rw [hx,← sum_erase_add _ _ hp]
    unfold count at *
    omega

end Erdos677.StopTree
