module

public import LeanSmallProblems.Erdos677.QuotaBand

/-!
# 同一个短带上的所有位置组合能否各自实现
-/

@[expose] public section
namespace Erdos677.QuotaMask
open Finset QuotaBand

variable {ι : Type*} {L l X B r : ℕ} {m a : ι → ℕ} {S T : Finset ι}

lemma inside {b x : ℕ} (hb : b < r) (hx : X + b * B ≤ x) (hh : x < X + b * B + B) :
    X ≤ x ∧ x < X + r * B := by
  have := Nat.mul_le_mul_right B hb
  rw [Nat.succ_mul] at this
  omega

lemma apart {b c x y : ℕ} (h : b < c) (hx : x < X + b * B + B) (hy : X + c * B ≤ y) :
    x < y := by
  have := Nat.mul_le_mul_right B h
  rw [Nat.succ_mul] at this
  omega

theorem avoid {F : Finset (Finset ι)} (hv : ∀ S ∈ F, Valid L m S)
    (hl : ∀ S ∈ F, r * B ≤ period L m S) (hr : F.card < r) (l X : ℕ) (a : ι → ℕ) :
    ∃ b < r, ∀ S ∈ F, ¬ attainable L l m a S (X + b * B) B := by
  classical
  by_contra! h
  choose! f hf he using h
  obtain ⟨b,hb,c,hc,hbc,hf'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range r) (t := F) (f := f) (by simpa using hr) (fun i hi => hf i (mem_range.mp hi))
  have h₁ := mem_range.mp hb
  have h₂ := mem_range.mp hc
  obtain ⟨x,hx,hx',hx''⟩ := he b h₁
  obtain ⟨y,hy,hy',hy''⟩ := he c h₂
  rw [← hf'] at hy''
  obtain ⟨u,u'⟩ := inside h₁ hx hx'
  obtain ⟨v,v'⟩ := inside h₂ hy hy'
  have hh := QuotaBand.unique (hv _ (hf b h₁)) hx'' hy'' u u' v v' (hl _ (hf b h₁))
  rcases lt_or_gt_of_ne hbc with h|h
  · exact (apart h hx' hy).ne hh
  exact (apart h hy' hx).ne hh.symm

theorem threshold {F : Finset (Finset ι)} (hv : ∀ S ∈ F, Valid L m S)
    (hl : ∀ S ∈ F, period L m S ≤ B ∨ r * B ≤ period L m S)
    (hr : F.card < r) (l X : ℕ) (a : ι → ℕ) :
    ∃ b < r, ∀ S ∈ F, attainable L l m a S (X + b * B) B ↔ period L m S ≤ B := by
  let G := F.filter fun S => B < period L m S
  have hh : ∀ S ∈ G, r * B ≤ period L m S := by
    intro S hS
    obtain ⟨h1,h2⟩ := mem_filter.mp hS
    exact (hl S h1).resolve_left h2.not_ge
  obtain ⟨b,hb,he⟩ := avoid (F := G) (fun S hS => hv S (mem_filter.mp hS).1) hh
    ((card_filter_le _ _).trans_lt hr) l X a
  refine ⟨b,hb,fun S hS => ⟨fun hu => ?_,fun h => small (hv S hS) a l _ h⟩⟩
  exact le_of_not_gt fun h => he S (mem_filter.mpr ⟨hS,h⟩) hu

theorem glue [DecidableEq ι] (hv : Valid L m S) (hs : S ⊆ T)
    (hb : B ≤ period L m S) (ht : T.Nonempty) :
    attainable L l m a T X B ↔ ∀ i ∈ T, attainable L l m a (insert i S) X B := by
  constructor
  · rintro ⟨x,h1,h2,h3⟩ i hi
    exact ⟨x,h1,h2,restrict h3 (insert_subset hi hs)⟩
  intro h
  obtain ⟨i,hi⟩ := ht
  obtain ⟨x,hx,hx',hx''⟩ := h i hi
  refine ⟨x,hx,hx',hx''.1,fun j hj => ?_⟩
  obtain ⟨y,hy,hy',hy''⟩ := h j hj
  have hxy := QuotaBand.unique hv (restrict hx'' (subset_insert _ _))
    (restrict hy'' (subset_insert _ _)) hx hx' hy hy' hb
  rw [hxy]
  exact hy''.2 j (mem_insert_self _ _)

end Erdos677.QuotaMask
