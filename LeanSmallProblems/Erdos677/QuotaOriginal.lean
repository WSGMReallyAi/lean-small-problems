module

public import LeanSmallProblems.Erdos677.QuotaStrong
public import LeanSmallProblems.Erdos677.Signal

/-!
# 以固定一行和任一附加格检验真实区间
-/

@[expose] public section
namespace Erdos677.QuotaOriginal
open Finset Packets QuotaGap QuotaRow QuotaStrong

def target (k : ℕ) (u : Cell → ℕ) := QuotaBand.period (Nat.lcmUpto k) u (grid k)

def trial (k d l : ℕ) (u : Cell → ℕ) (P : ℕ → Prop) (S : Finset Cell) :=
  ∃ x, P x ∧ prodI (x + d) k ≤ (k - 1).factorial * target k u ∧ check k d l u S x

variable {k d l x : ℕ} {u : Cell → ℕ}

theorem glue (hk : 0 < k) (hp : (grid k : Set Cell).Pairwise fun i j => (u i).Coprime (u j)) :
    ∃ i ∈ Ioc 0 k, ∀ (d l : ℕ) (P : ℕ → Prop),
      trial k d l u P (grid k) ↔ ∀ z ∈ grid k, trial k d l u P (insert z (row k i)) := by
  have hl := Nat.le_of_dvd (Nat.lcmUpto_pos k) (Cross.upto hk le_rfl)
  obtain ⟨i,hi,hb⟩ := largest hk hl u
  have hs := subset hi
  have ha : (row k i : Set Cell).Pairwise fun i j => (u i).Coprime (u j) :=
    fun _ hz _ hw h => hp (hs hz) (hs hw) h
  refine ⟨i,hi,fun d l P => ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,hx',hx''⟩ z hz
    exact ⟨x,hx,hx',restrict hx'' (insert_subset hz hs)⟩
  intro h
  obtain ⟨x,hx,hx',hx''⟩ := h (i,i) (mem_product.mpr ⟨hi,hi⟩)
  refine ⟨x,hx,hx',hx''.1,fun z hz => ?_⟩
  obtain ⟨y,_,hy',hy''⟩ := h z hz
  have h1 := hb _ (small_start hx')
  have h2 := hb _ (small_start hy')
  have he := unique ha (restrict hx'' (subset_insert _ _))
    (restrict hy'' (subset_insert _ _)) (by omega) (by omega)
  rw [he]
  exact hy''.2 z (mem_insert_self _ _)

def cap (k G x : ℕ) := prodI x k < Period.loss x k * (2 * G)

lemma cap_iff {G : ℕ} : cap k G x ↔ lcmInterval x k < 2 * G := by
  rw [cap,← Period.recover]
  exact mul_lt_mul_iff_right₀ (Period.loss_pos x k)

def watch (k d : ℕ) (u : Cell → ℕ) (P : ℕ → Prop) (x : ℕ) :=
  P x ∧ cap k (target k u) x ∧ cap k (target k u) (x + d)

lemma total_dvd (h : check k d l u (grid k) x) :
    target k u ∣ (lcmInterval x k).gcd (lcmInterval (x + d) k) := by
  rw [← Signal.full_mass]
  exact Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ h.2)

theorem exact_target {P : ℕ → Prop} (h : trial k d l u (watch k d u P) (grid k)) :
    ∃ x, P x ∧ Nat.lcmUpto k ∣ x + l ∧ lcmInterval x k = target k u ∧
      lcmInterval (x + d) k = target k u := by
  obtain ⟨x,⟨hp,hx,hy⟩,_,he⟩ := h
  have ha := Nat.dvd_gcd_iff.mp (total_dvd he)
  exact ⟨x,hp,he.1,Nat.eq_of_dvd_of_lt_two_mul (lcmInterval_pos _ _).ne' ha.1 (cap_iff.mp hx),
    Nat.eq_of_dvd_of_lt_two_mul (lcmInterval_pos _ _).ne' ha.2 (cap_iff.mp hy)⟩

lemma witness (hk : 0 < k) {P : ℕ → Prop} (hp : P x) (hl : Nat.lcmUpto k ∣ x + l)
    (he : lcmInterval x k = lcmInterval (x + d) k) :
    trial k d l (packet x (x + d) k) (watch k d (packet x (x + d) k) P) (grid k) := by
  have ht : target k (packet x (x + d) k) = lcmInterval (x + d) k := by
    change Nat.lcmUpto k * Overlap.mass x (x + d) k (grid k) = _
    rw [Signal.full_mass,he,Nat.gcd_self]
  refine ⟨x,⟨hp,?_,?_⟩,?_,hl,fun _ _ => dvd_rfl⟩
  · rw [cap_iff,ht,he]
    have := lcmInterval_pos (x + d) k
    omega
  · rw [cap_iff,ht]
    have := lcmInterval_pos (x + d) k
    omega
  rw [ht,← prod_Ioc_eq_prodI]
  exact prod_le_of_lcmInterval_eq hk rfl

theorem criterion (hk : 0 < k) (d l : ℕ) (P : ℕ → Prop) :
    (∃ x, P x ∧ Nat.lcmUpto k ∣ x + l ∧ lcmInterval x k = lcmInterval (x + d) k) ↔
    ∃ u : Cell → ℕ, ((grid k : Set Cell).Pairwise fun i j => (u i).Coprime (u j)) ∧
      ∀ i ∈ Ioc 0 k, ∀ z ∈ grid k, trial k d l u (watch k d u P) (insert z (row k i)) := by
  constructor
  · rintro ⟨x,hx,hl,he⟩
    have ht := witness hk hx hl he
    refine ⟨packet x (x + d) k,fun _ hz _ hw h => Packets.coprime _ _ le_rfl hz hw h,?_⟩
    obtain ⟨y,hy,hy',hy''⟩ := ht
    exact fun i hi z hz => ⟨y,hy,hy',restrict hy'' (insert_subset hz (subset hi))⟩
  rintro ⟨u,hu,h⟩
  obtain ⟨i,hi,ha⟩ := glue hk hu
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := exact_target ((ha d l _).mpr (h i hi))
  exact ⟨x,hx,h₁,h₂.trans h₃.symm⟩

end Erdos677.QuotaOriginal
