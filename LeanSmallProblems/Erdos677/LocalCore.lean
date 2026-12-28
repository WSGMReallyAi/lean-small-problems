module

public import LeanSmallProblems.Erdos677.LocalFund
public import LeanSmallProblems.Erdos677.EscapePivot

/-!
# 重叠窗口的共同位置与最小读取半径

固定 k。重叠且最小公倍数相等的两段中，不整除基准的项构成同一个集合。
取它的左右极值的中点。集合为空时取最高二幂位置。
-/

@[expose] public section
namespace Erdos677.LocalCore
open Finset LocalRead LocalFund
variable {a b g x y k r : ℕ} {S : Finset ℕ}

def core (a k : ℕ) := (Ioc a (a + k)).filter fun y => ¬y ∣ base k

def mid (S : Finset ℕ) := if h : S.Nonempty then (S.min' h + S.max' h) / 2 else 0

def tag (k g x : ℕ) := ∃ a, lcmInterval a k = g ∧ x ∈ Ioc a (a + k) ∧
  (if (core a k).Nonempty then x = mid (core a k) else EscapePivot.peak g ∣ x)

def unique (k : ℕ) := ∀ a b : ℕ, a + k ≤ b → lcmInterval b k ≠ lcmInterval a k

theorem inside (h : S.Nonempty) (hs : S ⊆ Ioc a (a + k)) :
    mid S ∈ Ioc a (a + k) ∧ S ⊆ near (mid S) (k / 2) := by
  have hl := mem_Ioc.mp (hs (min'_mem S h))
  have hu := mem_Ioc.mp (hs (max'_mem S h))
  rw [mid,dite_eq_left h]
  refine ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
  intro y hy
  have := min'_le S y hy
  have := le_max' S y hy
  rw [near,mem_Icc]
  omega

lemma subset (h : a < b + k) (h' : b < a + k) (he : lcmInterval a k = lcmInterval b k) :
    core a k ⊆ core b k := by
  intro y hy
  obtain ⟨hm,hn⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨?_,hn⟩
  by_contra ht
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
  have hd : y ∣ (Ioc b (b + k)).lcm id := (dvd_lcmInterval hl hu).trans he.dvd
  have hs := apart (l := 2 * k - 1) ht (by
    intro z hz
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hz
    exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩)
  rw [Nat.gcd_eq_left hd] at hs
  exact hn hs

theorem common (h : a < b + k) (h' : b < a + k) (he : lcmInterval a k = lcmInterval b k) :
    core a k = core b k := Subset.antisymm (subset h h' he) (subset h' h he.symm)

theorem service (hk : 0 < k) : serves k (tag k) := by
  intro a
  by_cases h : (core a k).Nonempty
  · have ht := (inside h (filter_subset _ _)).1
    exact ⟨_,ht,a,rfl,ht,by rw [ite_eq_left h]⟩
  obtain ⟨x,_,hx,hy,hd⟩ := EscapePivot.attain (m := a) hk rfl
  exact ⟨x,mem_Ioc.mpr ⟨hx,hy⟩,a,rfl,mem_Ioc.mpr ⟨hx,hy⟩,by rwa [ite_eq_right h]⟩

theorem local_pay (hg : 0 < g) (hr : k / 2 ≤ r) (x : ℕ) :
    reads (pay (tag k)) g x (dataAt k x r) := by
  apply visible hg
  rintro h ⟨a,rfl,_,hx⟩
  apply Finset.lcm_dvd
  intro y hy
  change y ∣ _
  by_cases hd : y ∣ base k
  · exact hd.trans (dvd_lcm (f := id) (mem_insert_self ..))
  have hm : y ∈ core a k := mem_filter.mpr ⟨hy,hd⟩
  have hn : (core a k).Nonempty := ⟨y,hm⟩
  rw [ite_eq_left hn] at hx
  have hv := (inside hn (filter_subset _ _)).2 hm
  rw [← hx,near,mem_Icc] at hv
  apply dvd_lcm (f := id)
  apply mem_insert_of_mem
  rw [near,mem_Icc]
  omega

theorem together (hu : unique k) : single (tag k) := by
  rintro g hg x y ⟨a,ha,hx,ht⟩ ⟨b,hb,hy,hv⟩
  have h : a < b + k := lt_of_not_ge fun h => hu b a h (ha.trans hb.symm)
  have h' : b < a + k := lt_of_not_ge fun h => hu a b h (hb.trans ha.symm)
  rw [common h h' (ha.trans hb.symm)] at ht
  by_cases hn : (core b k).Nonempty
  · rw [ite_eq_left hn] at ht hv
    exact ht.trans hv.symm
  rw [ite_eq_right hn] at ht hv
  obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
  have ha' : EscapePivot.window g x a k := ⟨ha,hx₁,hx₂,ht⟩
  have hb' : EscapePivot.window g y b k := ⟨hb,hy₁,hy₂,hv⟩
  rcases lt_trichotomy x y with he|he|he
  · obtain ⟨z,h₁,h₂,_⟩ := EscapePivot.gap ha' hb' he
    omega
  · exact he
  obtain ⟨z,h₁,h₂,_⟩ := EscapePivot.gap hb' ha' he
  omega

theorem allowance_iff (hk : 0 < k) : bounded (pay (tag k)) ↔ unique k := by
  exact ⟨fun hb _ _ hm => necessary (service hk) hb hm,fun hu => criterion.mpr (together hu)⟩

theorem mandatory {w : Pay} (hb : bounded w) (hc : covers k w) : unique k := by
  intro a b h he
  have hg := lcmInterval_pos a k
  have hs := hb.2 _ hg (Ioc a (a + k) ∪ Ioc b (b + k))
  rw [sum_union (show Disjoint (Ioc a (a + k)) (Ioc b (b + k)) by
    simp only [disjoint_left,mem_Ioc]; omega)] at hs
  have ht := hc _ hg b he.dvd
  rw [he] at ht
  linarith [hc _ hg a dvd_rfl]

theorem sharp (hk : 0 < k) (r : ℕ) :
    (∃ w : Pay, bounded w ∧ covers k w ∧ ∀ g, 0 < g → ∀ x, reads w g x (dataAt k x r)) ↔
      unique k ∧ k / 2 ≤ r := by
  constructor
  · rintro ⟨w,hb,hc,hl⟩
    let a := 2 * k * (base k) ^ 2
    have hh : a < (a + 1) ^ 2 := by nlinarith
    exact ⟨mandatory hb hc,radius hb hc hh (fun x _ => hl _ (lcmInterval_pos _ _) x)⟩
  rintro ⟨hu,hr⟩
  exact ⟨pay (tag k),(allowance_iff hk).mpr hu,supply (service hk),fun _ hg => local_pay hg hr⟩

end Erdos677.LocalCore
