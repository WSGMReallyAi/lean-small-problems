module

public import LeanSmallProblems.Erdos677.LinearBounds
public import LeanSmallProblems.Erdos677.ScaleRigidity
public import LeanSmallProblems.Erdos677.CrossPeriod
public import LeanSmallProblems.Erdos677.WindowTerminal

/-!
# 全部合法近似的共同适用性

固定一个点，仅保留原始中心幂界和二次修正幂界。这些不含模数和高度带的
条件就足以使同一位置通过每组覆盖它的合法近似。推论对任意非空指标族成立。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period

variable {m n k a b q N u v r s : ℕ}

def envelope (m n k : ℕ) : Prop :=
  powers m n k m n ∧ AdjustedBounds m n k (coef n m k ^ 2) (coef m n k ^ 2)

theorem envelope_of_eq (hk : 0 < k) (hm : n + k ≤ m) (he : lcmInterval m k = lcmInterval n k) :
    envelope m n k :=
  ⟨collision_bounds hk hm he, adjusted_of_ratio hk (by omega) ((exact_ratio _ _ _).mp he)⟩

theorem envelope_four (hk : 0 < k) (h : envelope m n k) : center m k ≤ 4 * center n k :=
  upper_four hk (pow_pos (coef_pos _ _ _) 2) h.1.1 h.1.2

/-- 即使没有碰撞，只要两个幂界都通过，变换模数、带或合法近似仍会返回该点。 -/
theorem universal_probe (hk : 2 ≤ k) (hp : probes a b k q N u v r s)
    (hf : frame a b k q N m n) (h : envelope m n k) : candidate a b k q N u v r s m n := by
  have h₀ : 0 < k := by omega
  have hx := envelope_four h₀ h
  have hq := hp.2.1
  obtain ⟨hA,hB⟩ := common_coef hp.1 hf.2.1 hf.2.2.1
  refine ⟨hf,by simpa only [powers,hA,hB] using! h.1,?_⟩
  obtain ⟨hm,hmq,hnq,hl,hu⟩ := hf
  split
  · rename_i hN
    have h₁ : 8 * k ≤ q := by nlinarith
    have h₂ : center n k ≤ 2 * k := hu.trans (by simpa using Nat.mul_le_mul_left (2*k) hN)
    unfold center at h₂ hx
    exact ⟨(Nat.mod_eq_of_lt (by omega : m < q)).symm.trans hmq,
      (Nat.mod_eq_of_lt (by omega : n < q)).symm.trans hnq⟩
  · rename_i hN
    have ht : 2 * (k-1) ≤ center n k := by
      have := Nat.mul_le_mul_left k (show 2 ≤ N by omega)
      omega
    have hu' : approx k (coef n m k) (coef m n k) N u v := by rw [hA,hB]; exact hp.2.2.1
    have hr : approx k (coef n m k ^ 2) (coef m n k ^ 2) (16 * N ^ 2) r s := by
      rw [hA,hB]; exact hp.2.2.2
    have ha := coef_pos n m k
    obtain ⟨l₁,l₂⟩ := band_of_powers h₀ ha h.1.1 h.1.2 hu' (by unfold center; omega) hl hu
    obtain ⟨c₁,c₂⟩ := band_of_adjusted hk (pow_pos ha 2) hx h.2.1 h.2.2 ht hl hu hr
    obtain ⟨e₁,e₂,e₃⟩ := lock_of_band l₁ l₂ hmq hnq (by nlinarith)
    obtain ⟨j₁,j₂,j₃⟩ := square_lock hk hq hmq hnq c₁ c₂
    refine ⟨⟨e₁,e₂,j₁,j₂,conic_pos hk hm hr.1 j₁ j₃⟩,?_,conic_eq j₃⟩
    unfold intercept
    zify at e₃
    linarith only [e₃]

/-- 对候选附加已知必要的二次修正界。 -/
def refined (a b k q N u v r s m n : ℕ) : Prop :=
  candidate a b k q N u v r s m n ∧ AdjustedBounds m n k (coef n m k ^ 2) (coef m n k ^ 2)

theorem refined_iff (hk : 2 ≤ k) (hp : probes a b k q N u v r s) :
    refined a b k q N u v r s m n ↔ frame a b k q N m n ∧ envelope m n k := by
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨h.1,powers_actual hp.1 h.1 h.2.1,h'⟩
  · exact fun ⟨hf,h⟩ ↦ ⟨universal_probe hk hp hf h,h.2⟩

structure Observation (k : ℕ) where
  a : ℕ
  b : ℕ
  q : ℕ
  N : ℕ
  u : ℕ
  v : ℕ
  r : ℕ
  s : ℕ
  valid : probes a b k q N u v r s

def Observation.covers (p : Observation k) (m n : ℕ) := frame p.a p.b k p.q p.N m n

def Observation.accepts (p : Observation k) (m n : ℕ) :=
  refined p.a p.b k p.q p.N p.u p.v p.r p.s m n

theorem Observation.accepts_iff (p : Observation k) (hk : 2 ≤ k) :
    p.accepts m n ↔ p.covers m n ∧ envelope m n k := refined_iff hk p.valid

theorem Observation.unique (p : Observation k) (hk : 2 ≤ k) {m' n' : ℕ}
    (h : p.accepts m n) (h' : p.accepts m' n') : m = m' ∧ n = n' := by
  have hq := p.valid.2.1
  exact candidate_unique hk (by have := Nat.pow_le_pow_left (Nat.sub_le k 1) 2; omega)
    h.1 h'.1

theorem Observation.family_iff {ι : Type*} [Nonempty ι] (p : ι → Observation k)
    (hk : 2 ≤ k) :
    (∀ i, (p i).accepts m n) ↔ (∀ i, (p i).covers m n) ∧ envelope m n k := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  simp_rw [Observation.accepts_iff _ hk]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1,(h i₀).2⟩,fun ⟨h,h'⟩ i ↦ ⟨h i,h'⟩⟩

/-- 任意附加检验可以在同一个已知候选上同时做，指标族无需有限。 -/
theorem Observation.joint_iff {ι : Type*} (p : ι → Observation k) (i₀ : ι)
    (hk : 2 ≤ k) (h : (p i₀).accepts m n) (W : ι → ℕ → ℕ → Prop) :
    (∃ x y, ∀ i, (p i).accepts x y ∧ W i x y) ↔
      ∀ i, (p i).covers m n ∧ W i m n := by
  constructor
  · rintro ⟨x,y,hxy⟩
    obtain ⟨rfl,rfl⟩ := (p i₀).unique hk h (hxy i₀).1
    exact fun i ↦ ⟨(((p i).accepts_iff hk).mp (hxy i).1).1,(hxy i).2⟩
  · intro hw
    have he := (((p i₀).accepts_iff hk).mp h).2
    exact ⟨_,_,fun i ↦ ⟨((p i).accepts_iff hk).mpr ⟨(hw i).1,he⟩,(hw i).2⟩⟩

end Erdos677.RatioGap
