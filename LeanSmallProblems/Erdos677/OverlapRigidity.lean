module

public import LeanSmallProblems.Erdos677.UniversalProbe

/-!
# 相交高度带中不同模数的候选唯一性

只需两个实高度带相交、两对代表元在公共模数下相容。候选各在自己的带内，
无须预先假定有一个整数点落在两者交集中。斜率相同但高度不同的两点
一方面有绝对高度上界，另一方面必须相隔至少一个公共模数。
-/

@[expose] public section
namespace Erdos677.RatioGap
open Period Finset

variable {k m n m' n' g : ℕ}

private lemma period_growth (hk : 2 ≤ k) (hg : 0 < g) (hp : Nat.lcmUpto (k - 1) ∣ g) :
    4 * (k - 1) ^ 2 < 3 * (2 * g + k + 1) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + r - 1 = r + 1 by omega] at hp ⊢
  have hr : r * (r + 1) ≤ g := by
    by_cases h : r = 0
    · simp [h]
    have hc : r.Coprime (r+1) := Nat.coprime_self_add_right.mpr (by simp)
    apply Nat.le_of_dvd hg
    exact (hc.mul_dvd_of_dvd_of_dvd (Cross.upto (Nat.pos_of_ne_zero h) (Nat.le_succ r))
      (Cross.upto (Nat.succ_pos r) le_rfl)).trans hp
  nlinarith only [hr,Nat.zero_le r,Nat.zero_le (r ^ 2)]

theorem same_slope (hk : 2 ≤ k) (hg : 0 < g)
    (hp : Nat.lcmUpto (k - 1) ∣ g) (hm : n + k ≤ m) (hm' : n' + k ≤ m')
    (hx : m ≡ m' [MOD g]) (hy : n ≡ n' [MOD g])
    (h : envelope m n k) (h' : envelope m' n' k)
    (he : center m' k * center n k = center m k * center n' k) :
    m = m' ∧ n = n' := by
  have hgap := period_growth hk hg hp
  obtain ⟨ha,hb⟩ := common_coef hp hx hy
  have ht : AdjustedBounds m' n' k (coef n m k ^ 2) (coef m n k ^ 2) := by
    rw [ha,hb]
    exact h'.2
  have h₀ : 0 < k := by omega
  have hA := pow_pos (coef_pos n m k) 2
  have hn : n = n' := by
    rcases lt_trichotomy n n' with hl|hl|hl
    · have hs := scale_height hk hm hl (envelope_four h₀ h) hA h.2 ht he
      have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hy)
      unfold center at hs
      omega
    · exact hl
    · have hs := scale_height hk hm' hl (envelope_four h₀ h') hA ht h.2 he.symm
      have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) ((Nat.modEq_iff_dvd' hl.le).mp hy.symm)
      unfold center at hs
      omega
  subst n'
  have hX := Nat.eq_of_mul_eq_mul_right (show 0 < center n k by unfold center; omega) he
  unfold center at hX
  exact ⟨by omega,rfl⟩

/-- 两个候选分别通过各自观测时，两个位置必相同。 -/
theorem Observation.overlap_unique (p p' : Observation k) (hk : 2 ≤ k)
    (hg : 8 * (k - 1) ^ 2 ≤ p.q.gcd p'.q)
    (ha : p.a ≡ p'.a [MOD p.q.gcd p'.q]) (hb : p.b ≡ p'.b [MOD p.q.gcd p'.q])
    (hN : p.N ≤ 2 * p'.N) (hN' : p'.N ≤ 2 * p.N)
    (h : p.accepts m n) (h' : p'.accepts m' n') : m = m' ∧ n = n' := by
  obtain ⟨hf,hw⟩ := (p.accepts_iff hk).mp h
  obtain ⟨hf',hw'⟩ := (p'.accepts_iff hk).mp h'
  have he := overlap_slope (by omega) hg p.valid.1 p'.valid.1 ha hb hf hf'
    h.1.2.1 h'.1.2.1 hN hN'
  exact same_slope hk (by have := pow_pos (by omega : 0 < k - 1) 2; omega)
    (Nat.dvd_gcd p.valid.1 p'.valid.1) hf.1 hf'.1
    (compare_classes hf.2.1 hf'.2.1 ha) (compare_classes hf.2.2.1 hf'.2.2.1 hb) hw hw' he

theorem Observation.overlap_unique_large (p p' : Observation k) (hk : 11 ≤ k)
    (ha : p.a ≡ p'.a [MOD p.q.gcd p'.q]) (hb : p.b ≡ p'.b [MOD p.q.gcd p'.q])
    (hN : p.N ≤ 2 * p'.N) (hN' : p'.N ≤ 2 * p.N)
    (h : p.accepts m n) (h' : p'.accepts m' n') : m = m' ∧ n = n' := by
  have hq : 0 < p.q := by have := p.valid.2.1; nlinarith
  exact p.overlap_unique p' (by omega) (common_modulus hk p.valid.1 p'.valid.1 hq)
    ha hb hN hN' h h'

/-- 只检查观测数据的相容条件，不要求交集中已知存在整数点。 -/
def Observation.link (p p' : Observation k) : Prop :=
  8 * (k - 1) ^ 2 ≤ p.q.gcd p'.q ∧
  p.a ≡ p'.a [MOD p.q.gcd p'.q] ∧ p.b ≡ p'.b [MOD p.q.gcd p'.q] ∧
  p.N ≤ 2 * p'.N ∧ p'.N ≤ 2 * p.N

variable {p p' : Observation k}

/-- 已有一组候选时，另一带有候选恰好等价于其覆盖当前点。 -/
theorem Observation.overlap_iff (hk : 2 ≤ k) (hl : p.link p') (h : p.accepts m n)
    (W : ℕ → ℕ → Prop) :
    (∃ x y, p'.accepts x y ∧ W x y) ↔ p'.covers m n ∧ W m n := by
  obtain ⟨hg,ha,hb,hN,hN'⟩ := hl
  constructor
  · rintro ⟨x,y,h',hw⟩
    obtain ⟨rfl,rfl⟩ := p.overlap_unique p' hk hg ha hb hN hN' h h'
    exact ⟨((p'.accepts_iff hk).mp h').1,hw⟩
  · rintro ⟨hf,hw⟩
    exact ⟨m,n,(p'.accepts_iff hk).mpr ⟨hf,((p.accepts_iff hk).mp h).2⟩,hw⟩

theorem Observation.overlap_collision (hk : 2 ≤ k) (hl : p.link p') (h : p.accepts m n) :
    (∃ x y, p'.covers x y ∧ lcmInterval x k = lcmInterval y k) ↔
      p'.covers m n ∧ lcmInterval m k = lcmInterval n k := by
  constructor
  · rintro ⟨x,y,hf,he⟩
    exact (Observation.overlap_iff hk hl h (fun x y ↦ lcmInterval x k = lcmInterval y k)).mp
      ⟨x,y,(p'.accepts_iff hk).mpr ⟨hf,envelope_of_eq (by omega) hf.1 he⟩,he⟩
  · exact fun ⟨hf,he⟩ ↦ ⟨m,n,hf,he⟩

/-- 一带候选不在另一带的区域内，或该点某个窗口失败，都排除另一带内的全部碰撞。 -/
theorem Observation.overlap_reject (hk : 2 ≤ k) (hl : p.link p') (h : p.accepts m n)
    (hbad : ¬ p'.covers m n ∨ ∃ S ⊆ Ioc 0 (k / 2), S.Nonempty ∧
      ∃ j, ¬ WindowTerminal.checks m n k S j)
    (hf : p'.covers m' n') :
    0 < Nat.dist (Alignment.Sieve.gap m' n' k) (Alignment.Sieve.gap n' m' k) := by
  apply Nat.pos_of_ne_zero
  rw [ne_eq,HeightProbe.dist_zero_iff]
  intro he
  obtain ⟨hf',he'⟩ := (Observation.overlap_collision hk hl h).mp ⟨m',n',hf,he⟩
  rcases hbad with hbad | ⟨S,hs,hne,j,hbad⟩
  · exact hbad hf'
  · have := hf'.1
    exact hbad (WindowTerminal.checks_of_eq (by omega) he' hs hne j)

/-- 任意连通观测族。若每个观测各自有候选且通过自己的附加条件，则同一组起点
同时通过全部观测和附加条件。中间每个观测有候选的假设不可省略。 -/
theorem Observation.connected_iff {ι : Type*} (P : ι → Observation k) (i₀ : ι)
    (hk : 2 ≤ k) (hc : ∀ i, Relation.ReflTransGen (fun i j ↦ (P i).link (P j)) i₀ i)
    (W : ι → ℕ → ℕ → Prop) :
    (∀ i, ∃ x y, (P i).accepts x y ∧ W i x y) ↔
      ∃ x y, ∀ i, (P i).accepts x y ∧ W i x y := by
  constructor
  · intro h
    obtain ⟨x,y,h₀⟩ := h i₀
    refine ⟨x,y,fun i ↦ ?_⟩
    induction hc i with
    | refl => exact h₀
    | @tail i j _ hl ih =>
      have hf := (Observation.overlap_iff hk hl ih.1 (W j)).mp (h j)
      exact ⟨((P j).accepts_iff hk).mpr ⟨hf.1,(((P i).accepts_iff hk).mp ih.1).2⟩,hf.2⟩
  · rintro ⟨x,y,h⟩ i
    exact ⟨x,y,h i⟩

/-- 连通链两端的实高度带不相交时，整条链中至少一处连候选都不存在。
这只否定各处均有候选，不否定链中某一处单独存在碰撞。 -/
theorem Observation.connected_empty {ι : Type*} (P : ι → Observation k) (i₀ : ι)
    (hk : 2 ≤ k) (hc : ∀ i, Relation.ReflTransGen (fun i j ↦ (P i).link (P j)) i₀ i)
    {i j : ι} (hN : 2 * (P i).N < (P j).N) :
    ∃ t, ∀ x y, ¬ (P t).accepts x y := by
  by_contra! h
  have hall : ∀ t, ∃ x y, (P t).accepts x y ∧ True := by
    intro t
    obtain ⟨x,y,ht⟩ := h t
    exact ⟨x,y,ht,trivial⟩
  obtain ⟨x,y,hxy⟩ := (Observation.connected_iff P i₀ hk hc (fun _ _ _ ↦ True)).mp hall
  have hi := (((P i).accepts_iff hk).mp (hxy i).1).1.2.2.2.2
  have hj := (((P j).accepts_iff hk).mp (hxy j).1).1.2.2.2.1
  linarith only [hi,hj,Nat.mul_lt_mul_of_pos_left hN (by omega : 0 < k)]

end Erdos677.RatioGap
