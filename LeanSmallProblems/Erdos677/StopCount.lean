module

public import LeanSmallProblems.Erdos677.StopTree

/-!
# 只计算整除窗口，精确判定两个位置的长度谱是否相交

同一棵树对所有长度都最优。二阶公式将缺口定位到不同位置间的比较，
不假设较小整数的唯一性足以推出这个比较。
-/

@[expose] public section
namespace Erdos677.StopCount
open Finset StopTree SpectrumBlock EscapePivot

variable {g x y w a b z : ℕ}

def drop (g p : ℕ) := g / p

lemma missing (hg : 0 < g) :
    (∃ p ∈ g.primeFactors, z ∣ drop g p) ↔ z ∣ g ∧ z ≠ g := by
  constructor
  · rintro ⟨p,hp,hz⟩
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have ht := Nat.div_dvd_of_dvd hd
    refine ⟨hz.trans ht,fun he => ?_⟩
    subst z
    exact (Nat.div_lt_self hg hp.one_lt).not_ge
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hg hd) hp.pos) hz)
  rintro ⟨⟨t,he⟩,hn⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by
    rintro rfl; simp at he; exact hn he.symm)
  have hpd : p ∣ g := he ▸ dvd_mul_of_dvd_right hd _
  exact ⟨p,hp.mem_primeFactors hpd hg.ne',(Nat.dvd_div_iff_mul_dvd hpd).mpr
    (by rw [he,mul_comm p z]; exact Nat.mul_dvd_mul_left _ hd)⟩

def top (g x : ℕ) (W : Windows) :=
  (W ∩ box g x g).filter fun z => mass z.1 z.2 = g

theorem partition (hg : 0 < g) (x : ℕ) (W : Windows) :
    #(top g x W) + #(cover g x (drop g) W g.primeFactors) = count g x W g := by
  have he : cover g x (drop g) W g.primeFactors =
      (W ∩ box g x g).filter (fun z => ¬mass z.1 z.2 = g) := by
    ext ⟨a,b⟩
    simp only [cover,mem_biUnion,mem_inter,mem_box,mem_filter]
    constructor
    · rintro ⟨p,hp,hw,ha,hl,hr,hb,hd⟩
      obtain ⟨hf,hn⟩ := (missing hg).mp ⟨p,hp,hd⟩
      exact ⟨⟨hw,ha,hl,hr,hb,hf⟩,hn⟩
    rintro ⟨⟨hw,ha,hl,hr,hb,hf⟩,hn⟩
    obtain ⟨p,hp,hd⟩ := (missing hg).mpr ⟨hf,hn⟩
    exact ⟨p,hp,hw,ha,hl,hr,hb,hd⟩
  rw [he,top,count]
  exact card_filter_add_card_filter_not ..

def single (g x : ℕ) (W : Windows) :=
  ∑ p ∈ g.primeFactors, count g x W (drop g p)

def total (g x : ℕ) (W : Windows) (T : List (ℕ × ℕ)) :=
  count g x W g + pairs g x (drop g) W T

theorem identity (hg : 0 < g) (x : ℕ) :
    ∃ T, tree g.primeFactors T ∧ ∀ W,
      #(top g x W) + single g x W = total g x W T := by
  obtain ⟨T,ht,he⟩ := telescope g x (drop g) g.primeFactors
  refine ⟨T,ht,fun W => ?_⟩
  rw [single,← he W,total,← partition hg x W,add_assoc]

theorem upper (hg : 0 < g) (x : ℕ) (W : Windows) {T : List (ℕ × ℕ)}
    (h : tree g.primeFactors T) :
    total g x W T ≤ #(top g x W) + single g x W := by
  rw [total,← partition hg x W,add_assoc]
  exact Nat.add_le_add_left (bound g x (drop g) W h) _

def length (g w : ℕ) := (Icc 1 g ×ˢ Icc 1 g).filter fun z => z.2 + 1 = z.1 + w

lemma occurs (hp : peak g ∣ x) :
    0 < #(top g x (length g w)) ↔ w ∈ spectrum g x := by
  rw [card_pos]
  constructor
  · rintro ⟨⟨a,b⟩,hz⟩
    simp only [top,length,mem_filter,mem_inter,mem_box] at hz
    obtain ⟨⟨⟨_,he⟩,ha,h₁,h₂,_,_⟩,hd⟩ := hz
    refine ⟨a - 1,?_,by omega,by omega,hp⟩
    rwa [← SpectrumBlock.convert,show a - 1 + 1 = a by omega,show a - 1 + w = b by omega]
  rintro ⟨m,hw⟩
  have hb := EscapeSpectrum.bounded hw
  obtain ⟨he,h₁,h₂,_⟩ := hw
  refine ⟨(m+1,m+w),?_⟩
  simp only [top,length,mem_filter,mem_inter,mem_box,mem_product,mem_Icc,
    SpectrumBlock.convert,he,dvd_refl,and_true]
  omega

theorem criterion (hg : 0 < g) (hp : peak g ∣ x) :
    w ∈ spectrum g x ↔ ∃ T, tree g.primeFactors T ∧
      single g x (length g w) < total g x (length g w) T := by
  rw [← occurs hp]
  constructor
  · intro h
    obtain ⟨T,ht,he⟩ := identity hg x
    exact ⟨T,ht,by rw [← he]; exact Nat.lt_add_of_pos_left h⟩
  rintro ⟨T,ht,h⟩
  exact Nat.pos_of_ne_zero (fun he => by
    have hh := h.trans_le (upper hg x _ ht)
    rw [he,zero_add] at hh
    exact (lt_irrefl _ hh))

/-- 此处只需整除计数，完全不用以最小公倍数恰等于 g 作检验。 -/
theorem statement :
    StatementFC ↔ ∀ g x y w, 0 < g → peak g ∣ x → peak g ∣ y → x ≠ y →
    ∀ T U, tree g.primeFactors T → tree g.primeFactors U →
      total g x (length g w) T ≤ single g x (length g w) ∨
      total g y (length g w) U ≤ single g y (length g w) := by
  rw [EscapeSpectrum.statement]
  constructor
  · intro h g x y w hg hx hy hne T U ht hu
    by_contra! hn
    exact hne (h g x y w ((criterion hg hx).mpr ⟨T,ht,hn.1⟩)
      ((criterion hg hy).mpr ⟨U,hu,hn.2⟩))
  intro h g x y w hx hy
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  have hg : 0 < g := hm.1 ▸ lcmInterval_pos m w
  obtain ⟨T,ht,h₁⟩ := (criterion hg hm.2.2.2).mp (show w ∈ spectrum g x from ⟨m,hm⟩)
  obtain ⟨U,hu,h₂⟩ := (criterion hg hn.2.2.2).mp (show w ∈ spectrum g y from ⟨n,hn⟩)
  exact by_contra fun hne => (h g x y w hg hm.2.2.2 hn.2.2.2 hne T U ht hu).elim
    h₁.not_ge h₂.not_ge

end Erdos677.StopCount
