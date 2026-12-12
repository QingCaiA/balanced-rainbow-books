import Books.Model
import Mathlib.Data.Finset.Prod

open Finset
namespace Books

variable {V W C : Type} [DecidableEq V] [DecidableEq W] [DecidableEq C]

/-- For each spine, rainbow pages lie in triples of non-spine colours.
Distinct triples along that spine are disjoint. -/
noncomputable def Blocks (S : Finset V) (A : Finset C) (f : V → V → C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ g : V → Finset C,
    (∀ z ∈ pages S f x y, (g z).card = 3 ∧ g z ⊆ A.erase (f x y) ∧ pair f x y z ⊆ g z) ∧
    ∀ z ∈ pages S f x y, ∀ w ∈ pages S f x y, g z = g w ∨ Disjoint (g z) (g w)

variable {S : Finset V} {A : Finset C} {f : V → V → C} {x y : V} {T : Finset V}
  {d : ℕ}

theorem block_bound (h : Blocks S A f) (hc : f x y ∈ A) (ht : FanAt true S f x y T) :
    3*T.card+1 ≤ A.card := by
  obtain ⟨hx,hy,hne,hs,hp,hb⟩ := ht
  obtain ⟨g,hh,hd⟩ := h x hx y hy hne
  have pg := hb rfl
  have dis : (↑T : Set V).PairwiseDisjoint g := by
    intro z hz w hw hn
    rcases hd z (pg hz) w (pg hw) with heq|hzw
    · obtain ⟨sz,_,hz'⟩ := hh z (pg hz)
      have hw' := (hh w (pg hw)).2.2
      rw [← heq] at hw'
      have le := card_le_card (union_subset hz' hw')
      rw [card_union_of_disjoint (hp z hz w hw hn),pair_size (hs hz),pair_size (hs hw)] at le
      omega
    · exact hzw
  have le := card_le_card (show T.biUnion g ⊆ A.erase (f x y) by
    intro c hmem
    obtain ⟨z,hz,hc'⟩ := mem_biUnion.mp hmem
    exact (hh z (pg hz)).2.1 hc')
  rw [card_biUnion dis,sum_const_nat (fun z hz => (hh z (pg hz)).1),mul_comm] at le
  have := card_erase_add_one hc
  omega

/-- Deleting the unique column, if any, that spends the spine colour. -/
theorem drop_spine (ht : FanAt false S f x y T) :
    ∃ R, FanAt true S f x y R ∧ T.card ≤ R.card + 1 := by
  let D := star T (pair f x y) (f x y)
  have hd : D.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha',h1⟩ := mem_filter.mp ha
    obtain ⟨hb',h2⟩ := mem_filter.mp hb
    by_contra hab
    exact disjoint_left.mp (ht.2.2.2.2.1 a ha' b hb' hab) h1 h2
  obtain ⟨hx,hy,hne,hs,hp,_⟩ := restrict_fan ht (show T \ D ⊆ T from sdiff_subset)
  refine ⟨T \ D,⟨hx,hy,hne,hs,hp,?_⟩,card_le_card_sdiff_add_card.trans (Nat.add_le_add_left hd _)⟩
  intro _ z hz
  exact mem_filter.mpr ⟨hs hz,fun h => (mem_sdiff.mp hz).2
    (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)⟩

theorem block_paths (h : Blocks S A f) (hc : f x y ∈ A) (ht : FanAt false S f x y T) :
    3*T.card ≤ A.card+2 := by
  obtain ⟨R,hr,he⟩ := drop_spine ht
  have := block_bound h hc hr
  omega

noncomputable def lex (f : V → V → C) (g : W → W → C) (a b : V × W) :=
  if a.1 = b.1 then g a.2 b.2 else f a.1 b.1

variable {D : Finset W} {g : W → W → C} {b : ℕ}

theorem lex_balance (hf : Balanced S A f d) (hg : Balanced D A g b) :
    Balanced (S ×ˢ D) A (lex f g) (d*D.card+b) := by
  constructor
  · rintro ⟨x,i⟩ ⟨y,j⟩
    by_cases h : x = y
    · subst y; simp [lex,hg.sym i j]
    · simp [lex,h,Ne.symm h,hf.sym x y]
  · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hn
    obtain ⟨hx',hi⟩ := mem_product.mp hx
    obtain ⟨hy',hj⟩ := mem_product.mp hy
    by_cases h : x = y
    · subst y
      simpa [lex] using hg.colors i hi j hj (fun heq => hn (by rw [heq]))
    · simpa [lex,h] using hf.colors x hx' y hy' h
  · rintro ⟨x,i⟩ hx c hc
    obtain ⟨hx',hi⟩ := mem_product.mp hx
    have eq : nbr (S ×ˢ D) (lex f g) (x,i) c =
        (nbr S f x c ×ˢ D) ∪ ({x} ×ˢ nbr D g i c) := by
      ext ⟨y,j⟩
      by_cases h : x = y
      · subst y; simp [nbr,lex,hx']
      · simp [nbr,lex,h,Ne.symm h,and_assoc,and_left_comm,and_comm]
    have ds : Disjoint (nbr S f x c ×ˢ D) ({x} ×ˢ nbr D g i c) := by
      apply disjoint_left.mpr
      intro p h1 h2
      exact (mem_erase.mp (mem_filter.mp (mem_product.mp h1).1).1).1
        (mem_singleton.mp (mem_product.mp h2).1)
    rw [eq,card_union_of_disjoint ds,card_product,card_product,hf.reg x hx' c hc,
      hg.reg i hi c hc,card_singleton,one_mul]

theorem lex_blocks (hsymm : ∀ u v, f u v = f v u) (hf : Blocks S A f) (hg : Blocks D A g) :
    Blocks (S ×ˢ D) A (lex f g) := by
  rintro ⟨x,i⟩ hx ⟨y,j⟩ hy hn
  obtain ⟨hx',hi⟩ := mem_product.mp hx
  obtain ⟨hy',hj⟩ := mem_product.mp hy
  by_cases h : x = y
  · subst y
    obtain ⟨F,hF,hp⟩ := hg i hi j hj (fun heq => hn (by rw [heq]))
    have aux : ∀ p ∈ pages (S ×ˢ D) (lex f g) (x,i) (x,j),
        p.2 ∈ pages D g i j ∧ pair (lex f g) (x,i) (x,j) p = pair g i j p.2 := by
      rintro ⟨z,l⟩ hz
      obtain ⟨hz',hc⟩ := mem_filter.mp hz
      obtain ⟨h1,hs,h2,h3⟩ := mem_paths.mp hz'
      by_cases hh : x = z
      · subst z
        simp only [ne_eq,Prod.mk.injEq,true_and,lex,if_true,pair] at h1 h2 h3 hc ⊢
        exact ⟨mem_filter.mpr ⟨mem_paths.mpr ⟨h1,(mem_product.mp hs).2,h2,h3⟩,hc⟩,trivial⟩
      · simp [lex,hh] at h3
    refine ⟨fun p => F p.2,?_,fun p h1 q h2 => hp _ (aux p h1).1 _ (aux q h2).1⟩
    intro p h1
    rw [(aux p h1).2]
    simpa only [lex,if_true] using hF _ (aux p h1).1
  · obtain ⟨F,hF,hp⟩ := hf x hx' y hy' h
    have aux : ∀ p ∈ pages (S ×ˢ D) (lex f g) (x,i) (y,j),
        p.1 ∈ pages S f x y ∧ pair (lex f g) (x,i) (y,j) p = pair f x y p.1 := by
      rintro ⟨z,l⟩ hz
      obtain ⟨hz',hc⟩ := mem_filter.mp hz
      obtain ⟨_,hs,_,h3⟩ := mem_paths.mp hz'
      have hxz : x ≠ z := by
        rintro rfl
        simp [pair,lex,h,Ne.symm h,hsymm y x] at hc
      have hyz : y ≠ z := by
        rintro rfl
        simp [pair,lex,h,Ne.symm h] at hc
      simp only [lex,h,hxz,hyz,if_false,pair] at h3 hc ⊢
      exact ⟨mem_filter.mpr ⟨mem_paths.mpr ⟨hxz.symm,(mem_product.mp hs).1,hyz.symm,h3⟩,hc⟩,trivial⟩
    refine ⟨fun p => F p.1,?_,fun p h1 q h2 => hp _ (aux p h1).1 _ (aux q h2).1⟩
    intro p h1
    rw [(aux p h1).2]
    simpa only [lex,h,if_false] using hF _ (aux p h1).1

end Books
