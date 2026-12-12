import Books.Blocks
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel

open Finset
namespace Books.Ternary

abbrev Space (k : ℕ) := Fin k → Fin 3

variable {k : ℕ} {u v a : Space k}

noncomputable def dir (v : Space k) : Finset (Space k) := {v,-v}
noncomputable def palette (k : ℕ) := ((univ : Finset (Space k)).erase 0).image dir
noncomputable def paint (x y : Space k) := dir (y-x)

lemma twice (u : Space k) : u + u = -u := by
  funext i
  exact (show ∀ x : Fin 3, x+x = -x by decide) (u i)

private lemma selfneg (h : u = -u) : u = 0 := by
  rw [← twice] at h
  exact add_left_cancel (show u + u = u + 0 by rw [← h,add_zero])

private lemma dir_neg (u : Space k) : dir (-u) = dir u := by
  simp only [dir,neg_neg,pair_comm (-u) u]

lemma direction : dir u = dir v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hh : u ∈ dir v := by rw [← h]; simp [dir]
    simpa [dir] using hh
  · rintro (rfl|rfl)
    · rfl
    · exact dir_neg _

private lemma member (h : u ≠ 0) : dir u ∈ palette k :=
  mem_image.mpr ⟨u,mem_erase.mpr ⟨h,mem_univ _⟩,rfl⟩

theorem balanced (k : ℕ) : Balanced univ (palette k) paint 2 := by
  constructor
  · intro x y
    exact direction.mpr (Or.inr (neg_sub x y).symm)
  · intro x _ y _ h
    exact member (sub_ne_zero.mpr h.symm)
  · intro x _ c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    have hn := (mem_erase.mp hu).1
    have eq : nbr univ paint x (dir u) = {u+x,-u+x} := by
      ext y
      simp only [nbr,mem_filter,mem_erase,mem_univ,and_true,paint,direction,sub_eq_iff_eq_add,
        mem_insert,mem_singleton]
      exact and_iff_right_of_imp (by
        rintro (rfl|rfl) <;> simp [hn])
    rw [eq]
    exact card_eq_two.mpr ⟨_,_,fun h => hn (selfneg (add_right_cancel h)),rfl⟩

theorem count (k : ℕ) : (palette k).card * 2 + 1 = 3^k := by
  have h := size (balanced k) (mem_univ 0)
  rw [← h,card_univ,Fintype.card_pi_const,Fintype.card_fin]

private noncomputable def away (a u : Space k) := u ≠ 0 ∧ u ≠ a ∧ u ≠ -a

private lemma shift (h : away a u) : away a (u+a) := by
  refine ⟨fun he => h.2.2 (eq_neg_of_add_eq_zero_left he),?_,?_⟩
  · exact fun he => h.1 (add_right_cancel (he.trans (zero_add a).symm))
  · rw [← twice]
    exact fun he => h.2.1 (add_right_cancel he)

private lemma rot (a u : Space k) : u+a+a = u-a := by
  rw [add_assoc,twice,sub_eq_add_neg]

private lemma third (a u : Space k) : u-a+a = u := sub_add_cancel u a

private lemma separated (ha : a ≠ 0) (h : away a u) : dir u ≠ dir (u+a) := by
  intro hh
  rcases direction.mp hh with h1|h1
  · exact ha (add_left_cancel (h1.symm.trans (add_zero u).symm))
  · have ht : u+u = -a := by
      calc
        u+u = -(u+a)+u := congrArg (fun b => b + u) h1
        _ = -a := by abel
    rw [twice] at ht
    exact h.2.1 (neg_injective ht)

private noncomputable def block (a u : Space k) := ({dir u,dir (u+a),dir (u-a)} : Finset (Finset (Space k)))

private lemma block_add (a u : Space k) : block a (u+a) = block a u := by
  ext
  simp only [block,rot,add_sub_cancel_right,mem_insert,mem_singleton]
  tauto

private lemma block_sub (a u : Space k) : block a (u-a) = block a u := by
  rw [← block_add a (u-a),third]

private lemma block_neg (a u : Space k) : block a (-u) = block a u := by
  ext
  simp only [block,show -u+a = -(u-a) by abel,show -u-a = -(u+a) by abel,
    dir_neg,mem_insert,mem_singleton]
  tauto

private lemma through {c : Finset (Space k)} (h : c ∈ block a u) :
    ∃ b, c = dir b ∧ block a u = block a b := by
  simp only [block,mem_insert,mem_singleton] at h
  rcases h with h|h|h
  · exact ⟨u,h,rfl⟩
  · exact ⟨_,h,(block_add a u).symm⟩
  · exact ⟨_,h,(block_sub a u).symm⟩

private lemma partition (a u v : Space k) :
    block a u = block a v ∨ Disjoint (block a u) (block a v) := by
  by_cases h : Disjoint (block a u) (block a v)
  · exact Or.inr h
  obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp h
  obtain ⟨p,hp,hu⟩ := through hc
  obtain ⟨q,hq,hv⟩ := through hc'
  left
  rw [hu,hv]
  rcases direction.mp (hp.symm.trans hq) with h|h
  · rw [h]
  · rw [h,block_neg]

private lemma block_ok (ha : a ≠ 0) (h : away a u) :
    (block a u).card = 3 ∧ block a u ⊆ (palette k).erase (dir a) := by
  have h' := shift h
  have h'' := shift h'
  rw [rot] at h''
  constructor
  · have hc := separated ha h''
    have hb := separated ha h'
    rw [third] at hc
    rw [rot] at hb
    exact card_eq_three.mpr ⟨_,_,_,separated ha h,hc.symm,hb,rfl⟩
  · have good : ∀ b, away a b → dir b ∈ (palette k).erase (dir a) := by
      intro b hb
      exact mem_erase.mpr ⟨fun he => (direction.mp he).elim hb.2.1 hb.2.2,member hb.1⟩
    exact insert_subset (good _ h) (insert_subset (good _ h') (singleton_subset_iff.mpr (good _ h'')))

theorem blocks (k : ℕ) : Blocks univ (palette k) paint := by
  intro x _ y _ hxy
  refine ⟨fun z => block (y-x) (z-x),?_,fun _ _ _ _ => partition _ _ _⟩
  intro z hz
  obtain ⟨hp,hc⟩ := mem_filter.mp hz
  obtain ⟨hzx,_,_,_⟩ := mem_paths.mp hp
  have hh : dir (z-x) ≠ dir (y-x) := fun he => hc (mem_insert.mpr (Or.inl he.symm))
  have ok : away (y-x) (z-x) := ⟨sub_ne_zero.mpr hzx,
    fun he => hh (direction.mpr (Or.inl he)),fun he => hh (direction.mpr (Or.inr he))⟩
  obtain ⟨h1,h2⟩ := block_ok (sub_ne_zero.mpr hxy.symm) ok
  refine ⟨h1,h2,insert_subset (by simp [paint,block]) (singleton_subset_iff.mpr ?_)⟩
  simp [paint,block,show z-x-(y-x) = z-y by abel]

end Books.Ternary
