import Books.Directions

open Finset
namespace Books.Ternary

/-- The number of directions in dimension k. -/
noncomputable def q (k : ℕ) := (3^k-1)/2

theorem palette_size (k : ℕ) : (palette k).card = q k := by
  have := count k
  unfold q
  omega

theorem recurrence (k : ℕ) : q (k+1) = 3*q k+1 := by
  have h := count k
  have h' := count (k+1)
  rw [pow_succ] at h'
  rw [palette_size] at h h'
  omega

theorem unbounded (k : ℕ) : k ≤ q k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [recurrence]; omega

private lemma third_unique {k : ℕ} {x y z : Space k} (hyz : z ≠ y)
    (hc : paint x y = paint x z) : paint x z = paint y z := by
  rcases direction.mp hc with h|h
  · exact (hyz ((sub_left_inj.mp h.symm))).elim
  · have h1 : z - x = -(y-x) := neg_injective (by rw [neg_neg,h])
    have h2 : z - y = y-x := by
      calc
        z - y = (z-x) - (y-x) := by abel
        _ = -((y-x)+(y-x)) := by rw [h1]; abel
        _ = y-x := by rw [twice,neg_neg]
    exact direction.mpr (Or.inr (by rw [h2,h1]))

/-- No two-leg rainbow path in the base uses the spine colour. -/
theorem base_bound {k : ℕ} {x y : Space (k+1)} {T : Finset (Space (k+1))}
    (h : FanAt false univ paint x y T) : T.card ≤ q k := by
  have hb := balanced (k+1)
  have ht : FanAt true univ paint x y T := by
    refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_⟩
    intro _ z hz
    have hp := h.2.2.2.1 hz
    obtain ⟨hzx,_,hzy,hne⟩ := mem_paths.mp hp
    refine mem_filter.mpr ⟨hp,fun hc => ?_⟩
    simp only [pair,mem_insert,mem_singleton] at hc
    rcases hc with he|he
    · exact hne (third_unique hzy he)
    · exact hne (third_unique hzx ((hb.sym y x).trans he)).symm
  have hh := block_bound (blocks _) (hb.colors x h.1 y h.2.1 h.2.2.1) ht
  rw [palette_size,recurrence] at hh
  omega

/-- Iterated lexicographic products. Only the vertex type changes. -/
theorem powers (k n : ℕ) :
    ∃ (V : Type) (_inst : DecidableEq V) (S : Finset V) (f : V → V → Finset (Space k)) (d : ℕ),
      n+1 ≤ d ∧ S.card = (3^k)^(n+1) ∧ Balanced S (palette k) f d ∧ Blocks S (palette k) f := by
  induction n with
  | zero =>
    exact ⟨Space k,inferInstance,univ,paint,2,by decide,
      by rw [card_univ,Fintype.card_pi_const,Fintype.card_fin,pow_one],balanced k,blocks k⟩
  | succ n ih =>
    obtain ⟨V,inst,S,f,d,hd,hs,hb,hf⟩ := ih
    refine ⟨Space k × V,inferInstance,univ ×ˢ S,lex paint f,2*S.card+d,?_,?_,
      lex_balance (balanced k) hb,lex_blocks (balanced k).sym (blocks k) hf⟩
    · have : 0 < S.card := by rw [hs]; exact Nat.pow_pos (Nat.pow_pos (by decide))
      omega
    · rw [card_product,hs,card_univ,Fintype.card_pi_const,Fintype.card_fin,pow_succ (3^k) (n+1),
        mul_comm]

end Books.Ternary
