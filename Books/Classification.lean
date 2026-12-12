import Books.Forest
import Books.Powers

open Finset
namespace Books
open Ternary

/-- Number forced in the two versions of the problem at q(k+1) colours. -/
noncomputable def limit (b : Bool) (k : ℕ) := if b then q k else q k+1

theorem guarantee {V C : Type} [DecidableEq V] [DecidableEq C] {S : Finset V} {A : Finset C}
    {f : V → V → C} {d k : ℕ} (hk : 1 ≤ k) (b : Bool)
    (h : Balanced S A f d) (hne : S.Nonempty) (hd : 3 ≤ d) (hm : q (k+1) ≤ A.card) :
    Contains b S f (limit b k) := by
  rw [recurrence] at hm
  have hu := unbounded k
  obtain ⟨x,hx⟩ := hne
  cases b with
  | false => exact biclique h hx hd (by omega : 1 ≤ q k) hm
  | true =>
    obtain ⟨y,T,ht,he⟩ := book (s := q k-1) h hx (by omega) (by omega)
    exact ⟨x,y,T,ht,by simp [limit]; omega⟩

/-- The same example excludes every larger size for both shapes. -/
theorem counterexamples (k N : ℕ) :
    ∃ (V : Type) (_inst : DecidableEq V) (S : Finset V)
      (f : V → V → Finset (Space (k+1))) (d : ℕ),
      N ≤ d ∧ N ≤ S.card ∧ S.card = (palette (k+1)).card*d+1 ∧
      Balanced S (palette (k+1)) f d ∧
      ∀ b r, Contains b S f r → r ≤ limit b k := by
  obtain ⟨V,inst,S,f,d,hd,hs,hb,hf⟩ := powers (k+1) N
  have hn : 0 < S.card := by rw [hs]; exact Nat.pow_pos (Nat.pow_pos (by decide))
  obtain ⟨x,hx⟩ := card_pos.mp hn
  have he := size hb hx
  have hl : 1 ≤ (palette (k+1)).card := by rw [palette_size,recurrence]; omega
  have hh := Nat.mul_le_mul_right d hl
  rw [one_mul] at hh
  refine ⟨V,inst,S,f,d,by omega,by omega,he,hb,?_⟩
  rintro b r ⟨u,v,T,ht,rfl⟩
  have hc := hb.colors u ht.1 v ht.2.1 ht.2.2.1
  cases b with
  | false =>
    have hu := block_paths hf hc ht
    rw [palette_size,recurrence] at hu
    change T.card ≤ q k+1
    omega
  | true =>
    have hu := block_bound hf hc ht
    rw [palette_size,recurrence] at hu
    change T.card ≤ q k
    omega

/-- One finite base shows why d = 2 cannot be included in the biclique theorem. -/
theorem degree_two (k : ℕ) :
    (palette (k+1)).card = 3*q k+1 ∧ Balanced univ (palette (k+1)) paint 2 ∧
    ¬Contains false (univ : Finset (Space (k+1))) paint (q k+1) := by
  refine ⟨by rw [palette_size,recurrence],balanced _,?_⟩
  rintro ⟨x,y,T,h,he⟩
  have := base_bound h
  omega

/-- An explicit order threshold, also for palettes larger than the indicated one. -/
theorem positive {k r : ℕ} {b : Bool} {P : Plan}
    (hk : 1 ≤ k) (hp : Valid (r+2) P) (hm : q (k+1) ≤ edges b r P)
    (hr : r ≤ limit b k) :
    ∀ (V C : Type) [DecidableEq V] [DecidableEq C] (S : Finset V) (A : Finset C)
      (f : V → V → C) (d : ℕ), A.card = edges b r P → S.card = A.card*d+1 →
      edges b r P * (max 3 (r+2+P.length)) + 1 ≤ S.card →
      Balanced S A f d → Copy b r P S f := by
  intro V C _ _ S A f d ha hn hl h
  have hm' : q (k+1) ≤ A.card := ha.symm ▸ hm
  have hm1 : 1 ≤ A.card := by rw [recurrence] at hm'; omega
  rw [← ha,hn] at hl
  have hle := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hl) hm1
  have hd := Nat.mul_le_mul_right d hm1
  rw [one_mul] at hd
  obtain ⟨x,y,T,ht,he⟩ := guarantee hk b h (card_pos.mp (by omega)) (by omega) hm'
  exact (core_iff h hp (by omega) (by omega) ha.ge).mpr (take_fan ht (by omega))

/-- Erdős–Tuza Problem 1 for both cores with arbitrary forest additions
at every direction count in dimensions at least two. -/
theorem classification {k r : ℕ} {b : Bool} {P : Plan}
    (hk : 1 ≤ k) (hp : Valid (r+2) P) (hm : edges b r P = q (k+1)) :
    Forces b r P ↔ r ≤ limit b k := by
  constructor
  · rintro ⟨N,hN⟩
    obtain ⟨V,inst,S,f,d,_,hn,he,hb,hl⟩ := counterexamples k N
    obtain ⟨x,y,T,ht,hr,_⟩ := hN V _ S _ f d ((palette_size _).trans hm.symm) he hn hb
    exact hl b r ⟨x,y,T,ht,hr⟩
  · exact fun hr => ⟨_,positive hk hp hm.ge hr⟩

noncomputable def leaves (n : ℕ) : Plan := List.replicate n (some 0)

theorem leaves_ok (n v : ℕ) (hv : 0 < v) :
    Valid v (leaves n) ∧ cost (leaves n) = n := by
  induction n generalizing v with
  | zero => simp [leaves,Valid,cost]
  | succ n ih =>
    obtain ⟨h,h'⟩ := ih (v+1) (by omega)
    rw [show leaves (n+1) = some 0 :: leaves n from List.replicate_succ]
    exact ⟨⟨hv,h⟩,by change 1 + cost (leaves n) = n+1; omega⟩

/-- Move one pendant edge onto the spine, keeping the edge count. -/
theorem switch (k : ℕ) (hk : 2 ≤ k) :
    edges false (q k+1) (leaves (q k-1)) = q (k+1) ∧
    edges true (q k+1) (leaves (q k-2)) = q (k+1) ∧
    Forces false (q k+1) (leaves (q k-1)) ∧ ¬ Forces true (q k+1) (leaves (q k-2)) := by
  have hu := unbounded k
  obtain ⟨hp,hc⟩ := leaves_ok (q k-1) (q k+1+2) (by omega)
  obtain ⟨hp',hc'⟩ := leaves_ok (q k-2) (q k+1+2) (by omega)
  have h1 : edges false (q k+1) (leaves (q k-1)) = q (k+1) := by
    simp [edges,hc,recurrence]; omega
  have h2 : edges true (q k+1) (leaves (q k-2)) = q (k+1) := by
    simp [edges,hc',recurrence]; omega
  refine ⟨h1,h2,(classification (by omega) hp h1).mpr le_rfl,?_⟩
  rw [classification (by omega) hp' h2]
  simp [limit]

/-- A concrete instance of the exchange at thirteen colours. -/
theorem thirteen :
    edges false 5 (leaves 3) = 13 ∧ edges true 5 (leaves 2) = 13 ∧
    Forces false 5 (leaves 3) ∧ ¬Forces true 5 (leaves 2) :=
  switch 2 (by decide)

end Books
