import Books.Model
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod

open Finset
namespace Books

variable {V C : Type} [DecidableEq V] [DecidableEq C] {S : Finset V}
  {A : Finset C} {f : V → V → C} {d : ℕ}

/-- Common neighbours in one colour. -/
noncomputable def common (S : Finset V) (f : V → V → C) (a : C) (x y : V) :=
  (nbr S f x a ∩ nbr S f y a).card

private noncomputable def entry (f : V → V → C) (a : C) (x z : V) : ℕ :=
  if z ≠ x ∧ f x z = a then 1 else 0

omit [DecidableEq V] [DecidableEq C] in
private lemma square_swap (S : Finset V) (B D : V → V → ℕ)
    (hb : ∀ x z, B x z = B z x) (hd : ∀ x z, D x z = D z x) :
    ∑ p ∈ S ×ˢ S, (∑ z ∈ S, B p.1 z * D p.2 z)^2 =
    ∑ z ∈ S, ∑ w ∈ S, (∑ x ∈ S, B z x * B w x) * (∑ y ∈ S, D z y * D w y) := by
  calc
    _ = ∑ p ∈ S ×ˢ S, ∑ q ∈ S ×ˢ S,
        (B p.1 q.1 * D p.2 q.1) * (B p.1 q.2 * D p.2 q.2) := by
      apply sum_congr rfl
      intro p _
      rw [sq,sum_product,sum_mul]
      exact sum_congr rfl fun _ _ => mul_sum ..
    _ = _ := by
      rw [sum_comm,sum_product]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro w _
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      change B x z * D y z * (B x w * D y w) = _
      rw [hb x z,hd y z,hb x w,hd y w]
      ring

private lemma entry_sum (h : Balanced S A f d) {a : C} (ha : a ∈ A) {x : V} (hx : x ∈ S) :
    ∑ z ∈ S, entry f a x z = d := by
  have hs : S.filter (fun z => z ≠ x ∧ f x z = a) = nbr S f x a := by
    ext z
    simp [nbr,and_assoc,and_left_comm]
  simp only [entry,← card_filter,hs,h.reg x hx a ha]

private lemma entry_sym (h : Balanced S A f d) (a : C) (x z : V) :
    entry f a x z = entry f a z x := by simp only [entry,ne_comm (a := z) (b := x),h.sym x z]

private lemma common_sum (a : C) (z w : V) :
    ∑ x ∈ S, entry f a z x * entry f a w x = common S f a z w := by
  have he : S.filter (fun x => (x ≠ z ∧ f z x = a) ∧ (x ≠ w ∧ f w x = a)) =
      nbr S f z a ∩ nbr S f w a := by
    ext x
    simp only [nbr,mem_filter,mem_inter,mem_erase]
    tauto
  unfold common
  rw [← he,card_filter]
  apply sum_congr rfl
  intro x _
  unfold entry
  split_ifs <;> first | rfl | tauto

/-- Mixed four-walk bound. No disjointness or spanning hypothesis on the two
regular graphs is needed. -/
theorem squares (h : Balanced S A f d) (hne : S.Nonempty) {a b : C} (ha : a ∈ A) (hb : b ∈ A) :
    d^4 ≤ ∑ z ∈ S, ∑ w ∈ S, common S f a z w * common S f b z w := by
  let r (p : V × V) := ∑ z ∈ S, entry f a p.1 z * entry f b p.2 z
  have ht : ∑ p ∈ S ×ˢ S, r p = S.card * d^2 := by
    unfold r
    rw [sum_comm]
    apply sum_const_nat
    intro z hz
    rw [sum_product]
    calc
      _ = (∑ x ∈ S, entry f a z x) * ∑ y ∈ S, entry f b z y := by
        rw [sum_mul]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        change entry f a x z * entry f b y z = _
        rw [entry_sym h a x z,entry_sym h b y z]
      _ = _ := by rw [entry_sum h ha hz,entry_sum h hb hz,sq]
  have hu := square_swap S (entry f a) (entry f b) (entry_sym h a) (entry_sym h b)
  simp_rw [common_sum] at hu
  rw [← hu]
  have hc := sum_mul_sq_le_sq_mul_sq (S ×ˢ S) (fun _ => (1 : ℕ)) r
  simp only [one_mul,one_pow,sum_const,Nat.nsmul_eq_mul,mul_one,card_product,ht] at hc
  rw [show (S.card*d^2)^2 = (S.card*S.card)*d^4 by ring] at hc
  exact Nat.le_of_mul_le_mul_left hc (Nat.mul_pos (card_pos.mpr hne) (card_pos.mpr hne))

end Books
