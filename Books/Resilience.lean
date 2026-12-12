import Books.Squares

open Finset
namespace Books

variable {V C : Type} [DecidableEq V] [DecidableEq C] {S : Finset V}
  {A : Finset C} {f : V → V → C} {d s : ℕ} {x y : V} {a b : C} {R : Finset V}

private lemma active (h : Balanced S A f d) (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ A)
    (hr : R ⊆ paths S f x y) (hm : ∀ t ⊆ R, Packed t (pair f x y) → t.card ≤ s)
    (hc : (star R (pair f x y) a).Nonempty) :
    common S f a x y + R.card ≤ 3*d*s := by
  have le := deficit (e := pair f x y) (fun _ hz => pair_size (hr hz)) (star_le h hx hy hr) hm hc
  have sub := star_sub hr a
  have ds : Disjoint (star R (pair f x y) a) (nbr S f x a ∩ nbr S f y a) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h1,h2⟩ := mem_inter.mp hz'
    exact (mem_paths.mp (hr (mem_filter.mp hz).1)).2.2.2
      ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
  have hi : nbr S f x a ∩ nbr S f y a ⊆ nbr S f x a ∪ nbr S f y a :=
    inter_subset_left.trans subset_union_left
  have hu := card_le_card (union_subset sub hi)
  rw [card_union_of_disjoint ds] at hu
  have hh := card_union_add_card_inter (nbr S f x a) (nbr S f y a)
  rw [h.reg x hx a ha,h.reg y hy a ha] at hh
  rw [show 6*d*s = 2*(3*d*s) by ring] at le
  unfold common
  omega

private lemma silent (h : Balanced S A f d) (hx : x ∈ S)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hs : A.card = 3*s+1)
    (hr : R ⊆ paths S f x y)
    (hc : ¬(star R (pair f x y) a).Nonempty) (hc' : ¬(star R (pair f x y) b).Nonempty) :
    d + R.card ≤ 3*d*s := by
  have ds : Disjoint (nbr S f x a) (nbr S f x b) :=
    disjoint_left.mpr fun _ hu hv => hab ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  have dt : Disjoint (nbr S f x a ∪ nbr S f x b) R := by
    apply disjoint_left.mpr
    intro z hz hz'
    rcases mem_union.mp hz with h1|h1
    · exact hc ⟨z,mem_filter.mpr ⟨hz',mem_insert.mpr (Or.inl (mem_filter.mp h1).2.symm)⟩⟩
    · exact hc' ⟨z,mem_filter.mpr ⟨hz',mem_insert.mpr (Or.inl (mem_filter.mp h1).2.symm)⟩⟩
  have hh := card_le_card (show (nbr S f x a ∪ nbr S f x b) ∪ R ⊆ S.erase x from
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (hr.trans (filter_subset _ _)))
  rw [card_union_of_disjoint dt,card_union_of_disjoint ds,h.reg x hx a ha,h.reg x hx b hb] at hh
  have hn := size h hx
  rw [hs,show (3*s+1)*d = 3*d*s+d by ring] at hn
  have := card_erase_add_one hx
  omega

/-- A pair with two large same-colour overlaps has a quantitative
shortfall in the number of columns it can keep without a large matching. -/
theorem overlap (h : Balanced S A f d) (hx : x ∈ S) (hy : y ∈ S)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hs : A.card = 3*s+1)
    (hr : R ⊆ paths S f x y) (hm : ∀ t ⊆ R, Packed t (pair f x y) → t.card ≤ s) :
    common S f a x y * common S f b x y + d*R.card ≤ d*(3*d*s) := by
  have la : common S f a x y ≤ d :=
    (card_le_card inter_subset_left).trans (h.reg x hx a ha).le
  have lb : common S f b x y ≤ d :=
    (card_le_card inter_subset_left).trans (h.reg x hx b hb).le
  have aux : common S f a x y + R.card ≤ 3*d*s ∨
      common S f b x y + R.card ≤ 3*d*s := by
    by_cases h1 : (star R (pair f x y) a).Nonempty
    · exact Or.inl (active h hx hy ha hr hm h1)
    by_cases h2 : (star R (pair f x y) b).Nonempty
    · exact Or.inr (active h hx hy hb hr hm h2)
    · have := silent h hx ha hb hab hs hr h1 h2
      omega
  rcases aux with h1|h1
  · rw [mul_comm (common S f a x y)]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ lb) _).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h1)
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ la) _).trans
      (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h1)

noncomputable def loss (S : Finset V) (f : V → V → C) (R : V → V → Finset V) (x y : V) :=
  (paths S f x y).card - (R x y).card

theorem row_bound (h : Balanced S A f d) (hx : x ∈ S)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (hs : A.card = 3*s+1)
    (U : V → V → Finset V) (hr : ∀ y ∈ S.erase x, U x y ⊆ paths S f x y)
    (hm : ∀ y ∈ S.erase x, ∀ t ⊆ U x y, Packed t (pair f x y) → t.card ≤ s) :
    ∑ y ∈ S, common S f a x y * common S f b x y ≤
      d*d + d * ∑ y ∈ S.erase x, loss S f U x y := by
  have hh : (∑ y ∈ S.erase x, (common S f a x y * common S f b x y + d*(paths S f x y).card)) ≤
      ∑ y ∈ S.erase x, (d*(3*d*s) + d*loss S f U x y) := by
    apply sum_le_sum
    intro y hy
    have le := overlap h hx (mem_of_mem_erase hy) ha hb hab hs (hr y hy) (hm y hy)
    have h1 : (paths S f x y).card = (U x y).card + loss S f U x y :=
      (Nat.add_sub_of_le (card_le_card (hr y hy))).symm
    rw [h1,Nat.mul_add,← Nat.add_assoc]
    exact Nat.add_le_add_right le _
  have hn := size h hx
  rw [hs,show (3*s+1)*d = 3*d*s+d by ring] at hn
  have he := card_erase_add_one hx
  have hd' : (S.erase x).card - d = 3*d*s := by omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,path_sum h hx,hd',sum_const,
    Nat.nsmul_eq_mul,← mul_sum] at hh
  rw [← sum_erase_add _ _ hx]
  have diag (c : C) (hc : c ∈ A) : common S f c x x = d := by
    rw [common,inter_self,h.reg x hx c hc]
  rw [diag a ha,diag b hb]
  omega

/-- Global deletion tax at the critical value of m. Ordered pole pairs need
not make consistent choices about which middle vertices they retain. -/
theorem removal (h : Balanced S A f d) (hne : S.Nonempty) (hd : 0 < d)
    (hp : 1 ≤ s) (hs : A.card = 3*s+1)
    (U : V → V → Finset V) (hr : ∀ x ∈ S, ∀ y ∈ S.erase x, U x y ⊆ paths S f x y)
    (hm : ∀ x ∈ S, ∀ y ∈ S.erase x, ∀ t ⊆ U x y, Packed t (pair f x y) → t.card ≤ s) :
    d^3 ≤ S.card*d + ∑ x ∈ S, ∑ y ∈ S.erase x, loss S f U x y := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have := card_erase_add_one ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (A.erase a).card by omega)
  obtain ⟨hab,hb'⟩ := mem_erase.mp hb
  have le := (squares h hne ha hb').trans
    (sum_le_sum (fun x hx => row_bound h hx ha hb' hab.symm hs U (hr x hx) (hm x hx)))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,
    show S.card * (d*d) = d * (S.card*d) by ring,← Nat.mul_add,show d^4 = d*d^3 by ring] at le
  exact Nat.le_of_mul_le_mul_left le hd

/-- A single pair works against all deletions of at most h0 middle vertices. -/
theorem robust_pair (h : Balanced S A f d) (hne : S.Nonempty) (hd : 0 < d)
    (hp : 1 ≤ s) (hs : A.card = 3*s+1)
    {h0 : ℕ} (budget : S.card*d + S.card*((S.card-1)*h0) < d^3) :
    ∃ x ∈ S, ∃ y ∈ S.erase x, ∀ B : Finset V, B.card ≤ h0 →
      ∃ T, FanAt false S f x y T ∧ Disjoint T B ∧ T.card = s+1 := by
  classical
  by_contra! hn
  have aux : ∀ x y, ∃ B : Finset V, B.card ≤ h0 ∧
      (x ∈ S → y ∈ S.erase x → ∀ T, FanAt false S f x y T → Disjoint T B → T.card ≠ s+1) := by
    intro x y
    by_cases h1 : x ∈ S ∧ y ∈ S.erase x
    · obtain ⟨B,hb,hno⟩ := hn x h1.1 y h1.2
      exact ⟨B,hb,fun _ _ => hno⟩
    · exact ⟨∅,by simp,fun hx hy => (h1 ⟨hx,hy⟩).elim⟩
  choose D hb hno using aux
  let U := fun x y => paths S f x y \ D x y
  have hu : ∀ x ∈ S, ∀ y ∈ S.erase x, U x y ⊆ paths S f x y :=
    fun _ _ _ _ => sdiff_subset
  have hcap : ∀ x ∈ S, ∀ y ∈ S.erase x, ∀ t ⊆ U x y, Packed t (pair f x y) → t.card ≤ s := by
    intro x hx y hy T ht hpack
    by_contra! hl
    obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (show s+1 ≤ T.card from hl)
    apply hno x y hx hy R _ _ hr
    · exact ⟨hx,mem_of_mem_erase hy,(mem_erase.mp hy).1.symm,hR.trans (ht.trans (hu x hx y hy)),
        fun a ha b hb' => hpack a (hR ha) b (hR hb'),by simp⟩
    · exact disjoint_left.mpr fun _ ha => (mem_sdiff.mp (ht (hR ha))).2
  have le := removal h hne hd hp hs U hu hcap
  have cost : ∑ x ∈ S, ∑ y ∈ S.erase x, loss S f U x y ≤ S.card*((S.card-1)*h0) := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    rw [← card_erase_of_mem hx,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro y _
    exact (Nat.sub_le_iff_le_add'.mpr card_le_card_sdiff_add_card).trans (hb x y)
  omega

/-- E x lists unavailable incidences from pole x. It need not be symmetric. -/
theorem edge_resilience (h : Balanced S A f d) (hne : S.Nonempty) (hd : 0 < d)
    (hp : 1 ≤ s) (hs : A.card = 3*s+1) (E : V → Finset V)
    (budget : S.card*d + 2*S.card*(∑ x ∈ S, (E x).card) < d^3) :
    ∃ x y T, FanAt false S f x y T ∧ T.card = s+1 ∧ Disjoint T (E x ∪ E y) := by
  by_contra hn
  let U := fun x y => paths S f x y \ (E x ∪ E y)
  have hu : ∀ x ∈ S, ∀ y ∈ S.erase x, U x y ⊆ paths S f x y :=
    fun _ _ _ _ => sdiff_subset
  have hcap : ∀ x ∈ S, ∀ y ∈ S.erase x, ∀ t ⊆ U x y, Packed t (pair f x y) → t.card ≤ s := by
    intro x hx y hy T ht hpack
    by_contra! hl
    obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (show s+1 ≤ T.card from hl)
    apply hn
    exact ⟨x,y,R,⟨hx,mem_of_mem_erase hy,(mem_erase.mp hy).1.symm,hR.trans (ht.trans (hu x hx y hy)),
      fun a ha b hb => hpack a (hR ha) b (hR hb),by simp⟩,hr,
      disjoint_left.mpr fun _ ha => (mem_sdiff.mp (ht (hR ha))).2⟩
  have le := removal h hne hd hp hs U hu hcap
  have cost : ∑ x ∈ S, ∑ y ∈ S.erase x, loss S f U x y ≤
      ∑ x ∈ S, ∑ y ∈ S, ((E x).card + (E y).card) := by
    apply sum_le_sum
    intro x _
    apply le_trans _ (sum_le_sum_of_subset (erase_subset x S))
    apply sum_le_sum
    intro y _
    exact (Nat.sub_le_iff_le_add'.mpr card_le_card_sdiff_add_card).trans (card_union_le _ _)
  have eq : ∑ x ∈ S, ∑ y ∈ S, ((E x).card + (E y).card) =
      2*S.card*(∑ x ∈ S, (E x).card) := by
    simp_rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul]
    rw [← mul_sum]
    ring
  rw [eq] at cost
  omega

/-- Arbitrary modification of a small total number of directed incidences. -/
theorem recolor (h : Balanced S A f d) (hne : S.Nonempty) (hd : 0 < d)
    (hp : 1 ≤ s) (hs : A.card = 3*s+1) (g : V → V → C)
    (_sym : ∀ x y, g x y = g y x)
    (budget : S.card*d + 2*S.card*(∑ x ∈ S, ((S.erase x).filter fun y => f x y ≠ g x y).card)
      < d^3) : Contains false S g (s+1) := by
  let E := fun x => (S.erase x).filter fun y => f x y ≠ g x y
  obtain ⟨x,y,T,ht,he,hsafe⟩ := edge_resilience h hne hd hp hs E budget
  obtain ⟨hx,hy,hxy,hr,hpack,_⟩ := ht
  have safe : ∀ z ∈ T, f x z = g x z ∧ f y z = g y z := by
    intro z hz
    obtain ⟨hzx,hz',hzy,_⟩ := mem_paths.mp (hr hz)
    have hh := disjoint_left.mp hsafe hz
    constructor
    · by_contra h1
      exact hh (mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hzx,hz'⟩,h1⟩))
    · by_contra h1
      exact hh (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hzy,hz'⟩,h1⟩))
  have eq : ∀ z ∈ T, pair g x y z = pair f x y z := by
    intro z hz
    rw [pair,pair,(safe z hz).1,(safe z hz).2]
  refine ⟨x,y,T,⟨hx,hy,hxy,?_,?_,by simp⟩,he⟩
  · intro z hz
    rw [mem_paths,← (safe z hz).1,← (safe z hz).2]
    exact mem_paths.mp (hr hz)
  · intro i hi j hj hn
    rw [eq i hi,eq j hj]
    exact hpack i hi j hj hn

end Books
