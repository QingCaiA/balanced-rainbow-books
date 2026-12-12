import Books.Model

open Finset
namespace Books
variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {S : Finset V} {A : Finset C} {f : V → V → C} {d s : ℕ} {x y : V}

private lemma mean (h : Balanced S A f d) (hx : x ∈ S) (hd : 0 < d)
    (hm : 1 ≤ A.card) :
    (S.erase x).Nonempty ∧
    ∑ y ∈ S.erase x, (paths S f x y).card = ∑ _y ∈ S.erase x, (A.card-1)*d := by
  have hn := size h hx
  have he := card_erase_add_one hx
  have eq : (S.erase x).card = A.card*d := by omega
  constructor
  · rw [← card_pos,eq]
    exact Nat.mul_pos hm hd
  · rw [path_sum h hx,sum_const,Nat.nsmul_eq_mul,eq,Nat.sub_mul,one_mul]

/-- Even after arbitrary losses from a selected two-row array. -/
theorem surviving (h : Balanced S A f d) (hx : x ∈ S) (hy : y ∈ S)
    {T : Finset V} (ht : T ⊆ paths S f x y) :
    ∃ R ⊆ T, Packed R (pair f x y) ∧ T.card ≤ 3*d*R.card := by
  obtain ⟨R,hr,hp,hb,_⟩ := packing T (pair f x y) d
    (fun _ hz => pair_size (ht hz)) (star_le h hx hy ht)
  exact ⟨R,hr,hp,hb⟩

/-- A pole can be prescribed before the second endpoint is selected.
The deletion set may depend on both poles. -/
theorem robust_book (h : Balanced S A f d) (hx : x ∈ S) (hd : 0 < d)
    (hm : 1 ≤ A.card) (budget : Finset V → Prop)
    (hb : ∀ B, budget B → 3*d*s + 2*(d-1) + B.card < (A.card-1)*d) :
    ∃ y ∈ S.erase x, ∀ B, budget B → ∃ T, FanAt true S f x y T ∧
      Disjoint T B ∧ s+1 ≤ T.card := by
  obtain ⟨hn,hs⟩ := mean h hx hd hm
  obtain ⟨y,hy,hmax⟩ := exists_max_image (S.erase x) (fun y => (paths S f x y).card) hn
  have hl : (A.card-1)*d ≤ (paths S f x y).card := by
    by_contra! hlt
    have hh := sum_lt_sum (s := S.erase x) (f := fun v => (paths S f x v).card)
      (g := fun _ => (A.card-1)*d) (fun v hv => (hmax v hv).trans hlt.le) ⟨y,hy,hlt⟩
    exact hh.ne hs
  refine ⟨y,hy,fun B hB => ?_⟩
  obtain ⟨hne,hy'⟩ := mem_erase.mp hy
  let c := f x y
  let D := (nbr S f x c).erase y ∪ (nbr S f y c).erase x
  have hD : D.card ≤ 2*(d-1) := by
    have h1 := card_erase_add_one (show y ∈ nbr S f x c from mem_filter.mpr ⟨hy,rfl⟩)
    have h2 := card_erase_add_one (show x ∈ nbr S f y c from
      mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm,hx⟩,h.sym y x⟩)
    have := deg_le h hx c
    have := deg_le h hy' c
    exact (card_union_le _ _).trans (by omega)
  let R := paths S f x y \ (D ∪ B)
  have hR : R ⊆ paths S f x y := sdiff_subset
  obtain ⟨T,ht,hp,hcap⟩ := surviving h hx hy' hR
  have hkeep : ∀ z ∈ T, z ∉ D ∪ B := fun _ hz => (mem_sdiff.mp (ht hz)).2
  refine ⟨T,⟨hx,hy',hne.symm,ht.trans hR,hp,?_⟩,
    disjoint_left.mpr fun z hz h' => hkeep z hz (mem_union_right _ h'),?_⟩
  · intro _ z hz
    have hz' := hR (ht hz)
    refine mem_filter.mpr ⟨hz',fun hcz => hkeep z hz (mem_union_left _ ?_)⟩
    have hu := star_sub (Subset.refl (paths S f x y)) c (mem_filter.mpr ⟨hz',hcz⟩)
    obtain ⟨hzx,_,hzy,_⟩ := mem_paths.mp hz'
    exact mem_union.mpr ((mem_union.mp hu).imp
      (fun a => mem_erase.mpr ⟨hzy,a⟩) (fun a => mem_erase.mpr ⟨hzx,a⟩))
  · have he : (paths S f x y).card ≤ R.card + (D ∪ B).card := card_le_card_sdiff_add_card
    have := card_union_le D B
    have := hb B hB
    by_contra! hno
    have := Nat.mul_le_mul_left (3*d) (show T.card ≤ s by omega)
    omega

theorem book (h : Balanced S A f d) (hx : x ∈ S) (hd : 0 < d)
    (hm : 3*(s+1) ≤ A.card) :
    ∃ y T, FanAt true S f x y T ∧ T.card = s+1 := by
  have h1 := Nat.mul_le_mul_right d (show 3*s+2 ≤ A.card-1 by omega)
  rw [Nat.add_mul, mul_right_comm 3 s d] at h1
  obtain ⟨y,_,hy⟩ := robust_book (s := s) h hx hd (by omega) (fun B => B = ∅)
    (by rintro B rfl; rw [card_empty]; omega)
  obtain ⟨T,ht,_,hle⟩ := hy ∅ rfl
  obtain ⟨R,hr,he⟩ := exists_subset_card_eq hle
  exact ⟨y,R,restrict_fan ht hr,he⟩


/-- Crossing the local equality barrier forces equality at every pair. -/
private lemma tight (h : Balanced S A f d) (hd : 0 < d)
    (hm : 3*s+1 ≤ A.card) (hn : ¬Contains false S f (s+1))
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    let R := paths S f x y
    let e := pair f x y
    R.card = 3*d*s ∧
    (∀ j ∈ R, ∀ c ∈ e j, (star R e c).card = 2*d) ∧
    (R.Nonempty → ∃ z P, (P : Finset C).card = 2 ∧ (star R e z).card = 2*d ∧
      ∀ j ∈ star R e z, ∃ c ∈ P, e j = {c,z}) := by
  intro R e
  have step : ∀ w ∈ S.erase x, ∀ T ⊆ paths S f x w, Packed T (pair f x w) → T.card ≤ s := by
    intro w hw T ht hp
    by_contra! hlt
    obtain ⟨hne',hw'⟩ := mem_erase.mp hw
    exact hn (take_fan ⟨hx,hw',hne'.symm,ht,hp,by simp⟩ hlt)
  have hu : ∀ w ∈ S.erase x, (paths S f x w).card ≤ 3*d*s := by
    intro w hw
    obtain ⟨T,ht,hp,hc⟩ := surviving h hx (mem_of_mem_erase hw) (Subset.refl (paths S f x w))
    exact hc.trans (Nat.mul_le_mul_left _ (step w hw T ht hp))
  obtain ⟨_,hs⟩ := mean h hx hd (by omega)
  have hle : 3*d*s ≤ (A.card-1)*d := by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have heq := (sum_eq_sum_iff_of_le hu).mp (le_antisymm (sum_le_sum hu)
    (by rw [hs]; exact sum_le_sum (fun _ _ => hle)))
  have hy' := mem_erase.mpr ⟨hne.symm,hy⟩
  have hr : R.card = 3*d*s := heq y hy'
  obtain ⟨T,ht,hp,hb,hq⟩ := packing R e d (fun _ hj => pair_size hj)
    (star_le h hx hy (Subset.refl R))
  exact ⟨hr,hq (le_antisymm hb ((Nat.mul_le_mul_left _ (step y hy' T ht hp)).trans hr.ge))⟩

/-- The non-full spine colour must be isolated in its own auxiliary graph. -/
theorem closure (h : Balanced S A f d) (hd : 0 < d)
    (hm : 3*s+1 ≤ A.card) (hn : ¬Contains false S f (s+1))
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    {z : V} (hz : z ∈ S) (hzx : z ≠ x) (hzy : z ≠ y)
    (hc : f x z = f x y) : f y z = f x y := by
  by_contra hh
  have hz' : z ∈ paths S f x y := mem_paths.mpr ⟨hzx,hz,hzy,by rw [hc]; exact Ne.symm hh⟩
  have eq := (tight h hd hm hn hx hy hne).2.1 z hz' (f x y) (by simp [pair,hc])
  have su := star_sub (Subset.refl (paths S f x y)) (f x y)
  have hl : (star (paths S f x y) (pair f x y) (f x y)).card <
      (nbr S f x (f x y) ∪ nbr S f y (f x y)).card := by
    apply card_lt_card
    refine ⟨su,fun hs => ?_⟩
    have hmem : y ∈ nbr S f x (f x y) := mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm,hy⟩,rfl⟩
    exact (mem_paths.mp (mem_filter.mp (hs (mem_union_left _ hmem))).1).2.2.1 rfl
  have := hl.trans_le (card_union_le _ _)
  have := deg_le h hx (f x y)
  have := deg_le h hy (f x y)
  omega

private lemma unique_rows (h : Balanced S A f d) (hd : 0 < d)
    (hm : 3*s+1 ≤ A.card) (hn : ¬Contains false S f (s+1))
    (hx : x ∈ S) (hy : y ∈ S) {u v : V}
    (hu : u ∈ paths S f x y) (hv : v ∈ paths S f x y)
    (h1 : f x u = f x v) (h2 : f y u = f y v) : u = v := by
  by_contra huv
  obtain ⟨hux,hu',huy,hne⟩ := mem_paths.mp hu
  obtain ⟨hvx,hv',hvy,_⟩ := mem_paths.mp hv
  have a := closure h hd hm hn hx hu' hux.symm hv' hvx (Ne.symm huv) h1.symm
  have b := closure h hd hm hn hy hu' huy.symm hv' hvy (Ne.symm huv) h2.symm
  exact hne (a.symm.trans b)

theorem biclique (h : Balanced S A f d) (hx : x ∈ S) (hd : 3 ≤ d)
    (hs : 1 ≤ s) (hm : 3*s+1 ≤ A.card) : Contains false S f (s+1) := by
  by_contra hn
  have hd' : 0 < d := by omega
  obtain ⟨⟨y,hy⟩,_⟩ := mean h hx hd' (by omega)
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨hr,_,hp⟩ := tight h hd' hm hn hx hy hne.symm
  obtain ⟨z,P,hP,hz,ht⟩ := hp (card_pos.mp (hr.symm ▸ Nat.mul_pos (Nat.mul_pos (by decide) hd') hs))
  let U := star (paths S f x y) (pair f x y) z
  have u : ∀ a ∈ U, a ∈ paths S f x y := fun _ ha => (mem_filter.mp ha).1
  have hu : ∀ a ∈ U, (f x a = z ∧ f y a ∈ P) ∨ (f y a = z ∧ f x a ∈ P) := by
    intro a ha
    obtain ⟨c,hc,he⟩ := ht a ha
    have ha1 : f x a ∈ ({c,z} : Finset C) := he ▸ (by simp [pair] : f x a ∈ pair f x y a)
    have ha2 : f y a ∈ ({c,z} : Finset C) := he ▸ (by simp [pair] : f y a ∈ pair f x y a)
    have hne' := (mem_paths.mp (u a ha)).2.2.2
    simp only [mem_insert,mem_singleton] at ha1 ha2
    rcases ha1 with h1|h1 <;> rcases ha2 with h2|h2
    · exact (hne' (h1.trans h2.symm)).elim
    · exact Or.inr ⟨h2,h1.symm ▸ hc⟩
    · exact Or.inl ⟨h1,h2.symm ▸ hc⟩
    · exact (hne' (h1.trans h2.symm)).elim
  let L := U.filter fun a => f x a = z
  let R := U.filter fun a => f y a = z
  have sub : U ⊆ L ∪ R := by
    intro a ha
    exact mem_union.mpr ((hu a ha).imp (fun h' => mem_filter.mpr ⟨ha,h'.1⟩)
      fun h' => mem_filter.mpr ⟨ha,h'.1⟩)
  have hl : L.card ≤ P.card := by
    apply card_le_card_of_injOn (f y)
    · intro a ha
      obtain ⟨ha',hf⟩ := mem_filter.mp ha
      rcases hu a ha' with hh|hh
      · exact hh.2
      · exact ((mem_paths.mp (u a ha')).2.2.2 (hf.trans hh.1.symm)).elim
    · intro a ha b hb heq
      exact unique_rows h hd' hm hn hx hy (u a (mem_filter.mp ha).1) (u b (mem_filter.mp hb).1)
        ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) heq
  have hr' : R.card ≤ P.card := by
    apply card_le_card_of_injOn (f x)
    · intro a ha
      obtain ⟨ha',hf⟩ := mem_filter.mp ha
      rcases hu a ha' with hh|hh
      · exact ((mem_paths.mp (u a ha')).2.2.2 (hh.1.trans hf.symm)).elim
      · exact hh.2
    · intro a ha b hb heq
      exact unique_rows h hd' hm hn hx hy (u a (mem_filter.mp ha).1) (u b (mem_filter.mp hb).1)
        heq ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  change U.card = 2*d at hz
  omega

end Books
