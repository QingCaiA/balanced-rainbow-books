import Books.Packing

/-! Complete simple hosts. Diagonal values of f are unused. -/

open Finset
namespace Books

variable {V C : Type} [DecidableEq V] [DecidableEq C]

noncomputable def nbr (S : Finset V) (f : V → V → C) (x : V) (c : C) :=
  (S.erase x).filter fun y => f x y = c

structure Balanced (S : Finset V) (A : Finset C) (f : V → V → C) (d : ℕ) : Prop where
  sym : ∀ x y, f x y = f y x
  colors : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y ∈ A
  reg : ∀ x ∈ S, ∀ c ∈ A, (nbr S f x c).card = d

noncomputable def pair (f : V → V → C) (x y z : V) : Finset C := {f x z, f y z}

noncomputable def paths (S : Finset V) (f : V → V → C) (x y : V) :=
  (S.erase x).filter fun z => z ≠ y ∧ f x z ≠ f y z

noncomputable def pages (S : Finset V) (f : V → V → C) (x y : V) :=
  (paths S f x y).filter fun z => f x y ∉ pair f x y z

/-- With b = true we also require the spine edge, with b = false it is absent. -/
noncomputable def FanAt (b : Bool) (S : Finset V) (f : V → V → C) (x y : V) (T : Finset V) : Prop :=
  x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ T ⊆ paths S f x y ∧ Packed T (pair f x y) ∧
    (b = true → T ⊆ pages S f x y)

noncomputable def Contains (b : Bool) (S : Finset V) (f : V → V → C) (r : ℕ) : Prop :=
  ∃ x y T, FanAt b S f x y T ∧ T.card = r

variable {S : Finset V} {A : Finset C} {f : V → V → C} {d : ℕ} {x y z : V}

theorem mem_paths : z ∈ paths S f x y ↔ z ≠ x ∧ z ∈ S ∧ z ≠ y ∧ f x z ≠ f y z := by
  simp only [paths,mem_filter,mem_erase,and_assoc]

theorem pair_size (h : z ∈ paths S f x y) : (pair f x y z).card = 2 :=
  card_eq_two.mpr ⟨_,_,(mem_paths.mp h).2.2.2,rfl⟩

theorem restrict_fan {b : Bool} {T U : Finset V} (h : FanAt b S f x y T) (hu : U ⊆ T) :
    FanAt b S f x y U := by
  obtain ⟨hx,hy,hne,ht,hp,hb⟩ := h
  exact ⟨hx,hy,hne,hu.trans ht,fun i hi j hj => hp i (hu hi) j (hu hj),
    fun h => hu.trans (hb h)⟩

theorem take_fan {b : Bool} {T : Finset V} {r : ℕ}
    (h : FanAt b S f x y T) (hr : r ≤ T.card) : Contains b S f r := by
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq hr
  exact ⟨x,y,U,restrict_fan h hu,he⟩

theorem size (h : Balanced S A f d) (hx : x ∈ S) : S.card = A.card*d+1 := by
  have hh := card_eq_sum_card_fiberwise (s := S.erase x) (t := A) (f := f x)
    (fun y hy => h.colors x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm)
  change (S.erase x).card = ∑ c ∈ A, (nbr S f x c).card at hh
  rw [sum_const_nat (fun c hc => h.reg x hx c hc)] at hh
  have := card_erase_add_one hx
  omega

theorem deg_le (h : Balanced S A f d) (hx : x ∈ S) (c : C) : (nbr S f x c).card ≤ d := by
  by_cases hc : c ∈ A
  · exact (h.reg x hx c hc).le
  · suffices nbr S f x c = ∅ by simp [this]
    apply eq_empty_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    exact hc (h.colors x hx z (mem_of_mem_erase hz') (mem_erase.mp hz').1.symm)

theorem star_sub {T : Finset V} (ht : T ⊆ paths S f x y) (c : C) :
    star T (pair f x y) c ⊆ nbr S f x c ∪ nbr S f y c := by
  intro z hz
  obtain ⟨hz,hc⟩ := mem_filter.mp hz
  obtain ⟨hx,hs,hy,_⟩ := mem_paths.mp (ht hz)
  simp only [pair,mem_insert,mem_singleton] at hc
  exact mem_union.mpr (hc.imp (fun h => mem_filter.mpr ⟨mem_erase.mpr ⟨hx,hs⟩,h.symm⟩)
    (fun h => mem_filter.mpr ⟨mem_erase.mpr ⟨hy,hs⟩,h.symm⟩))

theorem star_le (h : Balanced S A f d) (hx : x ∈ S) (hy : y ∈ S)
    {T : Finset V} (ht : T ⊆ paths S f x y) (c : C) :
    (star T (pair f x y) c).card ≤ 2*d := by
  have hu := (card_le_card (star_sub ht c)).trans (card_union_le _ _)
  have := deg_le h hx c
  have := deg_le h hy c
  omega

theorem path_sum (h : Balanced S A f d) (hx : x ∈ S) :
    ∑ y ∈ S.erase x, (paths S f x y).card = (S.erase x).card * ((S.erase x).card - d) := by
  simp only [paths,card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro z hz
  rw [← card_filter]
  obtain ⟨hne,hs⟩ := mem_erase.mp hz
  have eq : ((S.erase x).filter fun y => z ≠ y ∧ f x z ≠ f y z) =
      (S.erase z) \ nbr S f z (f z x) := by
    ext y
    simp only [mem_filter,mem_erase,mem_sdiff,nbr,h.sym x z,h.sym y z]
    by_cases hy : y = x
    · subst y; simp
    · by_cases hs' : y ∈ S <;> by_cases hh : y = z <;> by_cases hc : f z y = f z x <;>
        simp [hy,hs',hh,hc,Ne.symm,eq_comm (a := z),eq_comm (a := f z x)]
  rw [eq,card_sdiff (show nbr S f z (f z x) ⊆ S.erase z from filter_subset _ _),h.reg z hs _ (h.colors z hs x hx hne)]
  have h1 := card_erase_add_one hx
  have h2 := card_erase_add_one hs
  omega

end Books
