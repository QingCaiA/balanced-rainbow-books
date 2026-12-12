import Books.Forcing

/-! Forest additions in construction order, allowing new components. -/
open Finset
namespace Books

abbrev Plan := List (Option ℕ)

noncomputable def Valid (n : ℕ) (P : Plan) : Prop :=
  P.foldr (fun p next j => p.elim (next (j+1)) (fun i => i < j ∧ next (j+1)))
    (fun _ : ℕ => True) n

noncomputable def cost (P : Plan) : ℕ :=
  P.foldr (fun p c => p.elim c (fun _ => 1+c)) 0

noncomputable def edges (b : Bool) (r : ℕ) (P : Plan) := 2*r + (if b then 1 else 0) + cost P

variable {V C : Type} [DecidableEq V] [DecidableEq C]

/-- The old vertices are numbered in L from zero. A step adds a fresh vertex
with no prescribed edge, or with one edge to an earlier index. -/
noncomputable def Grows (S : Finset V) (f : V → V → C) (L : List V) (D : Finset C) (P : Plan) : Prop :=
  P.foldr (fun p next vertices colors => p.elim
    (∃ z ∈ S, z ∉ vertices ∧ next (vertices ++ [z]) colors)
    (fun i => ∃ h : i < vertices.length, ∃ z ∈ S, z ∉ vertices ∧ f vertices[i] z ∉ colors ∧
      next (vertices ++ [z]) (insert (f vertices[i] z) colors)))
    (fun (_ : List V) (_ : Finset C) => True) L D

noncomputable def used (b : Bool) (f : V → V → C) (x y : V) (T : Finset V) :=
  (if b then {f x y} else ∅) ∪ T.biUnion (pair f x y)

/-- A globally rainbow copy, not requiring inducedness.
The order of the r middle vertices is freely chosen. -/
noncomputable def Copy (b : Bool) (r : ℕ) (P : Plan) (S : Finset V) (f : V → V → C) :=
  ∃ x y T, FanAt b S f x y T ∧ T.card = r ∧
    ∃ L : List V, L.Nodup ∧ L.toFinset = T ∧ Grows S f (x :: y :: L) (used b f x y T) P

/-- The large-order quantifier in Problem 1, with m = e(G). -/
noncomputable def Forces (b : Bool) (r : ℕ) (P : Plan) : Prop :=
  ∃ N : ℕ, ∀ (V C : Type) [DecidableEq V] [DecidableEq C] (S : Finset V) (A : Finset C)
    (f : V → V → C) (d : ℕ), A.card = edges b r P → S.card = A.card*d+1 →
    N ≤ S.card → Balanced S A f d → Copy b r P S f

variable {S : Finset V} {A : Finset C} {f : V → V → C} {d r : ℕ}

omit [DecidableEq V] in
private lemma append_mem {L : List V} (hl : ∀ v ∈ L, v ∈ S) {z : V} (hz : z ∈ S) :
    ∀ v ∈ L ++ [z], v ∈ S := by
  intro v hv
  rcases List.mem_append.mp hv with h|h
  · exact hl v h
  · exact (List.mem_singleton.mp h).symm ▸ hz

theorem grow (h : Balanced S A f d) (hs : d ≤ S.card)
    (P : Plan) (L : List V) (D : Finset C)
    (hl : ∀ v ∈ L, v ∈ S) (hp : Valid L.length P)
    (hd : L.length + P.length ≤ d) (ha : D.card + cost P ≤ A.card) :
    Grows S f L D P := by
  induction P generalizing L D with
  | nil => trivial
  | cons p P ih =>
    have hlen : L.length < d := by rw [List.length_cons] at hd; omega
    have hnext : ∀ z, (L ++ [z]).length + P.length ≤ d := by
      intro z
      simp only [List.length_append,List.length_cons,List.length_nil] at hd ⊢
      omega
    cases p with
    | none =>
      obtain ⟨z,hz,hz'⟩ := exists_mem_not_mem_of_card_lt_card
        (L.toFinset_card_le.trans_lt (hlen.trans_le hs))
      exact ⟨z,hz,fun h' => hz' (List.mem_toFinset.mpr h'),ih _ D (append_mem hl hz)
        (by change Valid (L.length+1) P at hp; simpa using hp) (hnext z) ha⟩
    | some i =>
      change i < L.length ∧ Valid (L.length+1) P at hp
      change D.card + (1+cost P) ≤ A.card at ha
      obtain ⟨hi,hp'⟩ := hp
      have hc : D.card < A.card := by omega
      obtain ⟨c,hc,hc'⟩ := exists_mem_not_mem_of_card_lt_card hc
      have he := h.reg L[i] (hl _ (List.getElem_mem hi)) c hc
      obtain ⟨z,hz,hz'⟩ := exists_mem_not_mem_of_card_lt_card
        (L.toFinset_card_le.trans_lt (hlen.trans_eq he.symm))
      obtain ⟨hzs,hf⟩ := mem_filter.mp hz
      have hv := mem_of_mem_erase hzs
      exact ⟨hi,z,hv,fun h' => hz' (List.mem_toFinset.mpr h'),by rw [hf]; exact hc',
        ih _ _ (append_mem hl hv) (by simpa using hp') (hnext z)
          (by have := card_insert_le (f L[i] z) D; omega)⟩

theorem core_iff (h : Balanced S A f d) {b : Bool} {P : Plan}
    (hp : Valid (r+2) P) (hs : d ≤ S.card)
    (hd : r+2+P.length ≤ d) (ha : edges b r P ≤ A.card) :
    Copy b r P S f ↔ Contains b S f r := by
  constructor
  · rintro ⟨x,y,T,ht,hr,_⟩
    exact ⟨x,y,T,ht,hr⟩
  rintro ⟨x,y,T,ht,hr⟩
  refine ⟨x,y,T,ht,hr,T.toList,T.nodup_toList,T.toList_toFinset,?_⟩
  apply grow h hs
  · intro v hv
    simp only [List.mem_cons,mem_toList] at hv
    rcases hv with rfl|rfl|hv
    · exact ht.1
    · exact ht.2.1
    · exact (mem_paths.mp (ht.2.2.2.1 hv)).2.1
  · simpa [hr] using hp
  · simpa [hr] using hd
  · have hu := card_biUnion_le (s := T) (t := pair f x y)
    rw [sum_const_nat (fun z hz => pair_size (ht.2.2.2.1 hz)),hr,mul_comm] at hu
    have hh : (if b then {f x y} else (∅ : Finset C)).card = (if b then 1 else 0) := by
      cases b <;> simp
    unfold used
    unfold edges at ha
    have := card_union_le (if b then {f x y} else (∅ : Finset C)) (T.biUnion (pair f x y))
    omega

end Books
