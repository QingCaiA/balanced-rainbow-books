import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset
namespace Books

variable {I C : Type} [DecidableEq I] [DecidableEq C]

noncomputable def Packed (t : Finset I) (e : I → Finset C) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Disjoint (e i) (e j)

noncomputable def star (s : Finset I) (e : I → Finset C) (x : C) : Finset I :=
  s.filter fun j => x ∈ e j

private noncomputable def out (s : Finset I) (e : I → Finset C) (U : Finset C) (x : C) : Finset I :=
  s.filter fun j => x ∈ e j ∧ ¬e j ⊆ U

variable {s t : Finset I} {e : I → Finset C} {d : ℕ}

omit [DecidableEq C] in
private lemma extend {i : I} (hp : Packed t e) (hi : ∀ j ∈ t, Disjoint (e i) (e j)) :
    Packed (insert i t) e := by
  intro j hj k hk h
  rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
  · exact (h rfl).elim
  · exact hi k hk'
  · exact (hi j hj').symm
  · exact hp j hj' k hk' h

private lemma cover (hm : ∀ r ⊆ s, Packed r e → r.card ≤ t.card)
    (ht : t ⊆ s) (hp : Packed t e) (he : ∀ i ∈ s, (e i).card = 2) :
    ∀ j ∈ s, ∃ x ∈ e j, x ∈ t.biUnion e := by
  intro j hj
  by_contra hn
  have hd : ∀ i ∈ t, Disjoint (e j) (e i) :=
    fun i hi => disjoint_left.mpr fun x hx hy =>
      hn ⟨x, hx, mem_biUnion.mpr ⟨i, hi, hy⟩⟩
  have hnot : j ∉ t := by
    intro h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e j).card by rw [he j hj]; decide)
    exact disjoint_left.mp (hd j h) hx hx
  have h := hm _ (insert_subset hj ht) (extend hp hd)
  rw [card_insert_of_not_mem hnot] at h
  omega

omit [DecidableEq I] in
private lemma outside_pair {U : Finset C} {x : C} {j : I}
    (he : ∀ i ∈ s, (e i).card = 2) (hx : x ∈ U) (h : j ∈ out s e U x) :
    ∃ z ∉ U, e j = {x,z} := by
  obtain ⟨hj,hxj,hn⟩ := mem_filter.mp h
  obtain ⟨u,v,_,hj'⟩ := card_eq_two.mp (he j hj)
  rw [hj'] at hxj hn ⊢
  simp only [mem_insert, mem_singleton] at hxj
  rcases hxj with rfl|rfl
  · exact ⟨v, fun hv => hn (insert_subset hx (singleton_subset_iff.mpr hv)), rfl⟩
  · exact ⟨u, fun hu => hn (insert_subset hu (singleton_subset_iff.mpr hx)), pair_comm ..⟩

private lemma no_swap (hm : ∀ r ⊆ s, Packed r e → r.card ≤ t.card)
    (ht : t ⊆ s) (hp : Packed t e) {i j k : I} (hi : i ∈ t) (hj : j ∈ s) (hk : k ∈ s)
    {x y z w : C} (hxy : x ≠ y) (hi' : e i = {x,y})
    (hz : z ∉ t.biUnion e) (hw : w ∉ t.biUnion e)
    (hj' : e j = {x,z}) (hk' : e k = {y,w}) : z = w := by
  have hx : x ∈ t.biUnion e := mem_biUnion.mpr ⟨i,hi,by simp [hi']⟩
  have hy : y ∈ t.biUnion e := mem_biUnion.mpr ⟨i,hi,by simp [hi']⟩
  have new : ∀ l p q, p ∈ e i → q ∉ t.biUnion e → e l = {p,q} →
      l ∉ t ∧ ∀ a ∈ t.erase i, Disjoint (e l) (e a) := by
    intro l p q hpi hn hl
    refine ⟨fun h => hn (mem_biUnion.mpr ⟨l,h,by simp [hl]⟩), ?_⟩
    intro a ha
    obtain ⟨hne,ha⟩ := mem_erase.mp ha
    apply disjoint_left.mpr
    intro c hc hc'
    rw [hl] at hc
    rcases mem_insert.mp hc with rfl|hc
    · exact disjoint_left.mp (hp a ha i hi hne) hc' hpi
    · rw [mem_singleton] at hc
      exact hn (mem_biUnion.mpr ⟨a,ha,hc ▸ hc'⟩)
  obtain ⟨nj,dj⟩ := new j x z (by simp [hi']) hz hj'
  obtain ⟨nk,dk⟩ := new k y w (by simp [hi']) hw hk'
  by_contra hzw
  have djk : Disjoint (e j) (e k) := by
    have hxw : x ≠ w := fun h => hw (h ▸ hx)
    have hzy : z ≠ y := fun h => hz (h.symm ▸ hy)
    simp [hj',hk',Ne.symm hxy,Ne.symm hxw,Ne.symm hzy,Ne.symm hzw]
  have njk : j ≠ k := by
    intro h
    exact disjoint_left.mp djk (show x ∈ e j by simp [hj']) (by rw [← h,hj']; simp)
  have h0 : Packed (t.erase i) e := fun a ha b hb =>
    hp a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  have h1 := hm _ (insert_subset hj (insert_subset hk ((erase_subset i t).trans ht)))
    (extend (extend h0 dk) (by
      intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact djk
      · exact dj a ha))
  rw [card_insert_of_not_mem (by simp [njk,nj]),card_insert_of_not_mem (by simp [nk])] at h1
  have := card_erase_add_one hi
  omega

private noncomputable def loadAt (s : Finset I) (e : I → Finset C) (U : Finset C) (x : C) :=
  (star s e x).card + (out s e U x).card

private lemma pair_bound (hm : ∀ r ⊆ s, Packed r e → r.card ≤ t.card)
    (ht : t ⊆ s) (hp : Packed t e) (he : ∀ i ∈ s, (e i).card = 2)
    (hd : ∀ c, (star s e c).card ≤ 2*d) {i : I} (hi : i ∈ t) :
    let U := t.biUnion e
    let L := ∑ c ∈ e i, loadAt s e U c
    L ≤ 6*d ∧ (∀ c ∈ e i, L ≤ 4*d + (star s e c).card) ∧ (L = 6*d →
      (∀ c ∈ e i, (star s e c).card = 2*d ∧
        ∀ j ∈ out s e U c, ∀ w ∈ e j, (star s e w).card = 2*d) ∧
      ∃ z, (star s e z).card = 2*d ∧ ∀ j ∈ star s e z, ∃ c ∈ e i, e j = {c,z}) := by
  intro U L
  obtain ⟨x,y,hxy,hi'⟩ := card_eq_two.mp (he i (ht hi))
  have hu : e i ⊆ U := fun _ hc => mem_biUnion.mpr ⟨i,hi,hc⟩
  have hx := hu (show x ∈ e i by simp [hi'])
  have hy := hu (show y ∈ e i by simp [hi'])
  have hh : ∀ c ∈ e i, (out s e U c).card < 2*d := by
    intro c hc
    apply lt_of_lt_of_le _ (hd c)
    apply card_lt_card
    refine ⟨fun j hj => ?_, fun h => ?_⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.1⟩
    · exact (mem_filter.mp (h (mem_filter.mpr ⟨ht hi,hc⟩))).2.2 hu
  have hx' := hh x (by simp [hi'])
  have hy' := hh y (by simp [hi'])
  have hl : L = (star s e x).card + (out s e U x).card +
      ((star s e y).card + (out s e U y).card) := by
    simp [L,hi',hxy,loadAt]
  have dx := hd x
  have dy := hd y
  have improve (le : (out s e U x).card + (out s e U y).card ≤ 2*d) :
      ∀ c ∈ e i, L ≤ 4*d + (star s e c).card := by
    intro c hc
    simp only [hi',mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl <;> omega
  by_cases hj : (out s e U x).Nonempty
  · by_cases hk : (out s e U y).Nonempty
    · obtain ⟨j,hj⟩ := hj
      obtain ⟨k,hk⟩ := hk
      obtain ⟨z,hz,hj'⟩ := outside_pair he hx hj
      obtain ⟨w,hw,hk'⟩ := outside_pair he hy hk
      have hz' := no_swap hm ht hp hi (mem_filter.mp hj).1 (mem_filter.mp hk).1
        hxy hi' hz hw hj' hk'
      subst w
      have left : ∀ a ∈ out s e U x, e a = {x,z} := by
        intro a ha
        obtain ⟨b,hb,ha'⟩ := outside_pair he hx ha
        rw [ha',no_swap hm ht hp hi (mem_filter.mp ha).1 (mem_filter.mp hk).1
          hxy hi' hb hw ha' hk']
      have right : ∀ a ∈ out s e U y, e a = {y,z} := by
        intro a ha
        obtain ⟨b,hb,ha'⟩ := outside_pair he hy ha
        rw [ha',← no_swap hm ht hp hi (mem_filter.mp hj).1 (mem_filter.mp ha).1
          hxy hi' hz hb hj' ha']
      have hsub : out s e U x ∪ out s e U y ⊆ star s e z := by
        intro a ha
        rcases mem_union.mp ha with h|h
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1,by simp [left a h]⟩
        · exact mem_filter.mpr ⟨(mem_filter.mp h).1,by simp [right a h]⟩
      have ds : Disjoint (out s e U x) (out s e U y) := by
        apply disjoint_left.mpr
        intro a ha hb
        have h := (mem_filter.mp hb).2.1
        have hyz : y ≠ z := fun heq => hz (heq ▸ hy)
        simp [left a ha,Ne.symm hxy,hyz] at h
      have dd := card_union_of_disjoint ds
      have le := card_le_card hsub
      have dz := hd z
      refine ⟨by omega, improve (by omega), fun hL => ?_⟩
      have sx : (star s e x).card = 2*d := by omega
      have sy : (star s e y).card = 2*d := by omega
      have sz : (star s e z).card = 2*d := by omega
      constructor
      · rw [hi']
        intro c hc
        simp only [mem_insert,mem_singleton] at hc
        rcases hc with rfl|rfl
        · refine ⟨sx,fun a ha u hu' => ?_⟩
          simp only [left a ha,mem_insert,mem_singleton] at hu'
          rcases hu' with rfl|rfl <;> assumption
        · refine ⟨sy,fun a ha u hu' => ?_⟩
          simp only [right a ha,mem_insert,mem_singleton] at hu'
          rcases hu' with rfl|rfl <;> assumption
      · refine ⟨z,sz,?_⟩
        rw [← eq_of_subset_of_card_le hsub (by omega)]
        intro a ha
        rcases mem_union.mp ha with h|h
        · exact ⟨x,by simp [hi'],left a h⟩
        · exact ⟨y,by simp [hi'],right a h⟩
    · have : (out s e U y).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hk)
      exact ⟨by omega,improve (by omega),fun h => by omega⟩
  · have : (out s e U x).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hj)
    exact ⟨by omega,improve (by omega),fun h => by omega⟩

omit [DecidableEq I] in
private lemma total {U : Finset C} (he : ∀ i ∈ s, (e i).card = 2)
    (hc : ∀ j ∈ s, ∃ x ∈ e j, x ∈ U) :
    2 * s.card ≤ ∑ x ∈ U, loadAt s e U x := by
  simp only [loadAt,star,out,card_filter,← sum_add_distrib]
  rw [sum_comm,mul_comm,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  rw [sum_add_distrib,← card_filter,← card_filter,show U.filter (fun i => i ∈ e j) = e j ∩ U by ext; simp [and_comm]]
  obtain ⟨x,hx,hxu⟩ := hc j hj
  by_cases h : e j ⊆ U
  · rw [inter_eq_left.mpr h,he j hj]
    omega
  · have h1 : 0 < (e j ∩ U).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxu⟩⟩
    have h2 : 0 < (U.filter fun c => c ∈ e j ∧ ¬e j ⊆ U).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨hxu,hx,h⟩⟩
    omega

/-- Maximum disjoint subfamily. At equality all active colours are full.
Some full colour has only two possible partners if there is any edge. -/
theorem packing (s : Finset I) (e : I → Finset C) (d : ℕ)
    (he : ∀ j ∈ s, (e j).card = 2) (hd : ∀ c, (star s e c).card ≤ 2*d) :
    ∃ t ⊆ s, Packed t e ∧ s.card ≤ 3*d*t.card ∧ (s.card = 3*d*t.card →
      (∀ j ∈ s, ∀ c ∈ e j, (star s e c).card = 2*d) ∧
      (s.Nonempty → ∃ z P, (P : Finset C).card = 2 ∧ (star s e z).card = 2*d ∧
        ∀ j ∈ star s e z, ∃ c ∈ P, e j = {c,z})) := by
  classical
  obtain ⟨t,ht,hm⟩ := exists_max_image (s.powerset.filter (fun r => Packed r e))
    Finset.card ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Packed]⟩⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  replace ht := mem_powerset.mp ht
  have hm' : ∀ r ⊆ s, Packed r e → r.card ≤ t.card :=
    fun r hr h => hm r (mem_filter.mpr ⟨mem_powerset.mpr hr,h⟩)
  have cv := cover hm' ht hp he
  have lo := total he cv
  rw [sum_biUnion (show (↑t : Set I).PairwiseDisjoint e from
    fun i hi j hj h => hp i hi j hj h)] at lo
  let f (i : I) := ∑ c ∈ e i, loadAt s e (t.biUnion e) c
  have hf : ∀ i ∈ t, f i ≤ 6*d := fun i hi => (pair_bound hm' ht hp he hd hi).1
  have up := sum_le_sum hf
  have hu : ∑ _i ∈ t, 6*d = 2*(3*d*t.card) := by rw [sum_const,Nat.nsmul_eq_mul]; ring
  change 2 * s.card ≤ ∑ i ∈ t, f i at lo
  refine ⟨t,ht,hp,by omega,fun heq => ?_⟩
  have hh := (sum_eq_sum_iff_of_le hf).mp (by omega)
  have full := fun i hi => (pair_bound hm' ht hp he hd hi).2.2 (hh i hi)
  constructor
  · intro j hj c hc
    by_cases h : c ∈ t.biUnion e
    · obtain ⟨i,hi,hc'⟩ := mem_biUnion.mp h
      exact ((full i hi).1 c hc').1
    · obtain ⟨x,hx,hx'⟩ := cv j hj
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx'
      exact ((full i hi).1 x hxi).2 j (mem_filter.mpr ⟨hj,hx,fun hs => h (hs hc)⟩) c hc
  · rintro ⟨j,hj⟩
    obtain ⟨_,_,hx⟩ := cv j hj
    obtain ⟨i,hi,_⟩ := mem_biUnion.mp hx
    obtain ⟨z,hz,h⟩ := (full i hi).2
    exact ⟨z,e i,he i (ht hi),hz,h⟩

private lemma maximum_at (he : ∀ j ∈ s, (e j).card = 2)
    {j : I} (hj : j ∈ s) {c : C} (hc : c ∈ e j) :
    ∃ t ⊆ s, Packed t e ∧ (∀ r ⊆ s, Packed r e → r.card ≤ t.card) ∧ c ∈ t.biUnion e := by
  classical
  obtain ⟨t,ht,hm⟩ := exists_max_image (s.powerset.filter (fun r => Packed r e))
    Finset.card ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Packed]⟩⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp ht
  replace ht := mem_powerset.mp ht
  have hm' : ∀ r ⊆ s, Packed r e → r.card ≤ t.card :=
    fun r hr h => hm r (mem_filter.mpr ⟨mem_powerset.mpr hr,h⟩)
  by_cases hh : c ∈ t.biUnion e
  · exact ⟨t,ht,hp,hm',hh⟩
  obtain ⟨x,hx,hx'⟩ := cover hm' ht hp he j hj
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx'
  have nc : c ≠ x := fun h => hh (h.symm ▸ hx')
  have eq : ({c,x} : Finset C) = e j := eq_of_subset_of_card_le
    (insert_subset hc (singleton_subset_iff.mpr hx)) (by rw [he j hj,card_pair nc])
  have nj : j ∉ t := fun h => hh (mem_biUnion.mpr ⟨j,h,hc⟩)
  refine ⟨insert j (t.erase i),insert_subset hj ((erase_subset _ _).trans ht),?_,?_,
    mem_biUnion.mpr ⟨j,mem_insert_self _ _,hc⟩⟩
  · apply extend (fun a ha b hb => hp a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
    intro l hl
    obtain ⟨hn,hl'⟩ := mem_erase.mp hl
    apply disjoint_left.mpr
    intro u hu hv
    rw [← eq] at hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hh (mem_biUnion.mpr ⟨l,hl',hv⟩)
    · exact disjoint_left.mp (hp l hl' i hi hn) hv hxi
  · rw [card_insert_of_not_mem (by simp [nj]),card_erase_add_one hi]
    exact hm'

/-- Any active colour can be put into a maximum matching.
Its degree deficit charges at most twice the global slack. -/
theorem deficit (he : ∀ j ∈ s, (e j).card = 2)
    (hd : ∀ c, (star s e c).card ≤ 2*d)
    {p : ℕ} (hm : ∀ r ⊆ s, Packed r e → r.card ≤ p)
    {c : C} (hc : (star s e c).Nonempty) :
    2*s.card + 2*d ≤ 6*d*p + (star s e c).card := by
  obtain ⟨j,hj⟩ := hc
  obtain ⟨hj',hc⟩ := mem_filter.mp hj
  obtain ⟨t,ht,hp,hmax,hc⟩ := maximum_at he hj' hc
  obtain ⟨i,hi,hci⟩ := mem_biUnion.mp hc
  have lo := total he (cover hmax ht hp he)
  rw [sum_biUnion (show (↑t : Set I).PairwiseDisjoint e from
    fun a ha b hb h => hp a ha b hb h)] at lo
  let f (a : I) := ∑ x ∈ e a, loadAt s e (t.biUnion e) x
  have hi' : f i ≤ 4*d + (star s e c).card :=
    (pair_bound hmax ht hp he hd hi).2.1 c hci
  have upper : ∑ j ∈ t.erase i, f j ≤ ∑ _j ∈ t.erase i, 6*d :=
    sum_le_sum (fun _ hj => (pair_bound hmax ht hp he hd (mem_of_mem_erase hj)).1)
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm] at upper
  change 2*s.card ≤ ∑ j ∈ t, f j at lo
  rw [← sum_erase_add _ _ hi] at lo
  have cap := Nat.mul_le_mul_left (6*d) (hm t ht hp)
  rw [← card_erase_add_one hi,Nat.mul_add,Nat.mul_one] at cap
  omega

end Books
