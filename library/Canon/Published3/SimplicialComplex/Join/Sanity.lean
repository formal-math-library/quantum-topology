/-
Tests for the join of two simplicial complexes.
-/
import Canon.Published3.SimplicialComplex.Join
import Canon.Lemmas.Links3.SimplicialComplex.ClosedSimplex
import Canon.Lemmas.Links3.SimplicialComplex.Join
import Canon.SimplicialComplex.StarLink
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Set.Card

/-!
# Tests for the join of two simplicial complexes

* The join is commutative and associative, and the complex without simplices is neutral.
* The join of a complex with vertices in `V` and one with vertices in `W` lives on `V ⊕ W`.
* If the complexes have no common vertex, the numbers of simplices, the empty one counted, multiply.
* The join of two simplices is a simplex, and the join of two pairs of points is a square.
* The join with a point is a cone, and the star of a simplex is its join with its link.
-/

namespace Published3

namespace JoinSanity

open PreAbstractSimplicialComplex

variable {V : Type*} [DecidableEq V]

/-- The join is commutative. -/
theorem join_comm (K L : PreAbstractSimplicialComplex V) : join K L = join L K := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  have (K L : PreAbstractSimplicialComplex V) (h : t ∈ (join K L).faces) :
      t ∈ (join L K).faces := by
    rcases h with (h | h) | ⟨a, ha, b, hb, rfl⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨b, hb, a, ha, Finset.union_comm a b⟩
  exact ⟨this K L, this L K⟩

/-- The join is associative. -/
theorem join_assoc (K L M : PreAbstractSimplicialComplex V) :
    join (join K L) M = join K (join L M) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨?_, ?_⟩)
  · rintro ((((h | h) | ⟨a, ha, b, hb, rfl⟩) | h) |
      ⟨x, (hx | hx) | ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl (Or.inl h)))
    · exact Or.inr ⟨a, ha, b, Or.inl (Or.inl hb), rfl⟩
    · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inr ⟨x, hx, c, Or.inl (Or.inr hc), rfl⟩
    · exact Or.inl (Or.inr (Or.inr ⟨x, hx, c, hc, rfl⟩))
    · exact Or.inr ⟨a, ha, b ∪ c, Or.inr ⟨b, hb, c, hc, rfl⟩, Finset.union_assoc a b c⟩
  · rintro ((h | ((h | h) | ⟨a, ha, b, hb, rfl⟩)) |
      ⟨a, ha, x, (hx | hx) | ⟨b, hb, c, hc, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨a, Or.inl (Or.inr ha), b, hb, rfl⟩
    · exact Or.inl (Or.inl (Or.inr ⟨a, ha, x, hx, rfl⟩))
    · exact Or.inr ⟨a, Or.inl (Or.inl ha), x, hx, rfl⟩
    · exact Or.inr ⟨a ∪ b, Or.inr ⟨a, ha, b, hb, rfl⟩, c, hc, (Finset.union_assoc a b c).symm⟩

/-- The join with the complex without simplices changes nothing. -/
theorem join_bot (K : PreAbstractSimplicialComplex V) : join K ⊥ = K :=
  PreAbstractSimplicialComplex.ext (by simp [join, Bot.bot])

/-- The join of two simplices is the simplex on all their vertices. -/
theorem join_closedSimplex (A B : Finset V) :
    join (closedSimplex A) (closedSimplex B) = closedSimplex (A ∪ B) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => mem_join_iff.trans
    (and_congr_right fun _ => ⟨?_, fun h => ⟨t ∩ A, t ∩ B, ?_, ?_, ?_⟩⟩))
  · rintro ⟨a, b, rfl | ha, rfl | hb, rfl⟩
    · simp
    · simpa using hb.2.trans Finset.subset_union_right
    · simpa using ha.2.trans Finset.subset_union_left
    · exact Finset.union_subset_union ha.2 hb.2
  · exact (t ∩ A).eq_empty_or_nonempty.imp_right fun h => ⟨h, Finset.inter_subset_right⟩
  · exact (t ∩ B).eq_empty_or_nonempty.imp_right fun h => ⟨h, Finset.inter_subset_right⟩
  · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 h]

/-- The join of a point with a complex is the cone over it. -/
theorem mem_join_point_iff (K : PreAbstractSimplicialComplex V) (a : V) (t : Finset V) :
    t ∈ (join (closedSimplex {a}) K).faces ↔
      t = {a} ∨ t ∈ K.faces ∨ ∃ s ∈ K.faces, t = insert a s := by
  have h (s : Finset V) : s ∈ (closedSimplex {a}).faces ↔ s = {a} :=
    ⟨fun h => (Finset.subset_singleton_iff.1 h.2).resolve_left h.1.ne_empty, by
      rintro rfl
      exact ⟨Finset.singleton_nonempty a, le_rfl⟩⟩
  simp only [join, Set.mem_union, Set.mem_ofPred_eq, h, exists_eq_left, or_assoc,
    ← Finset.insert_eq]

/-- The star of a simplex is its join with its link. -/
theorem simplexStar_eq_join (K : PreAbstractSimplicialComplex V) (s : K.faces) :
    K.simplexStar s = join (closedSimplex s) (K.simplexLink s) := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => Iff.trans ?_ mem_join_iff.symm)
  refine and_congr_right fun ht => ⟨?_, ?_⟩
  · rintro ⟨u, hu, hsu, htu⟩
    refine ⟨t ∩ s, t \ s, ?_, ?_, ?_⟩
    · exact (t ∩ s).eq_empty_or_nonempty.imp_right fun h => ⟨h, Finset.inter_subset_right⟩
    · exact (t \ s).eq_empty_or_nonempty.imp_right fun h =>
        ⟨⟨h, u, hu, hsu, Finset.sdiff_subset.trans htu⟩, Finset.sdiff_disjoint⟩
    · rw [Finset.union_comm, Finset.sdiff_union_inter]
  · rintro ⟨a, b, ha, hb, rfl⟩
    have ha' : a ⊆ s := ha.elim (fun h => h ▸ Finset.empty_subset _) fun h => h.2
    rcases hb with rfl | ⟨⟨-, u, hu, hsu, hbu⟩, -⟩
    · exact ⟨s, s.2, subset_rfl, by simpa using ha'⟩
    · exact ⟨u, hu, hsu, Finset.union_subset (ha'.trans hsu) hbu⟩

omit [DecidableEq V] in
/-- The simplices of the image of a complex, the empty one counted, are the images. -/
theorem eq_empty_or_mem_map_iff {W : Type*} [DecidableEq W] {K : PreAbstractSimplicialComplex V}
    {f : V → W} {r : Finset W} :
    r = ∅ ∨ r ∈ (K.map f).faces ↔ ∃ s, (s = ∅ ∨ s ∈ K.faces) ∧ s.image f = r := by
  constructor
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨∅, .inl rfl, rfl⟩
    · exact ⟨s, .inr hs, rfl⟩
  · rintro ⟨s, rfl | hs, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨s, hs, rfl⟩

/-- The join of a complex `K` on `V` and a complex `L` on `W` lives on the disjoint union: a
nonempty set is a simplex when its part in `V` is empty or a simplex of `K` and its part in `W` is
empty or a simplex of `L`. -/
theorem mem_join_sum {W : Type*} [DecidableEq W] {K : PreAbstractSimplicialComplex V}
    {L : PreAbstractSimplicialComplex W} {u : Finset (V ⊕ W)} :
    u ∈ (join (K.map Sum.inl) (L.map Sum.inr)).faces ↔ u.Nonempty ∧
      (u.toLeft = ∅ ∨ u.toLeft ∈ K.faces) ∧ (u.toRight = ∅ ∨ u.toRight ∈ L.faces) := by
  rw [mem_join_iff]
  refine and_congr_right fun _ => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro ⟨_, _, hs, ht, rfl⟩
    obtain ⟨s, hs', rfl⟩ := eq_empty_or_mem_map_iff.1 hs
    obtain ⟨t, ht', rfl⟩ := eq_empty_or_mem_map_iff.1 ht
    have e1 : (s.image Sum.inl ∪ t.image Sum.inr : Finset (V ⊕ W)).toLeft = s := by ext; simp
    have e2 : (s.image Sum.inl ∪ t.image Sum.inr : Finset (V ⊕ W)).toRight = t := by ext; simp
    exact ⟨e1.symm ▸ hs', e2.symm ▸ ht'⟩
  · refine ⟨_, _, eq_empty_or_mem_map_iff.2 ⟨_, h1, rfl⟩, eq_empty_or_mem_map_iff.2 ⟨_, h2, rfl⟩,
      ?_⟩
    ext (x | x) <;> simp

/-- If the complexes have no common vertex, the numbers of simplices, the empty one counted,
multiply. -/
theorem ncard_join {K L : PreAbstractSimplicialComplex V} (hK : K.faces.Finite)
    (hL : L.faces.Finite) (h : ∀ s ∈ K.faces, ∀ t ∈ L.faces, Disjoint s t) :
    (join K L).faces.ncard + 1 = (K.faces.ncard + 1) * (L.faces.ncard + 1) := by
  have h0 {K : PreAbstractSimplicialComplex V} : ∅ ∉ K.faces :=
    fun h => Finset.not_nonempty_empty (K.isRelLowerSet_faces h).1
  have hd {s t : Finset V} (hs : s ∈ insert ∅ K.faces) (ht : t ∈ insert ∅ L.faces) :
      Disjoint s t := by
    rcases hs with rfl | hs
    · exact Finset.disjoint_empty_left t
    · rcases ht with rfl | ht
      · exact Finset.disjoint_empty_right s
      · exact h s hs t ht
  have himage : insert ∅ (join K L).faces =
      (fun q : Finset V × Finset V => q.1 ∪ q.2) '' insert ∅ K.faces ×ˢ insert ∅ L.faces := by
    ext u
    constructor
    · rintro (rfl | hu)
      · exact ⟨(∅, ∅), ⟨.inl rfl, .inl rfl⟩, Finset.union_empty ∅⟩
      · obtain ⟨-, s, t, hs, ht, rfl⟩ := mem_join_iff.1 hu
        exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    · rintro ⟨q, ⟨hs, ht⟩, rfl⟩
      exact (q.1 ∪ q.2).eq_empty_or_nonempty.imp id fun hu =>
        mem_join_iff.2 ⟨hu, q.1, q.2, hs, ht, rfl⟩
  have hinj : Set.InjOn (fun q : Finset V × Finset V => q.1 ∪ q.2)
      (insert ∅ K.faces ×ˢ insert ∅ L.faces) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ (e : s ∪ t = s' ∪ t')
    have h1 := Finset.disjoint_left.1 (hd hs ht')
    have h2 := Finset.disjoint_left.1 (hd hs' ht)
    have h3 := Finset.disjoint_left.1 (hd hs ht)
    have h4 := Finset.disjoint_left.1 (hd hs' ht')
    simp only [Finset.ext_iff, Finset.mem_union, Prod.mk.injEq] at e ⊢
    exact ⟨fun x => by have := e x; have := @h1 x; have := @h2 x; tauto,
      fun x => by have := e x; have := @h1 x; have := @h2 x; have := @h3 x; have := @h4 x; tauto⟩
  have hfin : (join K L).faces.Finite := by
    refine Set.Finite.subset ?_ (Set.subset_insert ∅ _)
    exact himage ▸ ((hK.insert ∅).prod (hL.insert ∅)).image _
  rw [← Set.ncard_insert_of_notMem h0 hfin, himage, hinj.ncard_image, Set.ncard_prod,
    Set.ncard_insert_of_notMem h0 hK, Set.ncard_insert_of_notMem h0 hL]

/-- The join of two pairs of points is a square: it has four vertices and four edges. -/
theorem mem_join_pairs_iff (u : Finset (Fin 4)) :
    u ∈ (join (closedSimplex {0} ⊔ closedSimplex {1})
      (closedSimplex {2} ⊔ closedSimplex {3})).faces ↔
      u ∈ ({{0}, {1}, {2}, {3}, {0, 2}, {0, 3}, {1, 2}, {1, 3}} : Finset (Finset (Fin 4))) := by
  have key {a b : Fin 4} {s : Finset (Fin 4)} :
      (s = ∅ ∨ s ∈ (closedSimplex {a} ⊔ closedSimplex {b} :
        PreAbstractSimplicialComplex (Fin 4)).faces) ↔
        s ∈ ({∅, {a}, {b}} : Finset (Finset (Fin 4))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine or_congr_right' fun hs => or_congr ?_ ?_
    all_goals
      refine ⟨fun h => (Finset.subset_singleton_iff.1 h.2).resolve_left hs, ?_⟩
      rintro rfl
      exact ⟨Finset.singleton_nonempty _, subset_rfl⟩
  rw [mem_join_iff]
  simp only [key]
  revert u
  decide

end JoinSanity

end Published3
