import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Lemmas.SimplicialComplex.BistellarLinkForm
import Canon.Published2.Bistellar.Move

/-!
# Tests for bistellar moves

* The condition is that of the library's bistellar pairs, and the bistellar moves of the library
  are the moves along the pairs that satisfy it.
* The `n`-simplices that a move removes and those that it puts in; the inverse move.
* The two sides of the boundary of a simplex, in every dimension.
* No move is possible in the whole boundary of a simplex without a new vertex, nor at a simplex
  whose star is larger than the part to be removed, nor along a pair with a wrong number of
  vertices.
-/

namespace Published2.Bistellar.MoveSanity

open PreAbstractSimplicialComplex DefectTQFT

variable {V : Type*} [DecidableEq V] {K L : PreAbstractSimplicialComplex V} {n : ℕ}
  {A B : Finset V}

/-- The condition is that of the library's bistellar pairs, with the number of vertices. -/
theorem supports_eq_isBistellarPair :
    Supports K n A B = (K.IsBistellarPair A B ∧ A.card + B.card = n + 2) :=
  rfl

/-- The bistellar moves of dimension `n` of the library are the moves along some pair. -/
theorem exists_isMove_iff_isBistellarMoveOfDim :
    (∃ A B, IsMove K n A B L) ↔ K.IsBistellarMoveOfDim n L := by
  simp only [IsMove, Supports, PreAbstractSimplicialComplex.isBistellarMoveOfDim_iff, and_assoc]

/-- The simplices through `A` are the proper subsets of `A ∪ B` through `A`. -/
theorem mem_faces_iff_of_subset (h : Supports K n A B) {t : Finset V} (hA : A ⊆ t) :
    t ∈ K.faces ↔ t ⊂ A ∪ B := by
  obtain ⟨⟨hAK, hB, hd, hBK, hl⟩, -⟩ := h
  obtain ⟨a, ha⟩ := (K.isRelLowerSet_faces hAK).1
  rcases (t \ A).eq_empty_or_nonempty with ht | ht
  · have : t = A := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 ht) hA
    subst this
    refine ⟨fun _ => ?_, fun _ => hAK⟩
    obtain ⟨b, hb⟩ := hB
    exact (Finset.ssubset_iff_of_subset Finset.subset_union_left).2
      ⟨b, Finset.mem_union_right _ hb, Finset.disjoint_right.1 hd hb⟩
  · have key := hl (t \ A) ht Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hA] at key
    rw [key]
    constructor
    · intro h
      obtain ⟨b, hb, hbt⟩ := Finset.exists_of_ssubset h
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨b, Finset.mem_union_right _ hb, fun h' =>
        hbt (Finset.mem_sdiff.2 ⟨h', Finset.disjoint_right.1 hd hb⟩)⟩
      intro x hx
      by_cases hxA : x ∈ A
      · exact Finset.mem_union_left _ hxA
      · exact Finset.mem_union_right _ (h.1 (Finset.mem_sdiff.2 ⟨hx, hxA⟩))
    · intro h
      obtain ⟨b, hb, hbt⟩ := Finset.exists_of_ssubset h
      have hbB : b ∈ B := (Finset.mem_union.1 hb).resolve_left fun h' => hbt (hA h')
      refine (Finset.ssubset_iff_of_subset fun x hx => ?_).2
        ⟨b, hbB, fun h' => hbt (Finset.mem_sdiff.1 h').1⟩
      exact (Finset.mem_union.1 (h.1 (Finset.mem_sdiff.1 hx).1)).resolve_left
        (Finset.mem_sdiff.1 hx).2

/-- A set with one element less than `A ∪ B` misses one of its elements. -/
private theorem exists_eq_erase (h : Supports K n A B) {t : Finset V} (ht : t.card = n + 1)
    (hs : t ⊆ A ∪ B) : ∃ x ∈ A ∪ B, t = (A ∪ B).erase x := by
  have hc : (A ∪ B).card = n + 2 := by rw [Finset.card_union_of_disjoint h.1.2.2.1, h.2]
  obtain ⟨x, hx, hxt⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show t.card < (A ∪ B).card by omega)
  exact ⟨x, hx, Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨hs, hxt⟩)
    (by rw [Finset.card_erase_of_mem hx]; omega)⟩

/-- The `n`-simplices through `A` are the facets of the simplex on `A ∪ B` opposite to the
vertices in `B`. -/
theorem mem_faces_iff_exists_erase (h : Supports K n A B) {t : Finset V} (ht : t.card = n + 1)
    (hA : A ⊆ t) : t ∈ K.faces ↔ ∃ b ∈ B, t = (A ∪ B).erase b := by
  rw [mem_faces_iff_of_subset h hA]
  constructor
  · intro h'
    obtain ⟨x, hx, rfl⟩ := exists_eq_erase h ht h'.1
    exact ⟨x, (Finset.mem_union.1 hx).resolve_left fun hxA => Finset.notMem_erase x _ (hA hxA),
      rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact Finset.erase_ssubset (Finset.mem_union_right _ hb)

/-- The `n`-simplices that the move puts in are the facets of the simplex on `A ∪ B` opposite to
the vertices in `A`. -/
theorem mem_bistellarFlip_iff_exists_erase (h : Supports K n A B) {t : Finset V}
    (ht : t.card = n + 1) :
    t ∈ (K.bistellarFlip A B).faces ∧ t ∉ K.faces ↔ ∃ a ∈ A, t = (A ∪ B).erase a := by
  have h' := h
  obtain ⟨⟨hAK, hB, hd, hBK, hl⟩, -⟩ := h'
  constructor
  · rintro ⟨⟨htK, -⟩ | ⟨-, hsub, hAt⟩, htK'⟩
    · exact absurd htK htK'
    · obtain ⟨x, hx, rfl⟩ := exists_eq_erase h ht hsub
      exact ⟨x, by_contra fun hxA => hAt (Finset.subset_erase.2 ⟨Finset.subset_union_left, hxA⟩),
        rfl⟩
  · rintro ⟨a, ha, rfl⟩
    have hBt : B ⊆ (A ∪ B).erase a :=
      Finset.subset_erase.2 ⟨Finset.subset_union_right, Finset.disjoint_left.1 hd ha⟩
    exact ⟨Or.inr ⟨hB.mono hBt, Finset.erase_subset _ _, fun h' => Finset.notMem_erase a _ (h' ha)⟩,
      fun h' => hBK ((K.isRelLowerSet_faces h').2 hBt hB)⟩

/-- The move along `(A, B)` can be undone by the move along `(B, A)`. -/
theorem supports_bistellarFlip (h : Supports K n A B) : Supports (K.bistellarFlip A B) n B A := by
  obtain ⟨⟨hA, hB, hd, hBK, hlk⟩, hc⟩ := h
  have hAn := (K.isRelLowerSet_faces hA).1
  have hAB : ¬ A ⊆ B := fun h' => hAn.ne_empty (Finset.disjoint_self_iff_empty A |>.1
    (hd.mono_right h'))
  refine ⟨⟨Or.inr ⟨hB, Finset.subset_union_right, hAB⟩, hAn, hd.symm, ?_,
    fun t ht htB => ⟨?_, fun htA => ?_⟩⟩, by omega⟩
  · rintro (⟨-, h'⟩ | ⟨-, -, h'⟩) <;> exact h' subset_rfl
  · rintro (⟨h1, -⟩ | ⟨-, h1, h2⟩)
    · exact absurd ((K.isRelLowerSet_faces h1).2 Finset.subset_union_left hB) hBK
    · refine Finset.ssubset_iff_subset_ne.2
        ⟨fun x hx => ?_, fun he => h2 (he ▸ Finset.subset_union_right)⟩
      rcases Finset.mem_union.1 (h1 (Finset.mem_union_right _ hx)) with hxA | hxB
      · exact hxA
      · exact absurd hx (Finset.disjoint_left.1 htB hxB)
  · refine Or.inr ⟨hB.mono Finset.subset_union_left,
      Finset.union_subset Finset.subset_union_right (htA.subset.trans Finset.subset_union_left),
      fun h' => htA.ne (Finset.Subset.antisymm htA.subset fun x hx => ?_)⟩
    rcases Finset.mem_union.1 (h' hx) with hxB | hxt
    · exact absurd hxB (Finset.disjoint_left.1 hd hx)
    · exact hxt

/-- A set of vertices in `A` and `B` that does not contain all of `B` is a simplex. -/
private theorem mem_faces_of_subset_union (h : Supports K n A B) {t : Finset V} (ht : t.Nonempty)
    (hs : t ⊆ A ∪ B) (hB : ¬ B ⊆ t) : t ∈ K.faces := by
  obtain ⟨b, hb, hbt⟩ := Finset.not_subset.1 hB
  refine (K.isRelLowerSet_faces ((mem_faces_iff_of_subset h
    (t := A ∪ t) Finset.subset_union_left).2 ?_)).2 Finset.subset_union_right ht
  exact (Finset.ssubset_iff_of_subset (Finset.union_subset Finset.subset_union_left hs)).2
    ⟨b, Finset.mem_union_right _ hb, fun h' => (Finset.mem_union.1 h').elim
      (Finset.disjoint_right.1 h.1.2.2.1 hb) hbt⟩

/-- **The inverse move.**  The move along `(B, A)` undoes the move along `(A, B)`. -/
theorem isMove_symm (h : IsMove K n A B L) : IsMove L n B A K := by
  obtain ⟨h, rfl⟩ := h
  refine ⟨supports_bistellarFlip h, PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)⟩
  constructor
  · intro ht
    have hB : ¬ B ⊆ t := fun hB => h.1.2.2.2.1 ((K.isRelLowerSet_faces ht).2 hB h.1.2.1)
    by_cases hA : A ⊆ t
    · exact Or.inr ⟨(K.isRelLowerSet_faces ht).1,
        Finset.union_comm A B ▸ ((mem_faces_iff_of_subset h hA).1 ht).1, hB⟩
    · exact Or.inl ⟨Or.inl ⟨ht, hA⟩, hB⟩
  · rintro (⟨⟨ht, -⟩ | ⟨ht, hs, -⟩, hB⟩ | ⟨ht, hs, hB⟩)
    · exact ht
    · exact mem_faces_of_subset_union h ht hs hB
    · exact mem_faces_of_subset_union h ht (Finset.union_comm A B ▸ hs) hB

/-- No move leads from a complex to itself: `A` is no simplex of the new complex. -/
theorem not_isMove_self : ¬ IsMove K n A B K := fun h => (isMove_symm h).1.1.2.2.2.1 h.1.1.1

/-- Some, but not all, of the facets of the boundary of the `(n + 1)`-simplex: the complex that they
form supports the move that puts in the others. -/
theorem supports_simplexBoundaryBall {S : Finset (Fin (n + 2))} (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) : Supports (simplexBoundaryBall n S) n Sᶜ S := by
  obtain ⟨a, ha⟩ := hS'
  obtain ⟨b, hb⟩ := hS
  refine ⟨⟨⟨⟨a, ha⟩, b, hb, by simp [hb]⟩, ⟨b, hb⟩, disjoint_compl_left, fun h => ?_,
    fun t _ htd => ?_⟩, Finset.card_compl_add_card S |>.trans (by simp)⟩
  · obtain ⟨-, x, hx, hx'⟩ := h
    exact hx' hx
  · have htb : t ⊆ S := fun x hx => not_not.1 fun hxb =>
      Finset.disjoint_right.1 htd hx (Finset.mem_compl.2 hxb)
    constructor
    · rintro ⟨-, x, hx, hx'⟩
      exact Finset.ssubset_iff_of_subset htb |>.2
        ⟨x, hx, fun h => hx' (Finset.mem_union_right _ h)⟩
    · intro h
      obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset h
      exact ⟨⟨a, Finset.mem_union_left _ ha⟩, x, hx, by simp [hx, hx']⟩

/-- **The two sides of the boundary of a simplex.**  The bistellar move replaces some of the facets
of the boundary of the `(n + 1)`-simplex by the others. -/
theorem isMove_simplexBoundaryBall {S : Finset (Fin (n + 2))} (hS : S.Nonempty)
    (hS' : Sᶜ.Nonempty) : IsMove (simplexBoundaryBall n S) n Sᶜ S (simplexBoundaryBall n Sᶜ) := by
  refine ⟨supports_simplexBoundaryBall hS hS',
    PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)⟩
  constructor
  · rintro ⟨ht, x, hx, hxt⟩
    exact Or.inr ⟨ht, fun y _ => by simp [em'], fun h => hxt (h hx)⟩
  · rintro (⟨⟨ht, -⟩, h⟩ | ⟨ht, -, h⟩)
    all_goals
      obtain ⟨x, hx, hxt⟩ := Finset.not_subset.1 h
      exact ⟨ht, x, hx, hxt⟩

/-- The whole boundary of a simplex supports no move on its own vertices: the second set would
have to be no simplex. -/
theorem not_supports_simplexBoundaryBall_univ (A B : Finset (Fin (n + 2))) :
    ¬ Supports (simplexBoundaryBall n Finset.univ) n A B := by
  rintro ⟨⟨⟨⟨a, ha⟩, -⟩, hB, hd, hBK, -⟩, -⟩
  exact hBK ⟨hB, a, Finset.mem_univ a, Finset.disjoint_left.1 hd ha⟩

/-- The complex of two triangles with a common edge. -/
private def twoTriangles : PreAbstractSimplicialComplex (Fin 5) where
  faces := {t | t.Nonempty ∧ (t ⊆ {0, 1, 2} ∨ t ⊆ {0, 1, 3})}
  isRelLowerSet_faces := fun _ ⟨hne, h⟩ =>
    ⟨hne, fun _ hu hune => ⟨hune, h.imp hu.trans hu.trans⟩⟩

/-- In the complex of two triangles with a common edge the edge can be exchanged for the other
diagonal, and a triangle can be subdivided at a new vertex, but not at an old one. -/
theorem supports_twoTriangles :
    Supports twoTriangles 2 {0, 1} {2, 3} ∧ Supports twoTriangles 2 {0, 1, 2} {4} ∧
      ¬ Supports twoTriangles 2 {0, 1, 2} {3} := by
  refine ⟨⟨⟨?_, by decide, by decide, ?_, ?_⟩, by decide⟩,
    ⟨⟨?_, by decide, by decide, ?_, ?_⟩, by decide⟩, fun h => h.1.2.2.2.1 ?_⟩ <;>
  simp only [twoTriangles, Set.mem_ofPred_eq] <;> decide

/-- The star of an end of the common edge is too large: along that vertex there is no move. -/
theorem not_supports_twoTriangles (B : Finset (Fin 5)) : ¬ Supports twoTriangles 2 {0} B := by
  rintro ⟨⟨-, -, hd, -, h⟩, hc⟩
  have h1 := (h {1} (by decide) (by decide)).1
    (by simp only [twoTriangles, Set.mem_ofPred_eq]; decide)
  have h2 := (h {2} (by decide) (by decide)).1
    (by simp only [twoTriangles, Set.mem_ofPred_eq]; decide)
  have h3 := (h {3} (by decide) (by decide)).1
    (by simp only [twoTriangles, Set.mem_ofPred_eq]; decide)
  have h23 : ¬ ({2, 3} : Finset (Fin 5)) ⊂ B := fun h' => by
    have := (h {2, 3} (by decide) (by decide)).2 h'
    simp only [twoTriangles, Set.mem_ofPred_eq] at this
    revert this; decide
  refine h23 ((Finset.ssubset_iff_of_subset ?_).2 ⟨1, h1.1 (by decide), by decide⟩)
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact h2.1 (by decide)
  · rw [Finset.mem_singleton.1 hx]; exact h3.1 (by decide)

/-- The exchange of the diagonals is a move in dimension `2` and in no other. -/
theorem supports_twoTriangles_iff : Supports twoTriangles n {0, 1} {2, 3} ↔ n = 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · have := h.2
    simp at this
    omega
  · rintro rfl
    exact supports_twoTriangles.1

end Published2.Bistellar.MoveSanity
