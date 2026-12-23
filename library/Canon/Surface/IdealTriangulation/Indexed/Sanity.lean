/-
Tests for the set of indexed ideal triangulations up to isotopy.
-/
import Canon.Surface.IdealTriangulation.Indexed
import Canon.Surface.IdealTriangulation.Moves.Sanity

/-!
# Tests for `IndexedIdealTriangulations`

* The relation: isotopy of indexed ideal triangulations is an equivalence relation, so two
  triangulations with edges labelled by `Fin n` give the same element exactly when they are
  isotopic with the identity bijection of labels; triangulations with different numbers of
  edges give different elements, and every element is the class of a triangulation.
* What the class forgets: the parametrisation and the numbering of the faces.  Two
  triangulations with the same labelled edges give the same element, for instance a
  triangulation and its mirror image.
* What it keeps: the labelling.  Renaming the edges through a permutation `σ` gives the same
  element exactly when an isotopy carries each edge `e` onto the edge `σ e`; in the disjoint
  union of two triangles, exchanging the labels of the two triangles changes the element,
  although a homeomorphism (not isotopic to the identity) carries the edges of one
  triangulation onto those of the other with their labels.
* Examples: the square cut by its diagonal and the square cut by a curved arc with the same ends
  are different triangulations and the same element; the square cut by the other diagonal is
  another element; the once-punctured torus, a surface of the source's kind, has an element
  with three edges, none of them a boundary edge.
-/

namespace IndexedIdealTriangulationsSanity

open Surface Surface.IdealTriangulation Surface.IdealTriangulationMovesSanity
open IndexedIdealTriangulations

section General

variable {S : Type*} [TopologicalSpace S]

/-- Isotopy of indexed ideal triangulations is an equivalence relation. -/
theorem isIsotopic_equivalence :
    Equivalence (IndexedIdealTriangulation.IsIsotopic (S := S)) := by
  refine ⟨fun a => ⟨rfl, isIsotopic_refl a.2.2⟩, ?_, ?_⟩
  · rintro ⟨n, m, T⟩ ⟨n', m', T'⟩ ⟨h, hT⟩
    obtain rfl : n = n' := h
    exact ⟨rfl, isIsotopic_symm hT⟩
  · rintro ⟨n, m, T⟩ ⟨n', m', T'⟩ ⟨n'', m'', T''⟩ ⟨h, hT⟩ ⟨h', hT'⟩
    obtain rfl : n = n' := h
    obtain rfl : n = n'' := h'
    exact ⟨rfl, isIsotopic_trans hT hT'⟩

/-- Two ideal triangulations with edges labelled by `Fin n` give the same element of `Λ(S)`
exactly when a homeomorphism isotopic to the identity carries each edge of the first onto the
edge of the second with the same label. -/
theorem mk_eq_mk_iff {n m m' : ℕ} (T : IdealTriangulation S (Fin m) (Fin n))
    (T' : IdealTriangulation S (Fin m') (Fin n)) :
    mk T = mk T' ↔ T.IsIsotopic T' (Equiv.refl (Fin n)) :=
  ⟨fun h => ((isIsotopic_equivalence.quot_mk_eq_iff _ _).1 h).2, fun h => Quot.sound ⟨rfl, h⟩⟩

/-- Triangulations with different numbers of edges give different elements. -/
theorem mk_ne_mk_of_ne {n n' m m' : ℕ} (T : IdealTriangulation S (Fin m) (Fin n))
    (T' : IdealTriangulation S (Fin m') (Fin n')) (h : n ≠ n') : mk T ≠ mk T' :=
  fun e => h ((isIsotopic_equivalence.quot_mk_eq_iff _ _).1 e).1

/-- Every element of `Λ(S)` is the class of an indexed ideal triangulation, and the number of
its edges is the same for all of them. -/
theorem existsUnique_mk_eq (x : IndexedIdealTriangulations S) :
    ∃! n : ℕ, ∃ (m : ℕ) (T : IdealTriangulation S (Fin m) (Fin n)), mk T = x := by
  induction x using Quot.ind with
  | _ a =>
    refine ⟨a.1, ⟨a.2.1, a.2.2, rfl⟩, ?_⟩
    rintro n ⟨m, T, hT⟩
    exact ((isIsotopic_equivalence.quot_mk_eq_iff _ _).1 hT).1

/-- The element depends only on the labelled edges: two triangulations with the same edges,
label by label, give the same element, whatever the parametrisations and the numbering of their
faces. -/
theorem mk_eq_mk_of_edgeSet_eq {n m m' : ℕ} (T : IdealTriangulation S (Fin m) (Fin n))
    (T' : IdealTriangulation S (Fin m') (Fin n)) (h : ∀ e, T.edgeSet e = T'.edgeSet e) :
    mk T = mk T' :=
  (mk_eq_mk_iff T T').2
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by simpa using h e⟩

/-- A triangulation and its mirror image, whose faces are parametrised the other way round,
give the same element. -/
theorem mk_mirrored {n m : ℕ} (T : IdealTriangulation S (Fin m) (Fin n)) :
    mk T.mirrored = mk T :=
  mk_eq_mk_of_edgeSet_eq _ _ T.mirrored_edgeSet

/-- Renaming the edges through a permutation `σ` of the labels gives the same element exactly
when a homeomorphism isotopic to the identity carries each edge `e` onto the edge `σ e`. -/
theorem mk_relabel_eq_mk_iff {n m : ℕ} (T : IdealTriangulation S (Fin m) (Fin n))
    (σ : Equiv.Perm (Fin n)) : mk (T.relabel σ) = mk T ↔ T.IsIsotopic T σ := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun e => ?_⟩
    rw [← relabel_edgeSet T σ e, he]
    rfl
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun e => ?_⟩
    have h := he (σ.symm e)
    rw [Equiv.apply_symm_apply] at h
    have h2 : (T.relabel σ).edgeSet e = T.edgeSet (σ.symm e) := by
      have h3 := relabel_edgeSet T σ (σ.symm e)
      rwa [Equiv.apply_symm_apply] at h3
    rw [h2, h]
    rfl

/-- Renaming the edges of two triangulations through the same bijection of labels does not
change whether they are isotopic with the identity bijection of labels. -/
theorem isIsotopic_relabel_iff {F F' E E' : Type*} (T : IdealTriangulation S F E)
    (T' : IdealTriangulation S F' E) (φ : E ≃ E') :
    (T.relabel φ).IsIsotopic (T'.relabel φ) (Equiv.refl E') ↔ T.IsIsotopic T' (Equiv.refl E) := by
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun e => ?_⟩
    have h := he (φ e)
    rw [relabel_edgeSet, Equiv.refl_apply, relabel_edgeSet] at h
    exact h
  · rintro ⟨g, hg, he⟩
    refine ⟨g, hg, fun e => ?_⟩
    have h := he (φ.symm e)
    rw [Equiv.refl_apply] at h ⊢
    rw [← φ.apply_symm_apply e, relabel_edgeSet, relabel_edgeSet]
    exact h

end General

/-! ### The labelling is kept -/

/-- A homeomorphism that carries the edges of one triangulation onto the edges of another, with
their labels, is not enough: in the disjoint union of two triangles, with the six sides
labelled, exchanging the labels of the two triangles gives another element of `Λ`, although
the homeomorphism exchanging the two triangles carries each edge onto the edge with the same
label. -/
theorem exists_homeomorph_and_mk_ne_mk :
    ∃ (S : Type) (_ : TopologicalSpace S) (n m : ℕ) (T T' : IdealTriangulation S (Fin m) (Fin n)),
      (∃ g : S ≃ₜ S, ∀ e, g '' T.edgeSet e = T'.edgeSet e) ∧ mk T ≠ mk T' := by
  obtain ⟨⟨T', hT'⟩, hall⟩ := not_isIsotopic_twoTriangles_swap
  obtain ⟨⟨g, hg⟩, hnot⟩ := hall T' hT'
  obtain ⟨φ⟩ : Nonempty (Fin 2 × Fin 3 ≃ Fin 6) := ⟨finProdFinEquiv⟩
  refine ⟨IdealRealization twoSide, inferInstance, 6, 2, twoTriangles.relabel φ,
    T'.relabel φ, ⟨g, fun e => ?_⟩, fun h => hnot ?_⟩
  · rw [← φ.apply_symm_apply e, relabel_edgeSet, relabel_edgeSet]
    exact hg _
  · exact (isIsotopic_relabel_iff _ _ _).1 ((mk_eq_mk_iff _ _).1 h)

/-- Renaming the edges can change the element: in the disjoint union of two triangles with the
six sides labelled, the permutation of the labels that exchanges the two triangles does. -/
theorem exists_mk_relabel_ne_mk :
    ∃ (S : Type) (_ : TopologicalSpace S) (n m : ℕ) (T : IdealTriangulation S (Fin m) (Fin n))
      (σ : Equiv.Perm (Fin n)), mk (T.relabel σ) ≠ mk T := by
  obtain ⟨⟨T', hT'⟩, hall⟩ := not_isIsotopic_twoTriangles_swap
  obtain ⟨-, hnot⟩ := hall T' hT'
  have hsw : ∀ p : Fin 2 × Fin 3, T'.edgeSet p = twoTriangles.edgeSet (twoSwapLabel p) :=
    fun p => hT' p.1 p.2
  obtain ⟨φ⟩ : Nonempty (Fin 2 × Fin 3 ≃ Fin 6) := ⟨finProdFinEquiv⟩
  refine ⟨IdealRealization twoSide, inferInstance, 6, 2, twoTriangles.relabel φ,
    φ.symm.trans (twoSwapLabel.trans φ), fun h => hnot ?_⟩
  obtain ⟨g, hg, he⟩ := (mk_relabel_eq_mk_iff _ _).1 h
  refine ⟨g, hg, fun p => ?_⟩
  have h1 := he (φ p)
  rw [relabel_edgeSet] at h1
  rw [h1, Equiv.refl_apply, hsw]
  have h2 : (φ.symm.trans (twoSwapLabel.trans φ)) (φ p) = φ (twoSwapLabel p) := by
    simp
  rw [h2, relabel_edgeSet]

/-! ### Examples -/

/-- The square cut by its diagonal and the square cut by a curved arc joining the same two
corners are different triangulations (their edges `0` differ) and the same element of `Λ`. -/
theorem mk_square_eq_mk_squareCurved :
    mk square = mk squareCurved ∧ squareCurved.edgeSet 0 ≠ square.edgeSet 0 :=
  ⟨(mk_eq_mk_iff _ _).2 isIsotopic_square_squareCurved.1, isIsotopic_square_squareCurved.2.2⟩

/-- The square cut by the other diagonal, with the same labels on the four sides, is another
element of `Λ`. -/
theorem mk_square_ne_mk_squareFlip : mk square ≠ mk squareFlip :=
  fun h => not_isIsotopic_square_squareFlip.2 ((mk_eq_mk_iff _ _).1 h)

/-- A surface of the source's kind: the once-punctured torus, glued from two triangles whose
sides carry the same labels.  Its triangulation by these two triangles has three edges, none of
them a boundary edge, and every triangulation in its class has three edges. -/
theorem exists_mk_puncturedTorus :
    ∃ T : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k) (Fin 2) (Fin 3),
      (∀ e, ¬ T.IsBoundaryEdge e) ∧
        ∀ (n m : ℕ) (T' : IdealTriangulation (IdealRealization fun (_ : Fin 2) (k : Fin 3) => k)
          (Fin m) (Fin n)), mk T' = mk T → n = 3 := by
  refine ⟨ofSide (fun _ k => k) (fun e => ⟨0, e, rfl⟩) (by unfold SideLeTwo; decide), ?_,
    fun n m T' h => ?_⟩
  · rintro e ⟨p, -, hp⟩
    have h0 : ((0 : Fin 2), e) = p := hp (0, e) rfl
    have h1 : ((1 : Fin 2), e) = p := hp (1, e) rfl
    have h2 : (0 : Fin 2) = 1 := congrArg Prod.fst (h0.trans h1.symm)
    exact absurd h2 (by decide)
  · by_contra hn
    exact mk_ne_mk_of_ne _ _ hn h

end IndexedIdealTriangulationsSanity
