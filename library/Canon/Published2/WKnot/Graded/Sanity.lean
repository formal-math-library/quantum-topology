/-
Tests for the graded pieces of the Vassiliev filtration of long w-knots.
-/
import Canon.Lemmas.WKnot.ArrowSpace
import Canon.Lemmas.WKnot.FiniteType
import Canon.Published2.WKnot.Graded
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Tests for the graded pieces of the Vassiliev filtration

The piece of degree `m` is the space of arrow diagrams with `m` arrows: the class of the resolution
of a diagram with `m` semi-virtual crossings is determined by its underlying arrow diagram.  The
piece of degree `0` is a line.
-/

namespace Published2.WKnot.GradedSanity

open _root_.WKnot

/-- The class of the resolution of a diagram with `m` semi-virtual crossings in the piece of
degree `m`. -/
noncomputable def classOf {m : ℕ} (K : SingularDiagram) (h : K.semivirtual.card = m) :
    GradedPiece m :=
  Submodule.Quotient.mk ⟨K.resolution, Submodule.subset_span ⟨K, h.ge, rfl⟩⟩

/-- The isomorphism of the piece of degree `m` with the space of arrow diagrams with `m` arrows
that the term of degree `m` of the expansion of long w-knots induces. -/
noncomputable def symbolEquiv (m : ℕ) : GradedPiece m ≃ₗ[ℚ] ArrowSpace.degreePart m :=
  LinearEquiv.ofBijective (grSymbolMap m) ⟨grSymbolMap_injective m, grSymbolMap_surjective m⟩

/-- Property. The isomorphism of the piece of degree `m` with the space of arrow diagrams with `m`
arrows sends the class of a diagram with `m` semi-virtual crossings to its underlying arrow
diagram. -/
theorem symbolEquiv_classOf {m : ℕ} (K : SingularDiagram) (h : K.semivirtual.card = m) :
    (symbolEquiv m (classOf K h) : ArrowSpace) = K.symbol := by
  subst h
  exact (isExpansion_expansionMap K).2

/-- Property. The classes of the diagrams with `m` semi-virtual crossings span the piece of
degree `m`. -/
theorem span_classOf (m : ℕ) :
    Submodule.span ℚ {x : GradedPiece m | ∃ K h, x = classOf K h} = ⊤ := by
  refine Submodule.map_injective_of_injective (symbolEquiv m).injective ?_
  refine Submodule.map_injective_of_injective (ArrowSpace.degreePart m).injective_subtype ?_
  refine le_antisymm (Submodule.map_mono (Submodule.map_mono le_top)) ?_
  rw [Submodule.map_top, LinearMap.range_eq_top.2 (symbolEquiv m).surjective,
    Submodule.map_top, Submodule.range_subtype]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, hD, rfl⟩
  obtain ⟨K, hK, hs⟩ := exists_singularDiagram_symbol D
  refine ⟨symbolEquiv m (classOf K (hK.trans hD)), ⟨_, Submodule.subset_span ⟨K, _, rfl⟩, rfl⟩, ?_⟩
  exact (symbolEquiv_classOf K _).trans hs

/-- Property. Two diagrams with `m` semi-virtual crossings have the same class exactly when their
underlying arrow diagrams are equal in the space of arrow diagrams; real crossings and signs do
not matter. -/
theorem classOf_eq_iff {m : ℕ} (K K' : SingularDiagram) (h : K.semivirtual.card = m)
    (h' : K'.semivirtual.card = m) : classOf K h = classOf K' h' ↔ K.symbol = K'.symbol := by
  rw [← symbolEquiv_classOf K h, ← symbolEquiv_classOf K' h', Subtype.coe_inj,
    (symbolEquiv m).injective.eq_iff]

/-- Property. The resolution of a diagram with `m` semi-virtual crossings does not lie in the step
`m + 1` of the filtration: its class is not zero. -/
theorem classOf_ne_zero {m : ℕ} (K : SingularDiagram) (h : K.semivirtual.card = m) :
    classOf K h ≠ 0 := by
  intro h0
  have h1 := symbolEquiv_classOf K h
  rw [h0, map_zero] at h1
  exact ArrowSpace.of_ne_zero K.arrowDiagram h1.symm

/-- Value. The piece of degree `0` has dimension one: modulo the first step of the filtration every
crossing may be made virtual, so that all long w-knots are equal. -/
theorem finrank_gradedPiece_zero : Module.finrank ℚ (GradedPiece 0) = 1 := by
  have h : ArrowSpace.degreePart 0 = Submodule.span ℚ {ArrowSpace.of ⟨[], by decide⟩} := by
    unfold ArrowSpace.degreePart
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      exact congrArg _ (ArrowDiagram.ext_word (ArrowDiagram.word_eq_nil_of_degree_eq_zero hD))
    · rintro rfl
      exact ⟨_, rfl, rfl⟩
  rw [(symbolEquiv 0).finrank_eq, h]
  exact finrank_span_singleton (ArrowSpace.of_ne_zero _)

/-- Value. The piece of degree `1` has dimension one: the two diagrams with a single arrow are equal
in the space of arrow diagrams, since a kink may be turned over. -/
theorem finrank_gradedPiece_one : Module.finrank ℚ (GradedPiece 1) = 1 := by
  have h : ArrowSpace.degreePart 1 =
      Submodule.span ℚ {ArrowSpace.of ⟨[Sum.inl 0, Sum.inr 0], by decide⟩} := by
    unfold ArrowSpace.degreePart
    congr 1
    ext x
    constructor
    · rintro ⟨D, hD, rfl⟩
      rcases ArrowDiagram.word_of_degree_eq_one hD with e | e
      · exact congrArg _ (ArrowDiagram.ext_word e)
      · rw [ArrowDiagram.ext_word (D := D) (D' := ⟨[Sum.inr 0, Sum.inl 0], by decide⟩) e]
        exact (ArrowSpace.of_eq_of_riPair (by decide)).symm
    · rintro rfl
      exact ⟨_, rfl, rfl⟩
  rw [(symbolEquiv 1).finrank_eq, h]
  exact finrank_span_singleton (ArrowSpace.of_ne_zero _)

end Published2.WKnot.GradedSanity
