/-
The conjugacy problem in mapping class groups of surfaces: statement.
-/
import Canon.Manifold3.SphereRecognition
import Canon.Surface.ExtendedMappingClassGroup
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation
import Canon.Triangulation.PLEncoding
import Mathlib.Algebra.Group.Conj
import Mathlib.Computability.Partrec

/-!
# The conjugacy problem in mapping class groups

A surface is given by a finite simplicial complex, written as a number and a list of simplices
(`Manifold3.tetrahedraSpace`), and a homeomorphism by two rational subdivisions with one list of
simplices (`PLEncoding.IsEncodingOf`).

* `Surface.exists_algorithm_isConj_mappingClass`: Hemion, conjugacy of mapping classes is
  decidable.
-/

namespace Surface

open Homeomorph

/-- Hemion: let `c` write a finite simplicial complex whose space `F` is a compact, connected,
orientable surface, possibly with boundary.  Every self-homeomorphism of `F` is isotopic to one
that is encoded by two rational subdivisions and an isomorphism between them, and there is an
algorithm that, given `c` and encodings of two homeomorphisms `f` and `g`, halts and answers
whether their classes are conjugate in the group of all self-homeomorphisms of `F` modulo
isotopy, that is, whether `h ∘ f ∘ h⁻¹` is isotopic to `g` for some homeomorphism `h`.

Convention: an algorithm is a partial recursive function of the encodings; YES is `true`; orientation-reversing homeomorphisms are included and isotopies may move the boundary; the space of a finite list of simplices is compact, so compactness is not repeated.

Catalogue: qt-thm-w-hemion-s-solution-of-the-conjugacy-problem-in-su
First proved or stated (we believe): Hemion (1979), On the classification of homeomorphisms of 2-manifolds and the classification of 3-manifolds. -/
theorem exists_algorithm_isConj_mappingClass :
    (∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 2 (Manifold3.tetrahedraSpace c) →
      ConnectedSpace (Manifold3.tetrahedraSpace c) →
      Nonempty (TopManifold.Orientation 2 (Manifold3.tetrahedraSpace c)) →
      ∀ h : Manifold3.tetrahedraSpace c ≃ₜ Manifold3.tetrahedraSpace c, ∃ e f,
        PLEncoding.IsEncodingOf c e f ∧ MappingClassGroup.mk f = MappingClassGroup.mk h) ∧
    ∃ A : (ℕ × List (List ℕ)) × (List (List ℕ) × List (List ℕ) × List (List ℕ)) ×
        (List (List ℕ) × List (List ℕ) × List (List ℕ)) →. Bool, Partrec A ∧
      ∀ c : ℕ × List (List ℕ), TopManifold.IsTopologicalManifold 2 (Manifold3.tetrahedraSpace c) →
        ConnectedSpace (Manifold3.tetrahedraSpace c) →
        Nonempty (TopManifold.Orientation 2 (Manifold3.tetrahedraSpace c)) →
        ∀ ef eg, ∀ f g : Manifold3.tetrahedraSpace c ≃ₜ Manifold3.tetrahedraSpace c,
          PLEncoding.IsEncodingOf c ef f → PLEncoding.IsEncodingOf c eg g →
          ∃ b : Bool, b ∈ A (c, ef, eg) ∧
            (b = true ↔ IsConj (MappingClassGroup.mk f) (MappingClassGroup.mk g)) :=
  sorry

end Surface
