/-
Every mapping class of a listed surface has an encoded representative.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.Piecewise
import Canon.Surface.ConjugacyProblem.Proofs.Encoded.RationalPL

/-!
# Encoded representatives of mapping classes

A homeomorphism of a listed surface is isotopic to a piecewise affine one, and that one to one
given by two rational subdivisions with one list of simplices.

## Main results

* `NormalSurfaces.Conjugacy.exists_isEncodingOf_mk_eq`.
-/

open Homeomorph Manifold3

namespace NormalSurfaces.Conjugacy

/-- **Every mapping class of a listed surface has an encoded representative.** -/
theorem exists_isEncodingOf_mk_eq {c : ℕ × List (List ℕ)}
    (hM : TopManifold.IsTopologicalManifold 2 (tetrahedraSpace c))
    (h : tetrahedraSpace c ≃ₜ tetrahedraSpace c) :
    ∃ e f, PLEncoding.IsEncodingOf c e f ∧ MappingClassGroup.mk f = MappingClassGroup.mk h := by
  obtain ⟨f, τ, hf, hτ, hτf⟩ := exists_isPiecewiseAffineOn_isotopic hM h
  obtain ⟨e, g, he, hg⟩ := exists_isEncodingOf_of_isPiecewiseAffineOn hτ hτf
  exact ⟨e, g, he, hg.trans (mk_eq_mk_iff_isotopicThrough.2 hf)⟩

end NormalSurfaces.Conjugacy
