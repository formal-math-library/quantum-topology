/-
Tests for extended diffeomorphisms: the identity, composites and the other sign.
-/
import Canon.Lemmas.ComplementaryLemmas.TetrahedronCap.Cylinder
import Canon.Lemmas.ComplementaryLemmas.TetrahedronCap.TriangleSign

/-!
# Tests for extended diffeomorphisms

On the boundary of a tetrahedron, capped by a ball, the identity is an extended diffeomorphism: the
4-manifold is a 4-simplex. It is none with the sign that belongs to gluings. The homeomorphisms
beneath two extended diffeomorphisms have a composite that preserves orientation.
-/

noncomputable section

namespace ComplementaryLemmas.TetrahedronCap

open scoped Classical

/-- The identity of the capped sphere is an extended diffeomorphism. -/
theorem exists_extendedDiffeomorphism_eq_refl :
    ∃ φ : surface.ExtendedDiffeomorphism surface, φ.toHomeomorph = Homeomorph.refl _ :=
  ⟨identity, rfl⟩

/-- No datum for a gluing of 3-manifolds along the capped sphere has the identity beneath it. -/
theorem not_exists_cylinderBordism_neg_one_eq_refl :
    ¬ ∃ φ : surface.CylinderBordism surface (-1), φ.toHomeomorph = Homeomorph.refl _ :=
  fun ⟨φ, h⟩ => toHomeomorph_ne_refl φ h

/-- The homeomorphisms beneath two extended diffeomorphisms have a composite that preserves
orientation. -/
theorem mapsOrientation_trans {Y₁ Y₂ Y₃ : ProvisionalExtendedSurface}
    (φ : Y₁.ExtendedDiffeomorphism Y₂) (ψ : Y₂.ExtendedDiffeomorphism Y₃) :
    Y₁.pl.MapsOrientation Y₁.orientation Y₃.pl Y₃.orientation 1
      ⟨φ.toHomeomorph.trans ψ.toHomeomorph, (φ.toHomeomorph.trans ψ.toHomeomorph).continuous⟩ := by
  intro c hc
  obtain ⟨c', hc', h⟩ := φ.mapsOrientation c hc
  obtain ⟨c'', hc'', h'⟩ := ψ.mapsOrientation c' hc'
  refine ⟨c'', hc'', .trans (h.lift
    (fun d => (⟨ψ.toHomeomorph, ψ.toHomeomorph.continuous⟩ : C(_, _)).comp d) ?_) h'⟩
  rintro a b ⟨H, he, h0, h1⟩
  exact ⟨(⟨ψ.toHomeomorph, ψ.toHomeomorph.continuous⟩ : C(_, _)).comp H,
    fun t => ψ.toHomeomorph.isEmbedding.comp (he t), fun x => congrArg ψ.toHomeomorph (h0 x),
    fun x => congrArg ψ.toHomeomorph (h1 x)⟩

end ComplementaryLemmas.TetrahedronCap

end
