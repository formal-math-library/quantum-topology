/-
Tests for `Canon.Published2.IntegralHomologySphere.UnitFramedBoundaryLink`.
-/
import Canon.HomologySphere.FiniteType
import Canon.Knot.BoundaryLink.Sanity
import Canon.Knot.UnitFramed.Sanity
import Canon.Manifold3.FiniteType.Sanity
import Canon.Published2.IntegralHomologySphere.UnitFramedBoundaryLink

/-!
# Tests for unit-framed boundary links

* Use: the boundary link filtration is spanned by the alternating sums of these links.
* Examples: the trivial link of the 3-sphere with any number of components and any signs, the great
  circle with framing `1` and with framing `-1`, and the trefoil with either framing.
* Non-examples: the great circle with another framing; the Hopf link with framings `1` or `-1`,
  whose components do not bound disjoint surfaces.
* Properties: sublinks of a unit-framed boundary link are unit-framed boundary links, different
  components have linking number zero, and every boundary link of a homology sphere has a unit
  framing with any given signs.
-/

namespace Published2.IntegralHomologySphere.UnitFramedSanity

open scoped Manifold ContDiff
open Manifold3 Metric

section Links

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The definition in full: there are disjoint Seifert surfaces of the components, and each
component has framing `1` or framing `-1`. -/
theorem isUnitFramedBoundaryLink_iff (T : Knot.Tube L) :
    IsUnitFramedBoundaryLink T ↔
      (∃ F : Fin n → Set M, (∀ i, Knot.IsSeifertSurface (L.component i) (F i)) ∧
        ∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
      ∀ i, T.HasFraming i 1 ∨ T.HasFraming i (-1) :=
  and_congr Iff.rfl (Knot.UnitFramedSanity.hasUnitFraming_iff T)

/-- A sublink of a unit-framed boundary link is a unit-framed boundary link. -/
theorem IsUnitFramedBoundaryLink.sublink {T : Knot.Tube L} (h : IsUnitFramedBoundaryLink T) {m : ℕ}
    (f : Fin m ↪ Fin n) : IsUnitFramedBoundaryLink (T.sublink f) :=
  ⟨FiniteTypeSanity.isBoundaryLink_sublink f h.1,
    Knot.UnitFramedSanity.hasUnitFraming_sublink T f h.2⟩

/-- A unit-framed boundary link of an integral homology sphere is algebraically split: different
components have linking number zero. -/
theorem IsUnitFramedBoundaryLink.isAlgebraicallySplit (hM : IsIntegralHomologySphere (𝓡 3) M)
    {T : Knot.Tube L} (h : IsUnitFramedBoundaryLink T) : IsAlgebraicallySplit L :=
  FiniteTypeSanity.isAlgebraicallySplit_of_isBoundaryLink hM h.1

/-- In an integral homology sphere every boundary link can be framed so that it is a unit-framed
boundary link, with any given sign on each component: a tube around it has a suitable twist. -/
theorem exists_isUnitFramedBoundaryLink (hM : IsIntegralHomologySphere (𝓡 3) M)
    (hL : L.IsBoundaryLink) (T : Knot.Tube L) (ε : Fin n → ℤˣ) :
    ∃ k : Fin n → ℤ, IsUnitFramedBoundaryLink (T.twist k) ∧
      ∀ i, (T.twist k).HasFraming i (ε i) := by
  obtain ⟨k, hk, h⟩ :=
    Knot.UnitFramedSanity.exists_twist_hasUnitFraming_of_isIntegralHomologySphere hM T ε
  exact ⟨k, ⟨hL, hk⟩, h⟩

end Links

/-- The boundary link filtration of the module of integral homology spheres is spanned by the
alternating sums of the unit-framed boundary links. -/
theorem boundaryLinkFiltration_eq_span (R : Type*) [CommRing R] (d : ℕ) :
    HomologySphere.boundaryLinkFiltration R d =
      Submodule.span R {x | ∃ (M : BordismB.ClosedOrientedManifold 3)
        (L : Knot.Link (𝓡 3) M.carrier d) (T : Knot.Tube L),
        IsIntegralHomologySphere (𝓡 3) M.carrier ∧ IsUnitFramedBoundaryLink T ∧
          HomologySphere.IsAlternatingSum R T x} := by
  simp only [IsUnitFramedBoundaryLink, and_assoc]
  rfl

/-- The great circle of the 3-sphere, framed by the tube with `k` twists, is a unit-framed boundary
link exactly for `k = 1` and `k = -1`. -/
theorem isUnitFramedBoundaryLink_greatCircle_iff (k : ℤ) :
    IsUnitFramedBoundaryLink (Knot.SphereTube.tube k) ↔ k = 1 ∨ k = -1 := by
  rw [IsUnitFramedBoundaryLink, Knot.UnitFramedSanity.hasUnitFraming_tube_iff]
  exact and_iff_right (Knot.BoundaryLinkSanity.isBoundary_knot_sphere _)

/-- The trefoil of the 3-sphere is a unit-framed boundary link with the framing `1`, given by the
tube with `-5` twists, and with the framing `-1`, given by the tube with `-7` twists, and with no
other framing. -/
theorem isUnitFramedBoundaryLink_trefoil_iff (k : ℤ) :
    IsUnitFramedBoundaryLink (Knot.TorusKnotTube.tube 2 3 (by decide) k) ↔ k = -5 ∨ k = -7 := by
  rw [IsUnitFramedBoundaryLink, Knot.UnitFramedSanity.hasUnitFraming_trefoil_iff]
  exact and_iff_right FiniteTypeSanity.isBoundaryLink_trefoil

/-- The trivial link with `n` components in the 3-sphere is a unit-framed boundary link for any
choice of the signs of the framings. -/
theorem exists_isUnitFramedBoundaryLink_unlink (n : ℕ) (ε : Fin n → ℤˣ) :
    ∃ T : Knot.Tube (Knot.unlink n).toSphere, IsUnitFramedBoundaryLink T ∧
      ∀ i, T.HasFraming i (ε i) := by
  obtain ⟨T, hT, hf⟩ := Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq
    (Knot.unlink n).toSphere fun i => (ε i : ℤ)
  have h : ∀ i, T.HasFraming i (ε i) := fun i => (T.hasFraming_iff_corePair hT i _).2 (hf i)
  exact ⟨T, ⟨(Knot.BoundaryLinkSanity.isIntegralHomologySphere_and_isBoundary_unlink_toSphere n).2,
    ε, h⟩, h⟩

/-- The Hopf link is no unit-framed boundary link, although it has unit framings: its components
are linked, so they bound no disjoint surfaces. -/
theorem not_isUnitFramedBoundaryLink_hopf :
    (∃ T : Knot.Tube ((Knot.SphereTube.tube 1).corePair 0), T.HasUnitFraming) ∧
      ∀ T : Knot.Tube ((Knot.SphereTube.tube 1).corePair 0), ¬IsUnitFramedBoundaryLink T := by
  obtain ⟨T, -, hT⟩ := FiniteTypeSanity.exists_tube_hopf_hasFraming 1
  exact ⟨⟨T, fun _ => 1, hT⟩, fun _ h => FiniteTypeSanity.not_isBoundaryLink_hopf h.1⟩

end Published2.IntegralHomologySphere.UnitFramedSanity
