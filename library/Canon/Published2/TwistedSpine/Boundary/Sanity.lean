/-
Tests for the boundary maps of the dual spine with twisted coefficients.
-/
import Canon.Lemmas.Links2.TwistedSpine.Ball
import Canon.Lemmas.Links2.TwistedSpine.FigureEight
import Canon.Lemmas.Links2.TwistedSpine.LocalSystem
import Canon.Lemmas.Links2.TwistedSpine.Wedges
import Canon.Published2.TwistedSpine.Boundary

/-!
# Tests for the dual spine with twisted coefficients

* Every local system on a triangulated space restricts to the dual spine.
* The chains on the discs have one copy of the fibre for each edge of the triangulation.
* For the figure-eight knot the boundary map from the discs is injective, for a monodromy `u` in a
  field, exactly if `u` is no root of the Alexander polynomial `t² - 3t + 1`.
* On the dual spine of a triangulation of the ball all coefficients are constant, and the homology
  is that of a point.
* For an oriented ideal triangulation and coefficients in `ℂ³` the boundary maps are those of the
  library.
-/

namespace Published2.TwistedSpine.BoundarySanity

universe u v w

open Matrix TuraevViro TuraevViro.IdealExamples TuraevViro.GluedTetrahedra

section General

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M} {R : Type v} [Ring R]
  {V : T.Tet → Type w} [∀ t, AddCommGroup (V t)] [∀ t, Module R (V t)] (A : Coefficients T R V)

/-- Property. The boundary of a boundary is zero. -/
theorem faceBoundary_comp_edgeBoundary : faceBoundary A ∘ₗ edgeBoundary A = 0 :=
  LinearMap.ext (faceBoundary_edgeBoundary A)

/-- Property. There is one copy of the fibre for each edge of the triangulation: a chain on the
discs is given by its coefficients at one sheet `r e` for each edge `e`, and these are arbitrary. -/
theorem bijective_sheets (r : T.Edge → Sheet T) (hr : ∀ e, (r e).edge = e) :
    Function.Bijective fun (Y : edgeChains A.transport) (e : T.Edge) =>
      Y.1 (r e).1.1 (r e).1.2.1 (r e).1.2.2 :=
  (edgeChainsEquiv A r hr).bijective

end General

/-- Example. A system of local coefficients `L` on a triangulated space restricts to the dual spine:
the fibres are those over the centres of the tetrahedra, and the transport through a face is the one
along the path through it. -/
theorem exists_coefficients_of_localSystem {M : Type u} [TopologicalSpace M] (T : GluedTetrahedra M)
    {R : Type v} [CommRing R] (L : LocalCoefficients.LocalSystem.{u, v, w} R M) :
    ∃ A : Coefficients T R fun t => L.obj ⟨T.centre t⟩, ∀ f x,
      A.transport f x = (L.map (FundamentalGroupoid.fromPath (.mk (T.crossingPath f)))).hom x :=
  ⟨ofLocalSystem T L, fun _ _ => rfl⟩

/-- Example (figure-eight knot). The first homology group of the complement is infinite cyclic, and
a number `u ≠ 0` of a field gives coefficients of rank one with monodromy `u`.  The boundary map
from the two discs is injective exactly if `u` is no root of the Alexander polynomial `t² - 3t + 1`
of the knot. -/
theorem injective_edgeBoundary_figureEight_iff {K : Type} [Field K] (u : Kˣ) :
    Function.Injective (edgeBoundary (figureEightCoefficients u)) ↔
      (u : K) ^ 2 - 3 * u + 1 ≠ 0 :=
  TwistedSpine.injective_edgeBoundary_figureEight_iff u

/-- Link. For an oriented ideal triangulation and coefficients in `ℂ³`, the transports being given
by matrices `B` at the sides, these are the boundary maps by which the library computes the adjoint
torsion of a hyperbolic manifold: a wedge of a tetrahedron, an even ordering of its vertices, stands
for the sheet between the sides opposite to its last two vertices. -/
theorem boundary_eq_library {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}
    (h : T.IsOrientedIdeal) (A : Coefficients T ℂ fun _ => Fin 3 → ℂ)
    (B : T.Tet → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ)
    (h₁ : ∀ f x, B (T.side (f, false)).1 (T.side (f, false)).2 *ᵥ x = A.transport f x)
    (h₂ : ∀ f x, B (T.side (f, true)).1 (T.side (f, true)).2 *ᵥ x = (A.transport f).symm x) :
    (∀ X, faceBoundary A X = T.spineBoundaryOne B X) ∧
      ∀ Y : edgeChains (T := T) (V := fun _ => Fin 3 → ℂ) A.transport,
        T.IsParallelSection h B (fun s => Y.1 s.1 (s.2.1 3) (s.2.1 2)) ∧
          edgeBoundary A Y = T.spineBoundaryTwo fun s => Y.1 s.1 (s.2.1 3) (s.2.1 2) :=
  ⟨faceBoundary_eq_spineBoundaryOne A h₁, fun Y =>
    ⟨isParallelSection_edgeChain A h₁ h h₂ Y, edgeBoundary_eq_spineBoundaryTwo A Y⟩⟩

section Ball

/-- Property (simply connected example). One tetrahedron with its sides glued in two pairs is a
ball, its ideal vertices forming the boundary sphere.  All coefficients on its dual spine are
constant. -/
theorem transport_ball (V : Type) [AddCommGroup V] (A : Coefficients SphereCusp.gluing ℤ fun _ => V)
    (f : Fin 2) (v : V) : A.transport f v = v :=
  TwistedSpine.transport_ball A f v

/-- Property. The dual spine of this triangulation of a ball has one vertex, so its two edges are
loops and have boundary zero. -/
theorem faceBoundary_ball (V : Type) [AddCommGroup V]
    (A : Coefficients SphereCusp.gluing ℤ fun _ => V) : faceBoundary A = 0 :=
  TwistedSpine.faceBoundary_ball A

/-- Property. The boundary map from the two discs of this spine of a ball to its two loops is
bijective: the first and the second homology group of a ball vanish. -/
theorem bijective_edgeBoundary_ball (V : Type) [AddCommGroup V]
    (A : Coefficients SphereCusp.gluing ℤ fun _ => V) : Function.Bijective (edgeBoundary A) :=
  TwistedSpine.bijective_edgeBoundary_ball A

end Ball

end Published2.TwistedSpine.BoundarySanity
