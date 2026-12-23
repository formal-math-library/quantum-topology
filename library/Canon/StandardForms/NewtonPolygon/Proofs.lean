/-
Proof of the boundary slope theorem for the Newton polygon, with the surface of an ideal point.
-/
import Canon.Bridge.Proofs.QHolonomic.Common
import Canon.StandardForms.NewtonPolygon.Proofs.AssociatedSurface
import Canon.StandardForms.NewtonPolygon.Proofs.Component
import Canon.StandardForms.NewtonPolygon.Statements

/-!
# Boundary slopes from the Newton polygon, with the surface of an ideal point: proof
-/

open scoped Manifold ContDiff
open MvPolynomial

namespace StandardForms.NewtonPolygon

/-- **Boundary slopes from the Newton polygon of the A-polynomial.**

Route: as Cooper, Culler, Gillet, Long and Shalen (1994), Theorem 3.4, and Culler and Shalen
(1983), §2.  A polynomial exists by `Knot.exists_isAPolynomial_X_sub_one_mul`, and the
A-polynomial of the knot is that of the peripheral elements of the exterior by
`Knot.isAPolynomial_iff` and the homotopy equivalence of the exterior with the complement.  A side
gives a place of an irreducible factor at which its monomials dominate, lifted to an ideal point
of a curve of representations triangular on the peripheral elements, whose peripheral classes of
regular trace are those of the slope, by `exists_idealPoint_of_isNewtonSide`; the component of
the zero locus in the torus under the curve and the image of the ideal point on it are
`exists_torusComponent`, the two combined in `exists_imagePlace_of_isNewtonSide`.  The reduced
surface of the action on the tree, its component through a point of the torus, the orientation of the
component and the isotopy of its boundary curves to straight ones are `exists_associatedComponent`.
Departures: the curve lies among representations triangular on the peripheral group instead of
among characters, the point of characters serving only as a tool for the surface, and the isotopy
of torus curves of one class is proved, by nested Jordan curves, instead of quoted. -/
theorem exists_idealPoint_component_hasBoundarySlope_of_isNewtonSide_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Knot.Tube K) (hT : T.IsZeroFramed)
    (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) (b : ↥T.exterior)
    (μ ℓ : FundamentalGroup ↥T.exterior b)
    (hμℓ : ∃ ι : C(↥T.exterior, ↥K.complement),
      (∀ z : ↥T.exterior,
        ((ι z : ↥K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = z) ∧
      Knot.IsPeripheralPair K (FundamentalGroup.map ι b μ) (FundamentalGroup.map ι b ℓ)) :
    (∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((X 0 - 1) * A)) ∧
      ∀ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K ((X 0 - 1) * A) →
        ∀ u v : ℤ × ℤ, A.IsNewtonSide u v →
          ∃ (D : AlgebraicSet.Curve
              (CharacterVariety.coordinateRing (FundamentalGroup ↥T.exterior b)))
            (L₀ : AlgebraicSet.Curve (torusZeroLocus A).regularFunctions)
            (y : AlgebraicSet.Place ℂ D.functionField)
            (x₀ : AlgebraicSet.Place ℂ L₀.functionField)
            (S F : Set ↥T.exterior) (p q : ℤ),
            (L₀.carrier ∈ AlgebraicSet.irreducibleComponents (torusZeroLocus A).regularFunctions ∧
              MapsDominantlyOnto ℓ μ D L₀) ∧
            (D.IsIdealPoint y ∧ IsImagePlace ℓ μ D y L₀ x₀ ∧ L₀.IsIdealPoint x₀) ∧
            (let l := (CharacterVariety.curveTautologicalRep D ℓ).1 0 0
              let m := (CharacterVariety.curveTautologicalRep D μ).1 0 0
              let plane := fun e : Fin 2 →₀ ℕ => (((e 0 : ℝ), (e 1 : ℝ)) : ℝ × ℝ)
              let side := fun u v : ℤ × ℤ =>
                segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) (((v.1 : ℝ), (v.2 : ℝ)) : ℝ × ℝ)
              (∀ e, IsDominantExponent y.ring A l m e ↔ e ∈ A.support ∧ plane e ∈ side u v) ∧
                ∀ u' v' : ℤ × ℤ, A.IsNewtonSide u' v' →
                  (∀ e, IsDominantExponent y.ring A l m e → plane e ∈ side u' v') →
                    side u' v' = side u v) ∧
            (Manifold3.IsEssentialSystem S ∧
              Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) b
                (CharacterVariety.curveTautologicalRep D) S) ∧
            ((∃ x ∈ S, (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 ∧
                F = connectedComponentIn S x) ∧
              IsConnected F ∧ TopManifold.IsProperSubmanifold 3 2 F ∧
              (∃ (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) 1 F),
                Manifold.IsOrientableB (𝓡∂ 2) F) ∧
              Manifold3.IsIncompressible F ∧ Manifold3.IsPi1Injective F ∧
              ¬ Manifold3.IsBoundaryParallel F) ∧
            T.HasBoundarySlope (Manifold.sphereOrientation 3) F p q ∧
            IsCoprime p q ∧ Slope.ofSegment (0, 0) (q, p) = Slope.ofSegment u v ∧
            ∀ x ∈ Subtype.val '' F ∩ T.boundaryTorus 0,
              Surface.IsotopicB (X := ↥(T.boundaryTorus 0))
                (Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' F ∩ T.boundaryTorus 0) x)
                (Subtype.val ⁻¹'
                  Set.range fun t : ℝ => T 0 (q * t, Complex.exp (p * t * Complex.I))) := by
  obtain ⟨ι, hι, hp⟩ := hμℓ
  refine ⟨Knot.exists_isAPolynomial_X_sub_one_mul K, fun A hA u v hside => ?_⟩
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have : Group.FG (FundamentalGroup ↥T.exterior b) := by
    refine T.exists_exteriorAtlas.elim fun cs hM => ?_
    exact Canon.fundamentalGroup_fg_of_isCompact (𝓡∂ 3) b
  have hA' : IsAPolynomial (FundamentalGroup ↥T.exterior b) ℓ μ ((X 0 - 1) * A) := by
    have h := (Knot.isAPolynomial_iff hp).1 hA
    obtain rfl : ι = T.exteriorHomotopyEquiv.toFun :=
      ContinuousMap.ext fun z => Subtype.ext (hι z)
    rw [← FundamentalGroup.mulEquivOfHomotopyEquiv_apply,
      ← FundamentalGroup.mulEquivOfHomotopyEquiv_apply] at h
    exact (IsAPolynomial.mulEquiv_iff _).1 h
  refine (exists_imagePlace_of_isNewtonSide hA' (dvd_mul_left A _) hside).elim fun D h =>
    h.elim fun L₀ h => h.elim fun y h => h.elim fun x h => h.elim fun p h => h.elim fun q h => ?_
  have hmap := h.1
  have hy := h.2.1
  have hdom := h.2.2.1
  have hpq := h.2.2.2.1
  have hslope := h.2.2.2.2.1
  have hreg := h.2.2.2.2.2
  refine (exists_associatedComponent T hT hT' b μ ℓ ⟨ι, hι, hp⟩ D y hy.1 hpq hreg).elim
    fun S hS => hS.elim fun F hSF => ?_
  exact ⟨D, L₀, y, x, S, F, p, q, hmap, hy, hdom, hSF.1, hSF.2.1, hSF.2.2.1, hpq, hslope,
    hSF.2.2.2⟩

end StandardForms.NewtonPolygon
