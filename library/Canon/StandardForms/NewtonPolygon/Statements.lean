/-
Sides of the Newton polygon of the A-polynomial, ideal points and boundary slopes.
-/
import Canon.APolynomial
import Canon.Algebra.NewtonPolygon
import Canon.Algebra.Slope
import Canon.BruhatTits.Tree
import Canon.CharacterVariety.IdealPoint
import Canon.Knot.PeripheralPair
import Canon.Manifold.Orientation
import Canon.Manifold3.EssentialSystem
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TreeAction
import Canon.Slope.BoundarySlope
import Canon.StandardForms.NewtonPolygon.EigenvalueMap
import Canon.Surface.Multicurve

/-!
# Boundary slopes from the Newton polygon, with the surface of an ideal point

The theorem of Cooper, Culler, Gillet, Long and Shalen for the A-polynomial of a knot without the
factor `l - 1`: each side of its Newton polygon comes from an ideal point of a curve of
representations, and a component of a surface associated to that point has the slope of the side.
-/

open scoped Manifold
open MvPolynomial

namespace StandardForms.NewtonPolygon

/-- **Boundary slopes from the Newton polygon of the A-polynomial.**  Let `K` be a knot in the
3-sphere with exterior `M`, cut out by a zero-framed tube `T` that preserves orientation, and
let `μ`, `ℓ` in `π₁(M, b)` go to a meridian and the longitude of `K` under the inclusion in the
complement.  There is a polynomial `A` such that `(X 0 - 1) * A` is an A-polynomial of `K`, and
for every such `A` and every side of its Newton polygon, from `u` to `v`, the following exist.

* An irreducible curve `D` of representations and an irreducible component `L₀` of the zero
  locus of `A` in the torus such that the eigenvalue map, `ρ ↦` (eigenvalue of `ρ(ℓ)`, eigenvalue
  of `ρ(μ)`) on their common eigenvector `(1, 0)`, is defined on `D` and maps it dominantly to
  `L₀`.
* An ideal point `y` of `D` whose image `x₀` is an ideal point of the smooth projective model of
  `L₀`.  The dominant monomials of `A` at `y` are exactly those that occur in `A` and have their
  exponents on the side, and no other side contains all of them.
* A surface `S` associated to the action of `π₁(M, b)` on the tree of `y`, and a component `F` of
  `S` that meets the boundary torus: connected, properly embedded, orientable, incompressible,
  injective on fundamental groups and not parallel into the boundary.  Its boundary is not
  empty, and each boundary curve is isotopic in the torus to the curve that runs `p` times along
  the meridian and `q` times along the longitude, where `p` and `q` are coprime and `p / q` is the
  slope of the side.

Every tame knot is equivalent to a smooth one.  The eigenvalues are units, so the zero locus of `A`
and its ideal points are taken in the torus `(ℂˣ)²`.  A surface is associated to the action in the
sense of Culler and Shalen.

Catalogue: qt-thm-w-std-newton-polygon-of-the-a-polynomial-detects-boundary-slopes
See more: gukov-a-polynomial p.20
Convention: tame knots are smooth; `X 0` = l horizontal, `X 1` = m; zero loci, ideal points in (ℂˣ)²; common eigenvector conjugated to (1,0); associated surface: essential with fixed vertices and edges; orientable: has an oriented C¹ structure; curves unoriented, isotopic via embeddings in the torus. -/
theorem exists_idealPoint_component_hasBoundarySlope_of_isNewtonSide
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
                  Set.range fun t : ℝ => T 0 (q * t, Complex.exp (p * t * Complex.I))) :=
  sorry

end StandardForms.NewtonPolygon
