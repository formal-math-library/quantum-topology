/-
The hyperbolic shadow of a representation of the polynomial core.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Hyperbolic.ShearBend
import Canon.QuantumTeichmuller.CoreRepresentation
import Canon.QuantumTeichmuller.CuspElements
import Mathlib.Data.Complex.Basic

/-!
# The hyperbolic shadow

An equivariant map `z` from the cusps to the sphere at infinity of hyperbolic space is an
enhancement of a homomorphism `r` to `PSL(2, ℂ)`.  When it separates the two ends of every edge
of an ideal triangulation it gives a pleated surface with that pleating locus, whose exponential
shear-bend parameters are cross-ratios of the lifted squares.  For a representation of the polynomial core, the enhanced homomorphism is its
hyperbolic shadow when, for every triangulation, the
`N`-th powers of the generators act by these parameters.

## Main definitions

* `FareySet.IdealTriangulation.IsShearBendCoordinates T r z x`: the numbers `x` are the exponential
  shear-bend parameters along `T` of the enhanced homomorphism `(r, z)`.
* `FareySet.CoreRepresentation.IsHyperbolicShadow N ρ r z`: the enhanced homomorphism `(r, z)`
  is the hyperbolic shadow of `ρ`.
* `FareySet.CoreRepresentation.IsCusped ρ`: the elements of the punctures and of the surface act
  as the identity.
-/

open scoped MatrixGroups

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- The numbers `x` are the *exponential shear-bend parameters* along the ideal triangulation
`T` of the pleated surface with holonomy `r` that sends every cusp `c` to the point `z c` at infinity.
The map `z` is equivariant for `r`.  The two
ends of every lifted edge go to different points, so that every lifted face is an ideal
triangle.  For a lifted square `v₁ v₂ v₃ v₄`, counterclockwise, with diagonal `v₂ v₄` over the
edge `i`, the diagonal directed from `v₂` to `v₄` has `v₁` on its left and `v₃` on its right,
and `x i = -(zl - z₊) (zr - z₋) / ((zl - z₋) (zr - z₊))` for the images `zl`, `zr`, `z₋`, `z₊`
of `v₁`, `v₃`, `v₂`, `v₄`.

See more: bonahon-liu-quantum-teichmuller-representations p.29
Convention: the pleated surface is given by the points at infinity of the cusps, which determine it up to an equivariant isotopy; there is a number for every inner edge and none for a boundary edge. -/
def IsShearBendCoordinates (T : IdealTriangulation G p cusp ι)
    (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (z : C → OnePoint ℂ)
    (x : {i : ι // T.IsInnerEdge i} → ℂ) : Prop :=
  (∀ (g : G) (c : C), z (g • c) = Hyperbolic.pslBoundary (r g) (z c)) ∧
  (∀ a b : C, T.IsEdge s(a, b) → z a ≠ z b) ∧
    ∀ (i : {i : ι // T.IsInnerEdge i}) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some i.1 →
        x i = Hyperbolic.shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃)

end IdealTriangulation

namespace CoreRepresentation

open IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ℂˣ} {V : Type*}
  [AddCommGroup V] [Module ℂ V]

/-- The enhanced homomorphism `(r, z)` is the *hyperbolic shadow* of the representation `ρ` of
the polynomial core, at a root of unity of order `N`: the cusp map `z` is equivariant for `r`,
and along every ideal triangulation `T` the exponential shear-bend parameters `x` of `(r, z)`
satisfy `ρ.hom T (X i) ^ N = x i • 1` for every generator `X i`.

See more: bonahon-liu-quantum-teichmuller-representations p.31 ; bonahon-liu-quantum-teichmuller-representations p.30 ; bonahon-liu-quantum-teichmuller-representations p.4
Convention: the enhanced homomorphism is `r` on the deck group `G` and a point `z c` per cusp `c`, a cusp standing for the peripheral subgroup fixing it, which then fixes that point by equivariance; `N` and the unit are arbitrary, the source's `q` a primitive `N`-th root of `(-1) ^ (N + 1)`, `ρ` irreducible. -/
def IsHyperbolicShadow (N : ℕ) (ρ : CoreRepresentation G p cusp ι κ V)
    (r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (z : C → OnePoint ℂ) : Prop :=
  (∀ (g : G) (c : C), z (g • c) = Hyperbolic.pslBoundary (r g) (z c)) ∧
    ∀ T : IdealTriangulation G p cusp ι, ∃ x, T.IsShearBendCoordinates r z x ∧
      ∀ i : {i : ι // T.IsInnerEdge i},
        ρ.hom T (InnerChekhovFock.gen κ T i.1 i.2) ^ N = x i • 1

/-- The representation `ρ` of the polynomial core is *cusped*: in every triangulation the elements
of all the punctures and the element of the surface act as the identity, so that `ρ` induces a
representation of the quantum cusped Teichmüller space.

See more: bonahon-liu-quantum-teichmuller-representations p.35
Convention: the condition is on the central elements alone; irreducibility, finite dimension and the shadow are conditions of their own, stated where a theorem needs them. -/
def IsCusped (ρ : CoreRepresentation G p cusp ι κ V) : Prop :=
  ∀ T : IdealTriangulation G p cusp ι,
    (∀ c : C, ρ.hom T (T.cuspElement κ c) = 1) ∧ ρ.hom T (T.surfaceElement κ) = 1

end CoreRepresentation

end FareySet
