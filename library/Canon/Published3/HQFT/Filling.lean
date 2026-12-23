/-
Triangulated cobordisms over a target and their state sums.
-/
import Canon.Published3.HQFT.Trivialization

/-!
# Fillings of X-cobordisms and their state sums

An X-cobordism between trivialized X-surfaces is triangulated, and its map to `X` is described by
elements of the fundamental group on the edges, both as given on the two surfaces.  The state sum of
a graded spherical fusion category is then a linear map between the spaces with the colourings of
the two surfaces as bases.  These maps form the state sum homotopy quantum field theory, after the
passage to the images of the projectors that belong to cylinders.

## Main definitions

* `Published3.XFilling W τ₀ τ₁`: a triangulation with a description of the map that extends the
  trivializations of the two ends of the cobordism `W`.
* `Published3.XFilling.stateSum F φ S`: its state sum, as a matrix.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u v w w' v₁ u₁

namespace Published3

variable {X : Type v} [TopologicalSpace X] {x : X} {W : HQFT.XCobordism.{u} X x 2}

/-- A **filling** of the X-cobordism `W` between X-surfaces with the trivializations `τ₀` and `τ₁`:
a triangulation of `W` of class `C¹` with the signs of its tetrahedra, which are those of the
orientation of `W`, and a characteristic system for it.  The triangulations of the two surfaces are
subcomplexes, with the same order of the vertices of each edge, and on their edges the system is
that of `τ₀` and of `τ₁`.

See more: V. Turaev and A. Virelizier, On 3-dimensional homotopy quantum field theory, I, Section 8
See more: turaev-hqft-dimension-2-group-algebras p.47
Convention: triangulations of class `C¹` instead of skeletons and regular CW-decompositions. -/
structure XFilling (W : HQFT.XCobordism.{u} X x 2) (τ₀ : XTrivialization W.xBase₀)
    (τ₁ : XTrivialization W.xBase₁) extends DefectTQFT.CobordismTriangulation W τ₀.T τ₁.T where
  /-- The triangulation is of class `C¹`. -/
  isOfClass : T.IsOfClass (𝓡∂ 3) 1
  /-- The elements of the fundamental group on the edges. -/
  system : T.complex.toPreAbstractSimplicialComplex.OrdEdge → FundamentalGroup.Concat X x
  /-- They describe the map to `X`. -/
  isCharacteristicSystem : IsCharacteristicSystem T W.charMap W.basepoints system
  /-- On the edges of the incoming surface they are those of its trivialization. -/
  system_incoming : ∀ e d, d.1 = (ι₀ e.1.1, ι₀ e.1.2) → system d = τ₀.system e
  /-- On the edges of the outgoing surface they are those of its trivialization. -/
  system_outgoing : ∀ e d, d.1 = (ι₁ e.1.1, ι₁ e.1.2) → system d = τ₁.system e

variable {τ₀ : XTrivialization W.xBase₀} {τ₁ : XTrivialization W.xBase₁} {G : Type w'} [Group G]
  {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : G → ℕ}

/-- The **state sum** of a filling of an X-cobordism, for representatives `S a i`, `i < n a`, of the
simple objects of a `G`-graded spherical fusion category: a matrix from the colourings of the
incoming surface to those of the outgoing one.  Its entry is the sum, over the colourings of the
filling that restrict to the two given ones, of the products of the evaluations of the tetrahedra
and of the dimensions of the objects on the edges outside the outgoing surface, times the inverse of
the dimension of the component of degree one for every vertex outside the outgoing surface.

The degrees of the edges are given by the paths that the vertices run through in a homotopy as in
`Published3.IsCharacteristicSystem`; with these paths the edges have the holonomies of the system.

See more: turaev-virelizier-3-dimensional-homotopy p.40
See more: kirillov-balsam-turaev-viro-extended-tqft p.17
See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: zero if the `S a i` are not such representatives; `0⁻¹` is `0` if the component of degree one has dimension zero; the skeleton is dual to a triangulation; the weights of the ends are all on the incoming one, not half on each; positive tetrahedra of Barrett and Westbury are negative in `W`. -/
noncomputable def XFilling.stateSum (F : XFilling W τ₀ τ₁) (φ : FundamentalGroup.Concat X x ≃* G)
    (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}) :
    Matrix (τ₁.Colouring φ S) (τ₀.Colouring φ S) k :=
  DefectTQFT.CobordismTriangulation.gradedStateSum (S := S) (φ := φ)
    (F := F.toCobordismTriangulation)
    (ε := fun v =>
      (F.isCharacteristicSystem.choose_spec.1.some.toHomotopy.evalAt (F.T.vertex v)).cast rfl
        (F.isCharacteristicSystem.choose_spec.2.1 v).symm)
    (α₀ := τ₀.holonomy φ) (α₁ := τ₁.holonomy φ)

end Published3
