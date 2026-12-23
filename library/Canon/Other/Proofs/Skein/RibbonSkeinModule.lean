import Canon.Other.Proofs.QuantumInvariant.Evaluation
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph
import Canon.Other.Proofs.Skein.RibbonDrawing
import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The skein module of a ribbon category

For an oriented three-manifold and a ribbon category linear over a commutative ring, the skein
module is the free module on isotopy classes of closed coloured ribbon graphs modulo the kernels
of the evaluation of ribbon graphs in all embedded cubes.

## Main definitions

* `Canon.Skein.ribbonRelations`: the relations;
* `Canon.RibbonSkeinModule`, `Canon.RibbonSkeinModule.mk`: the module and the class of a graph.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory

namespace Canon

universe w v u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (o : ManifoldOrientation I M) (R : Type w) [CommRing R]
  (V : Type u) [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Skein

variable {V}

/-- The graph is the picture `K` outside the image of the closed cube and the image of the
picture `P` inside it, and its ribbons cross the top and the bottom of the cube transversally. -/
def GraphAgreesWith (φ : EuclideanSpace ℝ (Fin 3) → M)
    (K : RibbonPicture V (CouponColour V) I M) (P : SpacePicture V (CouponColour V))
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) : Prop :=
  Disjoint K.points (φ '' closedBox) ∧ RibbonPicture.ofGraph T.1 = K.union (P.map φ) ∧
    ∀ d ∈ P.ribbons, |d.framed.proj 1| = 1 → coord 1 d.direction ≠ 0

variable (V) [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

/-- The skein relations of a ribbon category: combinations of graphs that are equal outside the
image of the closed cube under an orientation preserving embedding of space, cross its boundary
only in ribbons transverse to the top and bottom, and inside it are drawings of diagrams whose
combination with the same coefficients evaluates to zero.


-/
def ribbonRelations :
    Submodule R
      (Quotient (ClosedEmbeddedRibbonGraph.isotopySetoid V (CouponColour V) I M) →₀ R) :=
  Submodule.span R {x | ∃ (φ : EuclideanSpace ℝ (Fin 3) → M)
    (K : RibbonPicture V (CouponColour V) I M) (n : ℕ) (s t : List (TangleEnd V))
    (d : Fin n → SlicedTangle V (CouponColour V) s t)
    (P : Fin n → SpacePicture V (CouponColour V))
    (T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M) (c : Fin n → R),
      IsPositiveEmbedding o φ ∧
      (∀ i, IsDrawing (P i) (d i) ∧ GraphAgreesWith φ K (P i) (T i)) ∧
      ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0 ∧
      x = ∑ i, Finsupp.single (Quotient.mk _ (T i)) (c i)}

end Skein

variable [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

/-- The skein module of an oriented three-manifold for a ribbon category `V` linear over a
commutative ring `R`: the `R`-module spanned by isotopy classes of closed `V`-coloured ribbon
graphs, modulo the relations that hold in `V` inside embedded cubes.


-/
abbrev RibbonSkeinModule : Type _ :=
  (Quotient (ClosedEmbeddedRibbonGraph.isotopySetoid V (CouponColour V) I M) →₀ R) ⧸
    Skein.ribbonRelations o R V

namespace RibbonSkeinModule

variable {V}

/-- The class of a closed ribbon graph in the skein module.

-/
def mk (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M) : RibbonSkeinModule o R V :=
  Submodule.Quotient.mk (Finsupp.single (Quotient.mk _ T) 1)

end RibbonSkeinModule

end Canon
