import Canon.Other.Proofs.Skein.FramedLink
import Canon.Other.Proofs.Skein.ModelBox
import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Range

/-!
# The Kauffman bracket skein module

For an oriented manifold, a commutative ring and a unit `A` of it, the skein module is the free
module on isotopy classes of unoriented framed links modulo the crossing relation and the
relation removing a trivial circle, both supported in an embedded ball. Inside the open cube
`(-1,1)³` of space the crossing, its two smoothings and the trivial circle are explicit subsets,
framed by the vertical vector; near the sides of the cube the first three coincide with the two
horizontal axes.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

namespace Skein

/-- The vertical unit vector, which frames all local models. -/
def vertical : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1

/-- The model of a crossing: the strand along the first axis, raised over the origin, and the
strand along the second axis. Seen from above, the first strand is the upper one. -/
def crossingModel : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 2 = bend (p 0 ^ 2)} ∪ {p | p 0 = 0 ∧ p 2 = 0}

/-- The model of the A-smoothing: two horizontal arcs in the quadrants where the coordinates have
opposite signs, which leave the quadrants swept by the upper strand turning anticlockwise
connected with each other. -/
def smoothingModelA : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 * p 1 = -bend ((p 0 + p 1) ^ 2) ∧ p 2 = 0}

/-- The model of the B-smoothing: two horizontal arcs in the quadrants where the coordinates have
the same sign. -/
def smoothingModelB : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 0 * p 1 = bend ((p 0 - p 1) ^ 2) ∧ p 2 = 0}

/-- The model of the trivial knot: a round horizontal circle around the origin. -/
def unknotModel : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 / 4 ∧ p 2 = 0}

end Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace Skein

/-- A smooth open embedding of `ℝ³` into an oriented manifold that carries the standard frame of
`ℝ³` at every point to a positive frame.

-/
def IsPositiveEmbedding (o : ManifoldOrientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M) : Prop :=
  Topology.IsOpenEmbedding φ ∧ ContMDiff (𝓡 3) I ∞ φ ∧
    ∃ h : Module.finrank ℝ E = 3, ∀ p, IsPositiveFrame (o.orient (φ p))
      fun i => differential (𝓡 3) I φ p (EuclideanSpace.single (Fin.cast h i) (1 : ℝ))

/-- The framed points given by a subset of the cube with vertical framing, moved into the
manifold by a map of space. -/
def localPiece (φ : EuclideanSpace ℝ (Fin 3) → M) (S : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (TangentBundle I M) :=
  (fun p => tangentMap (𝓡 3) I φ ⟨p, vertical⟩) '' (S ∩ modelBox)

/-- The link agrees with the given model inside the image of the cube, and with the fixed set of
framed points `K`, which lies outside that image, elsewhere. -/
def AgreesWith (φ : EuclideanSpace ℝ (Fin 3) → M) (K : Set (TangentBundle I M))
    (S : Set (EuclideanSpace ℝ (Fin 3))) (L : FramedLink I M) : Prop :=
  Disjoint (Bundle.TotalSpace.proj '' K) (φ '' modelBox) ∧ L.support = K ∪ localPiece φ S

/-- Three framed links `L`, `L_A`, `L_B` form a Kauffman triple: outside an embedded ball they are
the same, and inside it, in coordinates given by an orientation preserving embedding of space,
they are a crossing with vertical framing and its A- and B-smoothings.

-/
def IsKauffmanTriple (o : ManifoldOrientation I M) (L LA LB : FramedLink I M) : Prop :=
  ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (K : Set (TangentBundle I M)),
    IsPositiveEmbedding o φ ∧ AgreesWith φ K crossingModel L ∧
      AgreesWith φ K smoothingModelA LA ∧ AgreesWith φ K smoothingModelB LB

/-- The link `L'` is `L` together with a trivial circle in a ball that misses `L`, framed by the
normal of the disc that it bounds.
-/
def IsTrivialCircleExtension (o : ManifoldOrientation I M) (L L' : FramedLink I M) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → M,
    IsPositiveEmbedding o φ ∧ AgreesWith φ L.support unknotModel L'

/-- The submodule of the Kauffman bracket skein relations: `[L] - A [L_A] - A⁻¹ [L_B]` for every
Kauffman triple and `[L ⊔ O] + (A² + A⁻²) [L]` for every added trivial circle.

-/
def relations (o : ManifoldOrientation I M) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (LinkClass I M →₀ R) :=
  Submodule.span R
    ({x | ∃ L LA LB, IsKauffmanTriple o L LA LB ∧
        x = Finsupp.single (LinkClass.mk L) 1 - Finsupp.single (LinkClass.mk LA) (A : R)
          - Finsupp.single (LinkClass.mk LB) (↑A⁻¹ : R)} ∪
      {x | ∃ L L', IsTrivialCircleExtension o L L' ∧
        x = Finsupp.single (LinkClass.mk L') 1 +
          Finsupp.single (LinkClass.mk L) ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)})

end Skein

/-- The Kauffman bracket skein module of an oriented manifold over a commutative ring `R` with
parameter the unit `A`: the free module on isotopy classes of unoriented framed links, the empty
one included, modulo `[L] = A [L_A] + A⁻¹ [L_B]` and `[L ⊔ O] = -(A² + A⁻²) [L]`.

-/
abbrev SkeinModule (o : ManifoldOrientation I M) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  (LinkClass I M →₀ R) ⧸ Skein.relations o R A

namespace SkeinModule

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

variable (o R A) in
/-- The class of a framed link in the skein module.
-/
def mk (L : FramedLink I M) : SkeinModule o R A :=
  Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) 1)

end SkeinModule

end Canon
