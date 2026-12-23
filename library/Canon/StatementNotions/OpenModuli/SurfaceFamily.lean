/-
Smooth families of Riemann surfaces with open boundary over extended simplices.
-/
import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.AlgebraicTopology.TQFT.TCFT.Basic
import Canon.ChainFactorization.BoundaryIso
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Families of Riemann surfaces with open boundary

A singular simplex of the moduli space of Riemann surfaces with open boundary is a smooth family
of such surfaces over an extended simplex.  The family is given by one smooth surface with
complex structures on it that vary with the parameter.

An open boundary interval comes with a holomorphic collar, a strip that runs out of the surface at
the interval.  The model of the collar is the half-annulus `1 < |z| < 8` in the upper half-plane,
which the logarithm makes a flat strip.  Incoming and outgoing collars may overlap: the thinnest
strip is a single collar, incoming and outgoing at once, and gluing along collars leaves every
surface glued to it unchanged.

## Main definitions

* `StatementNotions.OpenModuli.IsComplexFamily`: smooth families of complex structures.
* `StatementNotions.OpenModuli.IsEmbeddingFamily`: smooth families of open embeddings.
* `StatementNotions.OpenModuli.SurfaceFamily α β n`: families of surfaces from `α` to `β`.
* `StatementNotions.OpenModuli.SurfaceFamily.IsIso`: their isomorphisms.
* `StatementNotions.OpenModuli.SurfaceFamily.IsComposite`: the surfaces glued from two others.
* `StatementNotions.OpenModuli.SurfaceFamily.IsUnion`: disjoint unions.
* `StatementNotions.OpenModuli.SurfaceFamily.IsStrip`: the thinnest strips.
-/

open ChainFactorization Set Filter Topology Function TopologicalSpace
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StatementNotions.OpenModuli

/-- The plane in which the model half-plane lies. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- Multiplication by `i` on the plane, where `v` is read as the complex number `v 1 + i v 0`. -/
def planeI : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 1, -v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v => by ext i; fin_cases i <;> simp }

/-- The half-annulus `1 < |z| < 8` of the closed upper half-plane. -/
def halfAnnulus : Opens (EuclideanHalfSpace 2) where
  carrier := {x | 1 < ‖x.1‖ ∧ ‖x.1‖ < 8}
  is_open' := (isOpen_lt continuous_const continuous_subtype_val.norm).inter
    (isOpen_lt continuous_subtype_val.norm continuous_const)

/-- The absolute value of a point of the half-annulus. -/
def radius (z : halfAnnulus) : ℝ := ‖z.1.1‖

section Families

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- The maps `f b`, for `b` in the extended simplex, are open embeddings of one surface in another,
and they and their inverses are smooth in `b` and the point together. -/
def IsEmbeddingFamily (f : ExtendedSimplex n → M → N) : Prop :=
  (∀ b, Injective (f b)) ∧ IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 2)) ((𝓡 n).prod (𝓡∂ 2)) ∞
    fun q : ExtendedSimplex n × M => (q.1, f q.1 q.2)

/-- `J b`, for `b` in the extended simplex, is a complex structure on the tangent planes of the
surface `M` up to its boundary, smooth in `b` and the point together.  A surface with a complex
structure on its tangent planes is a Riemann surface with boundary. -/
def IsComplexFamily [IsManifold (𝓡∂ 2) ∞ M]
    (J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) : Prop :=
  (∀ b x v, J b x (J b x v) = -v) ∧
    ContMDiff ((𝓡 n).prod (𝓡∂ 2)) ((𝓡∂ 2).prod 𝓘(ℝ, Plane →L[ℝ] Plane)) ∞
      fun p : ExtendedSimplex n × M => Bundle.TotalSpace.mk'
        (E := fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
        (Plane →L[ℝ] Plane) p.2 (J p.1 p.2)

/-- A family of collars `c b` in the family of Riemann surfaces `(M, J b)`: holomorphic embeddings
of the half-annulus which do not depend on `b` on its part `E` next to the open boundary. -/
def IsCollar
    (J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x)
    (c : ExtendedSimplex n → halfAnnulus → M) (E : Set halfAnnulus) : Prop :=
  IsEmbeddingFamily c ∧ (∀ b z (v : Plane), mfderiv (𝓡∂ 2) (𝓡∂ 2) (c b) z (planeI v) =
    J b (c b z) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (c b) z v)) ∧ ∀ b b', ∀ z ∈ E, c b z = c b' z

end Families

variable {L : Type u}

/-- A smooth family, over the extended simplex of dimension `n`, of Riemann surfaces with incoming
open boundaries `α`, outgoing open boundaries `β` and no closed boundaries, whose free boundaries
are labelled by D-branes.  The surfaces may be disconnected; every component has free boundary.

See more: costello-tcft-calabi-yau p.17
See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.20
Convention: an open boundary is an end of the surface with a holomorphic collar `1 < |z| < 8` in the half-plane, not an interval in the boundary; an incoming and an outgoing collar that overlap form a thin strip. In the boundary orientation an incoming open boundary begins on `s` and an outgoing one on `t`. -/
structure SurfaceFamily (α β : OpenClosedBoundary L) (n : ℕ) where
  numClosed_in : α.numClosed = 0
  numClosed_out : β.numClosed = 0
  /-- The smooth surface under all members of the family. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  [t2Space : T2Space carrier]
  /-- The complex structures. -/
  J : ExtendedSimplex n → ∀ x : carrier, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x
  isComplexFamily : IsComplexFamily J
  /-- The collars of the incoming boundaries; they run out of the surface as `|z|` tends to `1`. -/
  incoming : Fin α.numOpen → ExtendedSimplex n → halfAnnulus → carrier
  isCollar_incoming : ∀ i, IsCollar J (incoming i) {z | radius z < 2}
  tendsto_incoming : ∀ i b, Tendsto (incoming i b) (comap radius (𝓝[>] 1)) (cocompact carrier)
  incoming_ne : ∀ i i', i ≠ i' → ∀ b z z', incoming i b z ≠ incoming i' b z'
  /-- The collars of the outgoing boundaries; they run out of the surface as `|z|` tends to `8`. -/
  outgoing : Fin β.numOpen → ExtendedSimplex n → halfAnnulus → carrier
  isCollar_outgoing : ∀ j, IsCollar J (outgoing j) {z | 4 < radius z}
  tendsto_outgoing : ∀ j b, Tendsto (outgoing j b) (comap radius (𝓝[<] 8)) (cocompact carrier)
  outgoing_ne : ∀ j j', j ≠ j' → ∀ b z z', outgoing j b z ≠ outgoing j' b z'
  /-- A strip does not have negative length. -/
  radius_le_radius : ∀ i j b z w, incoming i b z = outgoing j b w → radius w ≤ radius z
  isCompact_core : ∀ b, IsCompact ((⋃ i, incoming i b '' {z | radius z < 2}) ∪
    ⋃ j, outgoing j b '' {z | 4 < radius z})ᶜ
  nonempty_freeBoundary : ∀ x : carrier,
    (connectedComponent x ∩ (𝓡∂ 2).boundary carrier).Nonempty
  /-- The D-branes of the free boundaries. -/
  label : (𝓡∂ 2).boundary carrier → L
  isLocallyConstant_label : IsLocallyConstant label
  label_incoming : ∀ i b z (x : (𝓡∂ 2).boundary carrier),
    x.1 = incoming i b z → label x = if z.1.1 1 < 0 then α.src i else α.tgt i
  label_outgoing : ∀ j b z (x : (𝓡∂ 2).boundary carrier),
    x.1 = outgoing j b z → label x = if z.1.1 1 < 0 then β.src j else β.tgt j

/-- The component of `x` is a disc or an annulus.  Components with collars are not compact, so
nothing but free boundary bounds it. -/
def IsExceptional {M : Type} [TopologicalSpace M] (x : M) : Prop :=
  Nonempty (connectedComponent x ≃ₜ Metric.closedBall (0 : ℂ) 1) ∨
    Nonempty (connectedComponent x ≃ₜ {z : ℂ // 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})

namespace SurfaceFamily

variable {α α' β β' γ : OpenClosedBoundary L} {n : ℕ}

instance (X : SurfaceFamily α β n) : TopologicalSpace X.carrier := X.topologicalSpace

instance (X : SurfaceFamily α β n) : ChartedSpace (EuclideanHalfSpace 2) X.carrier := X.chartedSpace

instance (X : SurfaceFamily α β n) : IsManifold (𝓡∂ 2) ∞ X.carrier := X.isManifold

instance (X : SurfaceFamily α β n) : T2Space X.carrier := X.t2Space

/-- A smooth family of open embeddings of the members of `X` in those of `Y` that respects the
orientations given by the complex structures and the labels. -/
def IsSmoothEmbedding (X : SurfaceFamily α β n) (Y : SurfaceFamily α' β' n)
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) : Prop :=
  IsEmbeddingFamily φ ∧
    (∀ b x v, ∃ s t : ℝ, 0 < t ∧ mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (X.J b x v) =
      s • mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v +
        t • Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)) ∧
    ∀ b (x : (𝓡∂ 2).boundary X.carrier) (y : (𝓡∂ 2).boundary Y.carrier),
      φ b x = y → Y.label y = X.label x

/-- The map `φ b` of members of `X` and `Y` is holomorphic at `x`. -/
def IsHolomorphicAt (X : SurfaceFamily α β n) (Y : SurfaceFamily α' β' n)
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) (b : ExtendedSimplex n) (x : X.carrier) :
    Prop :=
  ∀ v, mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x (X.J b x v) =
    Y.J b (φ b x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (φ b) x v)

/-- A smooth family of holomorphic open embeddings of the members of `X` in those of `Y`. -/
def IsEmbedding (X : SurfaceFamily α β n) (Y : SurfaceFamily α' β' n)
    (φ : ExtendedSimplex n → X.carrier → Y.carrier) : Prop :=
  IsSmoothEmbedding X Y φ ∧ ∀ b x, IsHolomorphicAt X Y φ b x

/-- An isomorphism of families of surfaces: a smooth family of diffeomorphisms that respects
orientations, labels and collars and is holomorphic, except on discs and annuli without open
boundaries.

See more: costello-tcft-calabi-yau p.18
Convention: the moduli of discs and annuli without open boundaries become a point because every diffeomorphism of them that keeps orientation and labels is an isomorphism. -/
structure IsIso (X Y : SurfaceFamily α β n) (φ : ExtendedSimplex n → X.carrier → Y.carrier) :
    Prop where
  isSmoothEmbedding : IsSmoothEmbedding X Y φ
  surjective : ∀ b, Surjective (φ b)
  holomorphic : ∀ b x, ¬ IsExceptional x → IsHolomorphicAt X Y φ b x
  incoming : ∀ i b z, φ b (X.incoming i b z) = Y.incoming i b z
  outgoing : ∀ j b z, φ b (X.outgoing j b z) = Y.outgoing j b z

/-- `Z` is glued from `X` and `Y` along the outgoing collars of `X` and the incoming collars of
`Y`: the holomorphic embeddings `i` and `j` cover `Z` and overlap exactly in these collars.

See more: costello-tcft-calabi-yau p.18 -/
structure IsComposite (X : SurfaceFamily α β n) (Y : SurfaceFamily β γ n)
    (Z : SurfaceFamily α γ n) (i : ExtendedSimplex n → X.carrier → Z.carrier)
    (j : ExtendedSimplex n → Y.carrier → Z.carrier) : Prop where
  left : IsEmbedding X Z i
  right : IsEmbedding Y Z j
  mem_range : ∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)
  eq_iff : ∀ b x y, i b x = j b y ↔ ∃ k z, X.outgoing k b z = x ∧ Y.incoming k b z = y
  incoming : ∀ k b z, Z.incoming k b z = i b (X.incoming k b z)
  outgoing : ∀ k b z, Z.outgoing k b z = j b (Y.outgoing k b z)

/-- `Z` is the disjoint union of `X` and `Y`, whose boundaries are numbered in this order. -/
def IsUnion (X : SurfaceFamily α α' n) (Y : SurfaceFamily β β' n)
    (Z : SurfaceFamily (α.union β) (α'.union β') n)
    (i : ExtendedSimplex n → X.carrier → Z.carrier)
    (j : ExtendedSimplex n → Y.carrier → Z.carrier) : Prop :=
  IsEmbedding X Z i ∧ IsEmbedding Y Z j ∧ (∀ b z, z ∈ range (i b) ∨ z ∈ range (j b)) ∧
    (∀ b x y, i b x ≠ j b y) ∧
    (∀ b z, (fun k => Z.incoming k b z) =
      Fin.append (fun k => i b (X.incoming k b z)) fun k => j b (Y.incoming k b z)) ∧
    ∀ b z, (fun k => Z.outgoing k b z) =
      Fin.append (fun k => i b (X.outgoing k b z)) fun k => j b (Y.outgoing k b z)

/-- The members of `X` are unions of the thinnest strips: every component is a single collar,
incoming and outgoing at once, of the boundaries that `e` identifies. -/
def IsStrip (e : BoundaryIso α β) (X : SurfaceFamily α β n) : Prop :=
  (∀ k b z, X.outgoing (e.intervals k) b z = X.incoming k b z) ∧
    ∀ b x, ∃ k, x ∈ range (X.incoming k b)

end SurfaceFamily

end StatementNotions.OpenModuli

end
