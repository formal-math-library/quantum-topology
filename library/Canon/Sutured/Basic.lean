/-
Sutured manifolds: balanced, taut and product sutured manifolds.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Manifold.Orientation
import Canon.Manifold.SpinBoundary
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Surface.ChiMinus
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Sutured manifolds

A sutured manifold in the sense of Gabai is a compact oriented 3-manifold `M` with a decoration
of its boundary: annuli with oriented core circles, the sutures, some boundary tori, and a
division of the rest of the boundary into the two parts `R₊` and `R₋`.  Every annulus separates a
piece of `R₊` from a piece of `R₋` and its suture is oriented as the boundary of `R₊`, where
`R₊` is oriented as the boundary of `M`, outward normal first.

## Main definitions

* `Sutured.SuturedManifold o`: a sutured manifold structure on the oriented manifold `(M, o)`.
* `Sutured.SuturedManifold.IsBalanced`: Juhász's balanced sutured manifolds.
* `Sutured.SuturedManifold.IsTaut`: taut sutured manifolds.
* `Sutured.SuturedManifold.IsProduct`: product sutured manifolds.
-/

open scoped Manifold ContDiff
open Module Set Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The triple `v` of tangent vectors at the point `p` of the oriented 3-manifold `(M, o)` is a
positive basis. -/
def IsPositiveFrame (o : Manifold.Orientation (𝓡∂ 3) M) (p : M)
    (v : Fin 3 → TangentSpace (𝓡∂ 3) p) : Prop :=
  ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) p),
    (∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i)) ∧ b.orientation = o.toFun p

/-- A *sutured manifold* structure on the compact oriented 3-manifold with boundary `(M, o)`.  By
`exists_suturedManifold_iff` the data are those of Gabai's definition: the two parts of the boundary
are oriented by their normals, and their boundary circles have the classes of the sutures in the
homology of the annuli and tori.

It consists of finitely many annuli in the boundary, each given with a parametrised collar
`Circle × ℝ → ∂M`, the annulus being the image of `Circle × [-1, 1]` and the suture the oriented
circle `z ↦ collar (z, 0)`; of a set `tori` of toral boundary components; and of the closed sets
`rPlus = R₊(γ)` and `rMinus = R₋(γ)`, which together make up the boundary less the tori and the
open annuli and which are disjoint.  In every collar `R₊` is the side `t ≥ 1` and `R₋` the side
`t ≤ -1`.  The sutures are oriented as the boundary of `R₊`, oriented by the outward normal of
`M`: at every point of an annulus an outward vector, the velocity along the circle and the
velocity in `t` form a positive basis.  With `R₋` oriented by the inward normal, every boundary
circle of `R₊` and of `R₋` is then homologous in its annulus to the suture with its orientation.

See more: juhasz-holomorphic-discs-sutured p.2 ; juhasz-floer-homology-surface p.3
Convention: M is smooth, the annuli come with smooth collars fixing R₊ at the side t ≥ 1; R₊ and R₋ are sets, a component without boundary may belong to either. -/
structure SuturedManifold [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡∂ 3) M) where
  /-- The number of annuli. -/
  numAnnuli : ℕ
  /-- The collars of the annuli, smooth maps; with `positive`, their differentials are injective
  everywhere. -/
  collar : Fin numAnnuli → C^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), Circle × ℝ; 𝓡∂ 3, M⟯
  /-- Every collar is a topological embedding. -/
  collar_isEmbedding : ∀ i, IsEmbedding (collar i)
  /-- The collars lie in the boundary of `M`. -/
  collar_subset : ∀ i, range (collar i) ⊆ (𝓡∂ 3).boundary M
  /-- Different collars are disjoint. -/
  collar_disjoint : Pairwise fun i j => Disjoint (range (collar i)) (range (collar j))
  /-- The toral boundary components `T(γ)`. -/
  tori : Set M
  /-- The part `R₊(γ)` of the boundary. -/
  rPlus : Set M
  /-- The part `R₋(γ)` of the boundary. -/
  rMinus : Set M
  /-- The union of the tori is closed. -/
  isClosed_tori : IsClosed tori
  /-- `R₊` is closed. -/
  isClosed_rPlus : IsClosed rPlus
  /-- `R₋` is closed. -/
  isClosed_rMinus : IsClosed rMinus
  /-- `R₊` and `R₋` are disjoint. -/
  disjoint_rPlus_rMinus : Disjoint rPlus rMinus
  /-- The tori do not meet `R₊` or `R₋`. -/
  disjoint_tori : Disjoint tori (rPlus ∪ rMinus)
  /-- The tori do not meet the collars. -/
  disjoint_tori_collar : ∀ i, Disjoint tori (range (collar i))
  /-- Every component of the tori is a torus. -/
  tori_torus : ∀ x ∈ tori, Nonempty (connectedComponentIn tori x ≃ₜ Circle × Circle)
  /-- The boundary is made of `R₊`, `R₋`, the tori and the open annuli. -/
  boundary_eq : (𝓡∂ 3).boundary M =
    rPlus ∪ rMinus ∪ tori ∪ ⋃ i, collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}
  /-- In a collar, `R₊` is the side `t ≥ 1`. -/
  mem_rPlus_iff : ∀ i p, collar i p ∈ rPlus ↔ 1 ≤ p.2
  /-- In a collar, `R₋` is the side `t ≤ -1`. -/
  mem_rMinus_iff : ∀ i p, collar i p ∈ rMinus ↔ p.2 ≤ -1
  /-- The sutures are oriented as the boundary of `R₊`. -/
  positive : ∀ (i : Fin numAnnuli) (z : Circle) (t : ℝ) (ν : TangentSpace (𝓡∂ 3) (collar i (z, t))),
    Manifold.IsOutwardPointing (𝓡∂ 3) (collar i (z, t)) ν →
      IsPositiveFrame o (collar i (z, t))
        ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z * Circle.exp s, t)) 0 (1 : ℝ),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => collar i (z, s)) t (1 : ℝ)]

namespace SuturedManifold

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

/-- The union `A(γ)` of the annuli. -/
def annuli : Set M :=
  ⋃ i, γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}

/-- The suture of the annulus `i`, with its orientation given by the circle. -/
def suture (i : Fin γ.numAnnuli) (z : Circle) : M :=
  γ.collar i (z, 0)

/-- The union `R(γ)` of `R₊(γ)` and `R₋(γ)`. -/
def surfaceR : Set M :=
  γ.rPlus ∪ γ.rMinus

/-- The sutured manifold is *balanced*: no component of `M` is closed, `R₊` and `R₋` have the same
Euler characteristic, and every component of the boundary of `M` contains one of the annuli.
So a balanced sutured manifold has no toral component. The last condition says that the map from the
components of the annuli to those of the boundary is surjective: `isBalanced_iff_surjective`.

See more: juhasz-holomorphic-discs-sutured p.2 ; juhasz-floer-homology-surface p.3 -/
def IsBalanced : Prop :=
  (∀ x : M, (connectedComponent x ∩ (𝓡∂ 3).boundary M).Nonempty) ∧
    AlgebraicTopology.eulerCharacteristic γ.rPlus = AlgebraicTopology.eulerCharacteristic γ.rMinus ∧
    ∀ x ∈ (𝓡∂ 3).boundary M, (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty

open Classical in
/-- The surface `S` in `M` represents the class of `R(γ)` in `H₂(M, γ; ℤ)` for one of its
orientations: it is the fibre over a point, near which the map is a product, of a map
`f : M → S¹` that sends `R(γ)` to `1` and is dual to `R(γ)`.  The latter says that on a lift `θ` of
`f` along a path the turning is `0` if the path is closed and that, if the path goes from `R(γ)` to
`R(γ)`, it is twice the change of the indicator of `R₊`.  These are the intersection numbers of the
paths with copies of `R₊` and `R₋` pushed into `M`; by Lefschetz duality
`H₂(M, γ; ℤ) = H¹(M, R(γ); ℤ) = Hom(H₁(M, R(γ)), ℤ)` they determine the class: by
`IsClassOfR.isHomologousToR_iff` these are the properly embedded surfaces off `R(γ)` with the class
of `R(γ)` in singular homology. -/
def IsHomologousToR (S : Set M) : Prop :=
  ∃ (f : C(M, Circle)) (p : Circle) (U : Set Circle) (h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥S),
    (∀ x ∈ γ.surfaceR, f x = 1) ∧ p ≠ 1 ∧ IsOpen U ∧ p ∈ U ∧ f ⁻¹' {p} = S ∧
      (∀ x, ((h x).1 : Circle) = f x) ∧
      ∀ (c : C(unitInterval, M)) (θ : C(unitInterval, ℝ)), (∀ t, Circle.exp (θ t) = f (c t)) →
        (c 0 = c 1 → θ 1 = θ 0) ∧
          (c 0 ∈ γ.surfaceR → c 1 ∈ γ.surfaceR →
            θ 1 - θ 0 = 2 * Real.pi * (2 * ((if c 1 ∈ γ.rPlus then 1 else 0) -
              (if c 0 ∈ γ.rPlus then 1 else 0))))

/-- The sutured manifold is *taut*: `M` is irreducible, `R(γ)` is incompressible in `M` and it
minimises the Thurston norm in its class in `H₂(M, γ)`.

The norm of that class is the source's: by `isTaut_iff_isLeast_negEulerCharacteristic` a sutured
manifold is taut exactly when `M` is irreducible, `R(γ)` is incompressible and `χ₋(R(γ))` is the
minimum of `χ₋(S)` over all compact oriented surfaces `(S, ∂S)` properly embedded in `(M, γ)` with
`[S, ∂S] = [R(γ)]` in the singular homology `H₂(M, γ; ℤ)`.

Incompressible means that no component of `R(γ)` is a sphere, as a sphere in an irreducible manifold
bounds a ball, and that the boundary circle of an embedded disc meeting `R(γ)` in that circle alone
bounds a disc in `R(γ)`; components that are discs are allowed, as in the ball with one suture.
Minimising means that `χ₋(R(γ))` is at most `χ₋(S)` for every properly embedded surface `S`, with
boundary in the annuli and tori, that represents the same relative class as `R(γ)`.

See more: juhasz-floer-homology-surface p.4
Convention: classes of H₂(M, γ) are compared by intersection numbers with loops and with paths between points of R(γ), the same by Lefschetz duality; the competing surfaces are two-sided fibres of maps to the circle. -/
def IsTaut : Prop :=
  Manifold3.IsIrreducible M ∧
    (∀ x ∈ γ.surfaceR, ¬ Nonempty (connectedComponentIn γ.surfaceR x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
    Manifold3.IsLoopIncompressible γ.surfaceR ∧
    ∃ c, Surface.HasChiMinus γ.surfaceR c ∧
      ∀ (S : Set M) (c' : ℕ), γ.IsHomologousToR S → Surface.HasChiMinus S c' → c ≤ c'

/-- The sutured manifold is a *product*: it is `R × [-1, 1]` for a compact surface `R` without
closed components, with the top as `R₊`, the bottom as `R₋` and `∂R × [-1, 1]` as the annuli
(`SuturedManifold.isProduct_iff_exists_compactSurface`).

The condition takes `R₊` itself for the surface, with the top mapped by the identity: it asks for a
homeomorphism `h : R₊ × [-1, 1] → M` with `h (x, 1) = x` that maps `R₊ × {-1}` onto `R₋` and
`(R₊ ∩ A(γ)) × [-1, 1]` onto `A(γ)`; there are no tori and every component of `R₊` meets an
annulus.

See more: juhasz-holomorphic-discs-sutured p.3
Convention: isomorphisms are homeomorphisms; the orientation of the surface is the one for which the homeomorphism keeps orientations, so nothing more is asked of it. -/
def IsProduct : Prop :=
  γ.tori = ∅ ∧ (∀ x ∈ γ.rPlus, (connectedComponentIn γ.rPlus x ∩ γ.annuli).Nonempty) ∧
    ∃ h : ↥γ.rPlus × Icc (-1 : ℝ) 1 ≃ₜ M,
      (∀ x, h (x, ⟨1, by norm_num⟩) = x) ∧
        h '' {p | (p.2 : ℝ) = -1} = γ.rMinus ∧ h '' {p | (p.1 : M) ∈ γ.annuli} = γ.annuli

end SuturedManifold

end Sutured
