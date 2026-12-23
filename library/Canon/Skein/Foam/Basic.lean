import Canon.AlgebraicTopology.TQFT.TwoDim.FrobeniusTQFT
import Canon.Skein.Foam.Web
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.TensorProduct.Maps

open Set Topology Polynomial
open scoped Manifold ContDiff TensorProduct

open Classical in
/-- The glued boundary curve of `glue : ∂S → Y` through `x ∈ ∂S`: `t ↦ glue (φ⁻¹ (φ x + t e₁))`,
`φ` the chart of `S` at `x`, in which `∂S` is `{v₀ = 0}`, so the curve runs along the boundary
circle of `x` for t near 0; only the germ at 0 is meaningful (`glue x` off the boundary, where
the chart is not read); a device, not printed.
See more: Khovanov, sl(3) link homology, Definition, §3.2 (unnumbered).
Catalogue: qt-def-pre-foam. -/
noncomputable def PreFoam.glueCurve {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (glue : (𝓡∂ 2).boundary S → Y)
    (x : (𝓡∂ 2).boundary S) (t : ℝ) : Y :=
  let p := (extChartAt (𝓡∂ 2) x.1).symm
    (extChartAt (𝓡∂ 2) x.1 x.1 + t • EuclideanSpace.single 1 1)
  if h : p ∈ (𝓡∂ 2).boundary S then glue ⟨p, h⟩ else glue x

/-- A pre-foam: a compact smooth orientable surface `S` with the triples of its boundary circles
glued by `glue : ∂S → Y`, a cyclic order `next` of the three annuli at each singular circle, and
a number of dots on each facet. The circles of a triple are identified via diffeomorphisms: `Y` is
a smooth `1`-manifold and `glue` is a smooth immersion along each boundary circle (its glued
boundary curves are smooth with nonzero velocity); with `injOn_circle` and the compactness of the
circle this makes `glue` a diffeomorphism of each boundary circle onto its image. This reading in
the charts of `S` is ours: Mathlib gives `∂S` no smooth structure.
See more: Khovanov, sl(3) link homology, Definition, §3.2 (unnumbered).
Catalogue: qt-def-pre-foam. -/
structure PreFoam where
  /-- The surface `U'`. -/
  S : Type
  [topologicalSpace : TopologicalSpace S]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) S]
  [isManifold : IsManifold (𝓡∂ 2) ∞ S]
  [compactSpace : CompactSpace S]
  [t2Space : T2Space S]
  orientable : Nonempty (ManifoldOrientation (𝓡∂ 2) S)
  /-- The union of the singular circles. -/
  Y : Type
  [topY : TopologicalSpace Y]
  [t2Y : T2Space Y]
  [chartedSpaceY : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Y]
  [isManifoldY : IsManifold (𝓡 1) ∞ Y]
  /-- The identification of boundary points. -/
  glue : (𝓡∂ 2).boundary S → Y
  continuous_glue : Continuous glue
  /-- `glue` is a smooth immersion along each boundary circle. -/
  contMDiffAt_glueCurve : ∀ x, ContMDiffAt 𝓘(ℝ) (𝓡 1) ∞ (PreFoam.glueCurve glue x) 0
  mfderiv_glueCurve_ne : ∀ x, mfderiv 𝓘(ℝ) (𝓡 1) (PreFoam.glueCurve glue x) 0 (1 : ℝ) ≠ 0
  card_fiber : ∀ y, Nat.card (glue ⁻¹' {y}) = 3
  injOn_circle : ∀ x y : (𝓡∂ 2).boundary S,
    ConnectedComponents.mk x = ConnectedComponents.mk y → glue x = glue y → x = y
  image_circle : ∀ x y : (𝓡∂ 2).boundary S, glue x = glue y →
    glue '' {z | ConnectedComponents.mk z = ConnectedComponents.mk x} =
      glue '' {z | ConnectedComponents.mk z = ConnectedComponents.mk y}
  /-- The cyclic order: the annulus following each boundary circle at its singular circle. -/
  next : Equiv.Perm (ConnectedComponents ((𝓡∂ 2).boundary S))
  next_ne : ∀ a, next a ≠ a
  next_next_next : ∀ a, next (next (next a)) = a
  next_glue : ∀ x, ∃ y, glue y = glue x ∧ ConnectedComponents.mk y = next (ConnectedComponents.mk x)
  /-- The number of dots on each facet. -/
  dots : ConnectedComponents S → ℕ

namespace PreFoam

attribute [instance] topologicalSpace chartedSpace isManifold compactSpace t2Space topY t2Y
  chartedSpaceY isManifoldY

variable (U : PreFoam)

/-- The boundary `∂U'` of the surface of a pre-foam.
See more: Khovanov, sl(3) link homology, Definition, §3.2 (unnumbered).
Catalogue: qt-def-pre-foam. -/
abbrev Boundary : Type := (𝓡∂ 2).boundary U.S

/-- The facet (component of `U'`) on which a boundary circle lies.
See more: Khovanov, sl(3) link homology, §3.2, prose (part of the Definition of pre-foam).
Catalogue: qt-def-facet. -/
noncomputable def annulusFacet : ConnectedComponents U.Boundary → ConnectedComponents U.S :=
  continuous_subtype_val.connectedComponentsMap

/-- The identification of `U'` giving the CW-complex `U = U'/~`: glued boundary points.
See more: Khovanov, sl(3) link homology, Definition, §3.2 (unnumbered).
Catalogue: qt-def-pre-foam. -/
def Rel (x y : U.S) : Prop :=
  ∃ (hx : x ∈ (𝓡∂ 2).boundary U.S) (hy : y ∈ (𝓡∂ 2).boundary U.S), U.glue ⟨x, hx⟩ = U.glue ⟨y, hy⟩

/-- The underlying `2`-dimensional CW-complex `U = U'/~` of a pre-foam, with the quotient topology.
See more: Khovanov, sl(3) link homology, Definition, §3.2 (unnumbered).
Catalogue: qt-def-pre-foam. -/
def Space : Type := Quot U.Rel

/-- The quotient topology on the CW-complex `U = U'/~` of a pre-foam.
See more: Khovanov, sl(3) link homology, Definition, §3.2 (unnumbered).
Catalogue: qt-def-pre-foam. -/
instance : TopologicalSpace U.Space := inferInstanceAs (TopologicalSpace (Quot U.Rel))

/-- The quotient map `U' → U`.
See more: Khovanov, sl(3) link homology, Definition, §3.2 (unnumbered).
Catalogue: qt-def-pre-foam. -/
def proj : U.S → U.Space := Quot.mk _

/-- The facet of `U` indexed by the component `i` of `U'`: the image of the whole component `Uⁱ`
in `U` (a closed set containing the singular circles on its boundary).
See more: Khovanov, sl(3) link homology, §3.2, prose (part of the Definition of pre-foam).
Catalogue: qt-def-facet. -/
def facet (i : ConnectedComponents U.S) : Set U.Space :=
  U.proj '' {x | ConnectedComponents.mk x = i}

/-- The singular circle of `U` indexed by the component `c` of `Y`: the image in `U` of the three
boundary circles glued onto `c`.
See more: Khovanov, sl(3) link homology, §3.2, prose (part of the Definition of pre-foam).
Catalogue: qt-def-singular-circle. -/
def singularCircle (c : ConnectedComponents U.Y) : Set U.Space :=
  U.proj '' {x | ∃ hx : x ∈ (𝓡∂ 2).boundary U.S, ConnectedComponents.mk (U.glue ⟨x, hx⟩) = c}

/-- An inclusion of pre-foams `U → V`: an open embedding of surfaces matching boundaries, gluing,
cyclic orders and dots. It identifies `U` with a union of connected components of `V`.
See more: Khovanov, sl(3) link homology, §3.2, prose (unnumbered).
Catalogue: qt-def-isomorphism-of-pre-foams. -/
structure Inclusion (U V : PreFoam) where
  /-- The map of surfaces. -/
  toFun : U.S → V.S
  isOpenEmbedding : IsOpenEmbedding toFun
  mem_boundary_iff : ∀ x, x ∈ (𝓡∂ 2).boundary U.S ↔ toFun x ∈ (𝓡∂ 2).boundary V.S
  glue_iff : ∀ (x y : U.Boundary) (x' y' : V.Boundary), (x' : V.S) = toFun x →
    (y' : V.S) = toFun y → (U.glue x = U.glue y ↔ V.glue x' = V.glue y')
  next_iff : ∀ (x y : U.Boundary) (x' y' : V.Boundary), (x' : V.S) = toFun x →
    (y' : V.S) = toFun y → (ConnectedComponents.mk y = U.next (ConnectedComponents.mk x) ↔
      ConnectedComponents.mk y' = V.next (ConnectedComponents.mk x'))
  dots_eq : ∀ x, V.dots (ConnectedComponents.mk (toFun x)) = U.dots (ConnectedComponents.mk x)

/-- An isomorphism of pre-foams: a surjective inclusion, i.e. a homeomorphism of the surfaces
descending to the CW-complexes and matching facets, singular circles, cyclic orders and dots.
See more: Khovanov, sl(3) link homology, §3.2, prose (unnumbered).
Catalogue: qt-def-isomorphism-of-pre-foams. -/
structure Iso (U V : PreFoam) extends Inclusion U V where
  surjective : Function.Surjective toFun

/-- `U` and `V` are isomorphic pre-foams.
See more: Khovanov, sl(3) link homology, §3.2, prose (unnumbered).
Catalogue: qt-def-isomorphism-of-pre-foams. -/
def Isomorphic (U V : PreFoam) : Prop := Nonempty (Iso U V)

/-- The Euler characteristic `χ(U)`: that of the CW-complex `U` (the alternating sum of the ranks
of its singular cohomology groups `Hⁿ(U; ℤ)`, `n ≤ 2 = dim U`), minus the total number of dots.
The punctured space is not formed: deleting a point in the interior of a facet lowers the Euler
characteristic by one, so the dots are counted off from that of the unpunctured `U.Space`.
See more: Khovanov, sl(3) link homology, §3.2, prose (unnumbered).
Catalogue: qt-def-euler-characteristic. -/
noncomputable def eulerChar : ℤ :=
  (∑ n ∈ Finset.range 3,
      (-1) ^ n * (Module.finrank ℤ ((TopCat.of U.Space).singularCohomology ℤ n) : ℤ)) -
    ∑ᶠ i, (U.dots i : ℤ)

/-- `U` is the theta-foam `θ(a, b, c)`: three discs, one singular circle, cyclic order
(equatorial disc, northern, southern hemisphere) carrying `a`, `b`, `c` dots.
See more: Khovanov, sl(3) link homology, Example, §3.2 (unnumbered, ⸢theta-foam⸣).
Catalogue: qt-def-theta-foam. -/
def IsTheta (a b c : ℕ) : Prop :=
  ∃ e : Fin 3 → ConnectedComponents U.Boundary, Function.Bijective e ∧
    Function.Bijective (U.annulusFacet ∘ e) ∧ (∀ k, U.next (e k) = e (k + 1)) ∧
    (∀ i, Nonempty ({x : U.S // ConnectedComponents.mk x = i} ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
    U.dots (U.annulusFacet (e 0)) = a ∧ U.dots (U.annulusFacet (e 1)) = b ∧
    U.dots (U.annulusFacet (e 2)) = c

/-- The genus of the facet `i`: `(b₁ + 1 - b) / 2`, `b₁` the first Betti number of the component
`Uⁱ` of `U'` and `b` its number of boundary circles (so `b₁ = 2g + b - 1`, or `2g` if `b = 0`).
See more: Khovanov, sl(3) link homology, §3.2, Rules (1)-(4) (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable def facetGenus (i : ConnectedComponents U.S) : ℕ :=
  (Module.finrank ℤ ((TopCat.of {x : U.S // ConnectedComponents.mk x = i}).singularCohomology ℤ 1)
    + 1 - Nat.card {a // U.annulusFacet a = i}) / 2

end PreFoam

namespace KhovanovSl3

/-- Khovanov's Frobenius ring `A = ℤ[X]/(X³)`.
See more: Khovanov, sl(3) link homology, §3.1, prose (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
abbrev FrobeniusRing : Type := AdjoinRoot (X ^ 3 : ℤ[X])

/-- The trace `ε : A → ℤ`, `ε(X²) = -1`, `ε(X) = ε(1) = 0`: minus the coefficient of `X²`. It is
not redefined: it is `KhovanovSl3.trace` of `Canon.AlgebraicTopology.TQFT.TwoDim.FrobeniusTQFT`
(qt-def-truncated-polynomial-frobenius-algebra-z-x-x-3), the owner of the Frobenius algebra `A`.
See more: Khovanov, sl(3) link homology, §3.1, prose (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable abbrev counit : FrobeniusRing →ₗ[ℤ] ℤ := trace

/-- The copairing `Δ(1) = -(1 ⊗ X² + X ⊗ X + X² ⊗ 1)`: minus the sum of a basis tensored with
its dual basis `(-X², -X, -1)` under `ε`.
See more: Khovanov, sl(3) link homology, §3.1, prose (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable def comulOne : FrobeniusRing ⊗[ℤ] FrobeniusRing :=
  -((1 : FrobeniusRing) ⊗ₜ[ℤ] (AdjoinRoot.root _ ^ 2) +
    AdjoinRoot.root _ ⊗ₜ[ℤ] AdjoinRoot.root _ + (AdjoinRoot.root _ ^ 2) ⊗ₜ[ℤ] (1 : FrobeniusRing))

/-- The comultiplication `Δ(a) = (a ⊗ 1) Δ(1)`, dual to the product under `ε`. It is not
redefined: it is the comultiplication of the Frobenius algebra `(A, ε)`,
`LinearMap.frobeniusComul trace` (`Canon.RingTheory.Frobenius.Comultiplication`).
See more: Khovanov, sl(3) link homology, §3.1, prose (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable abbrev comul : FrobeniusRing →ₗ[ℤ] FrobeniusRing ⊗[ℤ] FrobeniusRing :=
  LinearMap.frobeniusComul trace

/-- A dot on a cobordism: the operator of multiplication by `X` on `A`.
See more: Khovanov, sl(3) link homology, §3.1, prose (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable def dot : Module.End ℤ FrobeniusRing := LinearMap.mulLeft ℤ (AdjoinRoot.root _)

/-- The handle element `m(Δ(1))`, the value of a genus-adding tube.
See more: Khovanov, sl(3) link homology, §3.1, prose (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable def handle : FrobeniusRing :=
  TensorProduct.lift (LinearMap.mul ℤ FrobeniusRing) (comul 1)

/-- The dotted TQFT on a closed connected oriented surface of genus `g` with `k` dots:
`ε(Xᵏ · m(Δ(1))ᵍ)`.
See more: Khovanov, sl(3) link homology, §3.1, prose (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable def closedSurfaceValue (g k : ℕ) : ℤ :=
  counit (AdjoinRoot.root _ ^ k * handle ^ g)

end KhovanovSl3

namespace PreFoam

variable (U : PreFoam)

/-- The inward vector `Df(e₀)` of `f : U' → ℝ³` at `x`, read in the chart at `x` (where `∂U'` is
`{v₀ = 0}` and `e₀` points into `U'`).
See more: Khovanov, sl(3) link homology, §3.3, prose (unnumbered, ⸢Closed foams⸣).
Catalogue: qt-def-closed-foam. -/
noncomputable def inwardVector (f : U.S → Fin 3 → ℝ) (x : U.S) : Fin 3 → ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) f x (EuclideanSpace.single 0 1)

open Classical in
/-- The tangent `Df(v)` at `x ∈ ∂U'` to the boundary circle oriented as the boundary of `(U', o)`
(outward normal first): `v = -e₁` if `(e₀, e₁)` is positive for `o` at `x`, else `v = e₁`.
See more: Khovanov, sl(3) link homology, §3.3, prose (unnumbered, ⸢Closed foams⸣).
Catalogue: qt-def-closed-foam. -/
noncomputable def boundaryTangent (o : ManifoldOrientation (𝓡∂ 2) U.S) (f : U.S → Fin 3 → ℝ)
    (x : U.S) : Fin 3 → ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) f x
    (if ∃ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (EuclideanSpace ℝ (Fin 2)), b.orientation = o.toFun x ∧
          0 < b.det fun i ↦ EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1
      then -EuclideanSpace.single 1 1 else EuclideanSpace.single 1 1)

/-- The orientation `o` makes the three annuli at each singular circle compatibly oriented under
`f`: glued boundary points have boundary tangents pointing the same way along the circle.
See more: Khovanov, sl(3) link homology, §3.3, prose (unnumbered, ⸢Closed foams⸣).
Catalogue: qt-def-closed-foam. -/
def IsCompatiblyOriented (o : ManifoldOrientation (𝓡∂ 2) U.S) (f : U.S → Fin 3 → ℝ) : Prop :=
  ∀ x y : U.Boundary, U.glue x = U.glue y →
    0 < ∑ i, U.boundaryTangent o f x i * U.boundaryTangent o f y i

/-- The left-handed turning number of `a → b → c` about `t` in `ℝ³` with its standard
orientation: minus the sum of the signs of `det(t, a, b)`, `det(t, b, c)` and `det(t, c, a)`.
Its sign convention follows the source (the reference there ends in "2.12").
See more: Khovanov, sl(3) link homology, §3.3, prose (unnumbered, "Closed foams").
Catalogue: qt-def-closed-foam. -/
noncomputable def cyclicSignSum (t a b c : Fin 3 → ℝ) : ℤ :=
  -((SignType.sign (Matrix.det (Matrix.of ![t, a, b])) : ℤ) +
    SignType.sign (Matrix.det (Matrix.of ![t, b, c])) +
    SignType.sign (Matrix.det (Matrix.of ![t, c, a])))

/-- The cyclic order of `U` is the one induced by `o`, `f` and the standard orientation of `ℝ³`:
for consecutive annuli through glued `x, y, z`, with `t` the boundary tangent at `x`
(outward-normal-first boundary orientation) and `n` the inward vectors, the sum of the signs of
`det(t, nₓ, n_y)`, `det(t, n_y, n_z)`, `det(t, n_z, nₓ)` is negative: the inward directions turn
clockwise about `t` seen from its tip. This encodes the orientation convention of the source
(the reference there ends in "2.12"). When `f` is an immersion this is equivalent to at least
two of the three being negative.
See more: Khovanov, sl(3) link homology, §3.3, prose (unnumbered, "Closed foams").
Catalogue: qt-def-closed-foam. -/
def InducesCyclicOrder (o : ManifoldOrientation (𝓡∂ 2) U.S) (f : U.S → Fin 3 → ℝ) : Prop :=
  ∀ x y z : U.Boundary, U.glue x = U.glue y → U.glue x = U.glue z →
    ConnectedComponents.mk y = U.next (ConnectedComponents.mk x) →
    ConnectedComponents.mk z = U.next (ConnectedComponents.mk y) →
    0 < cyclicSignSum (U.boundaryTangent o f x) (U.inwardVector f x) (U.inwardVector f y)
      (U.inwardVector f z)

/-- `U'` is obtained from `U` by surgery on the circle `e(S¹ × {0})` in the interior of a facet:
the open annulus `A = e(S¹ × (-1, 1))` is replaced by two discs `d₁`, `d₂` glued to
`e(S¹ × {-1})`, `e(S¹ × {1})`; `k` of the facet's dots go to the side of `d₁` (when the circle
separates) and the caps add `m`, `n` dots. Everything else is unchanged.
See more: Khovanov, sl(3) link homology, §3.2, Rules (1)-(4) (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
def IsSurgery (e : Circle × Icc (-1 : ℝ) 1 → U.S) (k : ℕ) (U' : PreFoam) (m n : ℕ) : Prop :=
  IsEmbedding e ∧ range e ⊆ (𝓡∂ 2).interior U.S ∧
  ∃ (d₁ d₂ : Metric.closedBall (0 : ℂ) 1 → U'.S) (h : U.S → U'.S),
    let A := e '' {p | (p.2 : ℝ) ∈ Ioo (-1) 1}
    IsEmbedding d₁ ∧ IsEmbedding d₂ ∧ range d₁ ∪ range d₂ ⊆ (𝓡∂ 2).interior U'.S ∧
    Disjoint (range d₁) (range d₂) ∧ IsEmbedding (fun x : ↥Aᶜ ↦ h x) ∧
    h '' Aᶜ = (d₁ '' {z | ‖(z : ℂ)‖ < 1} ∪ d₂ '' {z | ‖(z : ℂ)‖ < 1})ᶜ ∧
    h '' (e '' {p | (p.2 : ℝ) = -1}) = d₁ '' {z | ‖(z : ℂ)‖ = 1} ∧
    h '' (e '' {p | (p.2 : ℝ) = 1}) = d₂ '' {z | ‖(z : ℂ)‖ = 1} ∧
    (∀ x ∉ A, x ∈ (𝓡∂ 2).boundary U.S ↔ h x ∈ (𝓡∂ 2).boundary U'.S) ∧
    (∀ (x y : U.Boundary) (x' y' : U'.Boundary), (x' : U'.S) = h x → (y' : U'.S) = h y →
      (U.glue x = U.glue y ↔ U'.glue x' = U'.glue y') ∧
      (ConnectedComponents.mk y = U.next (ConnectedComponents.mk x) ↔
        ConnectedComponents.mk y' = U'.next (ConnectedComponents.mk x'))) ∧
    (∀ x ∉ A, (∀ q, ConnectedComponents.mk x ≠ ConnectedComponents.mk (e q)) →
      U'.dots (ConnectedComponents.mk (h x)) = U.dots (ConnectedComponents.mk x)) ∧
    ∀ q z₁ z₂, let F := U.dots (ConnectedComponents.mk (e q))
      let F₁ := ConnectedComponents.mk (d₁ z₁)
      let F₂ := ConnectedComponents.mk (d₂ z₂)
      (F₁ = F₂ → U'.dots F₁ = F + m + n) ∧
      (F₁ ≠ F₂ → k ≤ F ∧ U'.dots F₁ = k + m ∧ U'.dots F₂ = F - k + n)

/-- The value of rule (4): `F(θ(a, b, c)) = 1` for a cyclic permutation of `(0, 1, 2)`, `-1` for
one of `(0, 2, 1)`, and `0` otherwise.
See more: Khovanov, sl(3) link homology, §3.2, Rules (1)-(4) (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
def thetaValue (a b c : ℕ) : ℤ :=
  if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
  else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (2, 1, 0) ∨ (a, b, c) = (1, 0, 2) then -1 else 0

/-- `HasEvaluation U v`: `F(U) = v` follows from Rules (1)-(4): (1) a closed dotted surface
evaluates by the TQFT of §3.1; (2) `F` is multiplicative on disjoint unions; (3) surgery on a
circle in a facet gives `-F(U) = F(U₀) + F(U₁) + F(U₂)`; (4) the theta-foam values.
See more: Khovanov, sl(3) link homology, §3.2, Rules (1)-(4) (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
inductive HasEvaluation : PreFoam → ℤ → Prop
  | surface {U : PreFoam} : IsEmpty U.Y →
      HasEvaluation U (∏ᶠ i, KhovanovSl3.closedSurfaceValue (U.facetGenus i) (U.dots i))
  | disjointUnion {U U₁ U₂ : PreFoam} {a b : ℤ} (f₁ : U₁.Inclusion U) (f₂ : U₂.Inclusion U) :
      IsCompl (range f₁.toFun) (range f₂.toFun) → HasEvaluation U₁ a → HasEvaluation U₂ b →
      HasEvaluation U (a * b)
  | surgery {U U₀ U₁ U₂ : PreFoam} {a b c : ℤ} (e : Circle × Icc (-1 : ℝ) 1 → U.S) (k : ℕ) :
      U.IsSurgery e k U₀ 0 2 → U.IsSurgery e k U₁ 1 1 → U.IsSurgery e k U₂ 2 0 →
      HasEvaluation U₀ a → HasEvaluation U₁ b → HasEvaluation U₂ c →
      HasEvaluation U (-(a + b + c))
  | theta {U : PreFoam} {a b c : ℕ} : U.IsTheta a b c → HasEvaluation U (thetaValue a b c)

open Classical in
/-- The evaluation `F(U) ∈ ℤ` of a pre-foam: the value Rules (1)-(4) determine (`0` should they
determine none).
See more: Khovanov, sl(3) link homology, §3.2, Rules (1)-(4) (unnumbered).
Catalogue: qt-def-pre-foam-evaluation. -/
noncomputable def evaluation : ℤ :=
  if h : ∃ v, HasEvaluation U v then h.choose else 0

end PreFoam

/-- A closed foam: a pre-foam with a smooth embedding of its CW-complex in `ℝ³` (an immersion on
`U'`) and an orientation of `U'` making the annuli at each singular circle compatibly oriented and
inducing, with the orientation of `ℝ³`, the pre-foam's cyclic orders.
See more: Khovanov, sl(3) link homology, §3.3, prose (unnumbered, ⸢Closed foams⸣).
Catalogue: qt-def-closed-foam. -/
structure ClosedFoam where
  /-- The underlying pre-foam (the forgetful map). -/
  toPreFoam : PreFoam
  /-- The embedding in `ℝ³`. -/
  embed : toPreFoam.Space → Fin 3 → ℝ
  isEmbedding_embed : IsEmbedding embed
  contMDiff_embed : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ (embed ∘ toPreFoam.proj)
  injective_mfderiv : ∀ x,
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) (embed ∘ toPreFoam.proj) x)
  /-- The orientation of the facets. -/
  orientation : ManifoldOrientation (𝓡∂ 2) toPreFoam.S
  compatible : toPreFoam.IsCompatiblyOriented orientation (embed ∘ toPreFoam.proj)
  cyclic : toPreFoam.InducesCyclicOrder orientation (embed ∘ toPreFoam.proj)

/-- The evaluation `F(U)` of a closed foam: that of its underlying pre-foam.
See more: Khovanov, sl(3) link homology, §3.3, prose (unnumbered, ⸢Closed foams⸣).
Catalogue: qt-def-closed-foam. -/
noncomputable def ClosedFoam.evaluation (U : ClosedFoam) : ℤ := U.toPreFoam.evaluation
