import Canon.Manifold.OrientedHomeomorphic
import Canon.Topology.Knot.Clasper.Tree
import Canon.Topology.Knot.Kontsevich.Basic
import Canon.Topology.ThreeManifold.HomologySphere.Filtration


noncomputable section

open Set
open scoped Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Clasper

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {𝓜' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)
  [FiniteDimensional ℝ E] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] [FiniteDimensional ℝ E']
  [IsManifold 𝓜' ((⊤ : ℕ∞) : WithTop ℕ∞) M']
  [SecondCountableTopology M'] [Fact (Module.finrank ℝ E' = 3)]
variable (o : ManifoldOrientation 𝓜 M) (o' : ManifoldOrientation 𝓜' M')

/-- The map `γ'` into `M'` is the result of the surgery of `γ` along the clasper `G`: some basic
replacement of `G` by a framed link has a surgered manifold homeomorphic to `M'`, by a map that
carries `γ'` to the image of `γ` and respects the orientations. -/
def IsSurgeryResult (γ' : C(P.Source, M')) : Prop :=
  ∃ (R : G.BasicReplacement o) (Φ : M' ≃ₜ R.Surgery),
    (∀ x, ∃ h : γ.toFun x ∈ R.link.tubeExterior, Φ (γ' x) = Quot.mk _ (.inl ⟨γ.toFun x, h⟩)) ∧
    ∀ β ∈ SkeinCube.orientedCharts o, ∀ β' : C(SkeinCube, M'),
      (∀ p, ∃ h : β p ∈ R.link.tubeExterior, Φ (β' p) = Quot.mk _ (.inl ⟨β p, h⟩)) →
        ∃ β'' ∈ SkeinCube.orientedCharts o', β' ∈ isotopicBalls M' β''

end Clasper

/-- The pattern of a knot in a `3`-manifold `M`: one circle and no arcs. -/
abbrev KnottedHomologySphere.knotPattern (M : Type*) [TopologicalSpace M] [ChartedSpace ℝ³ M] :
    LinkPattern 𝓘(ℝ, ℝ³) M :=
  LinkPattern.ofCircles 1

local notation "π₁[" ℓ "]" =>
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ContinuousMap.circleLoop ℓ))

/-- A pair `(M, K)` of an integral homology sphere `M` of dimension three and an oriented knot `K`
in `M`.  The knot is given by a tame embedding `K` of the unit circle, and it is oriented by the
image of the counterclockwise orientation of the circle: `z ↦ K z⁻¹` is the same knot with the
other orientation, and no change of parameter of degree one takes `K` to it.

See more: standard textbooks
Convention: an oriented knot is given by a parametrisation of the circle in its direction; changes of parameter of degree one, with orientation-preserving homeomorphisms of `M`, are the relation `KnottedHomologySphere.Equivalent`. -/
structure KnottedHomologySphere where
  /-- The integral homology sphere `M`. -/
  sphere : IntegralHomologySphere
  /-- The knot `K`: a link in `M` whose pattern is one circle. -/
  knot : (KnottedHomologySphere.knotPattern sphere).Link

namespace KnottedHomologySphere

/-- Two pairs `(M, K)` and `(M', K')` are equivalent when an orientation-preserving homeomorphism
`h` from `M` onto `M'` carries the oriented knot `K` to the oriented knot `K'`, that is, when
`h ∘ K` is `K'` after a change of parameter `ψ` of degree one of the circle.

The homeomorphism need not be differentiable, just as the knots may have corners: a round circle
and the same circle bent at two points are equivalent.  It preserves orientation in the sense of
`Manifold.Orientation.HomeomorphPreserves`, for the orientations `o` of `M` and `o'` of `M'`, here
read as elements of `Manifold.Orientation`. -/
def Equivalent (X Y : KnottedHomologySphere) : Prop :=
  ∃ h : X.sphere ≃ₜ Y.sphere,
    (∃ (o : Manifold.Orientation 𝓘(ℝ, ℝ³) X.sphere) (o' : Manifold.Orientation 𝓘(ℝ, ℝ³) Y.sphere),
      o.toFun = X.sphere.orientation.toFun ∧ o'.toFun = Y.sphere.orientation.toFun ∧
        o.HomeomorphPreserves o' h) ∧
    ∃ ψ : Circle ≃ₜ Circle, (ψ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) ∧
      ∀ c z, h (X.knot.toFun (.inl ⟨c, z⟩)) = Y.knot.toFun (.inl ⟨c, ψ z⟩)

def IsSurgeryResult (X : KnottedHomologySphere) (L : FramedLink X.sphere)
    (Y : KnottedHomologySphere) : Prop :=
  ∃ Φ : Y.sphere ≃ₜ L.Surgered, (∀ x, ∃ h : X.knot.toFun x ∈ L.tubeExterior,
      Φ (Y.knot.toFun x) = Quot.mk _ (.inl ⟨X.knot.toFun x, h⟩)) ∧
    ∀ β ∈ SkeinCube.orientedCharts X.sphere.orientation, ∀ β' : C(SkeinCube, Y.sphere),
      (∀ p, ∃ h : β p ∈ L.tubeExterior, Φ (β' p) = Quot.mk _ (.inl ⟨β p, h⟩)) →
        ∃ β'' ∈ SkeinCube.orientedCharts Y.sphere.orientation, β' ∈ isotopicBalls Y.sphere β''

end KnottedHomologySphere

/-- The set `MK` of pairs `(M, K)` of an integral homology 3-sphere `M` and an oriented knot `K` in
`M`: two pairs are the same element exactly when an orientation-preserving homeomorphism of the
homology spheres carries the one oriented knot to the other.

See more: ohtsuki-problems-invariants p.44
Convention: the source speaks of a set of pairs and leaves unsaid when two pairs are the same; here they are, as usual for knots, when they are related by `KnottedHomologySphere.Equivalent`. -/
abbrev KnottedHomologySphereClass : Type 1 := Quot KnottedHomologySphere.Equivalent

abbrev KnottedHomologySphereModule (R : Type*) [CommRing R] : Type _ :=
  KnottedHomologySphereClass →₀ R

def KnottedHomologySphereModule.of (R : Type*) [CommRing R] (X : KnottedHomologySphere) :
    KnottedHomologySphereModule R :=
  Finsupp.single (Quot.mk _ X : KnottedHomologySphereClass) 1

namespace Clasper

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ((⊤ : ℕ∞) : WithTop ℕ∞) M] {P : LinkPattern 𝓜 M} {γ : P.Link} (G : Clasper γ)

def HasNullHomologousLeaves : Prop :=
  ∀ c, G.kind c = .leaf → ∀ ℓ : C(Circle, ↥(range γ.toFun)ᶜ),
    range (fun z => (ℓ z : M)) ⊆ range (G.piece c) → Abelianization.of π₁[ℓ] = 1

def HasNullHomotopicLeaves : Prop :=
  ∀ c, G.kind c = .leaf → ∀ ℓ : C(Circle, ↥(range γ.toFun)ᶜ),
    range (fun z => (ℓ z : M)) ⊆ range (G.piece c) → π₁[ℓ] = 1

def IsTreeWithNodes (d : ℕ) : Prop := G.IsTree ∧ G.degree = d + 1 ∧ ∀ c, G.kind c ≠ .diskLeaf

end Clasper

namespace KnottedHomologySphere

def IsYSurgerySum (R : Type*) [CommRing R] (X : KnottedHomologySphere) (G : Clasper X.knot)
    (x : KnottedHomologySphereModule R) : Prop :=
  ∃ (B : G.BasicReplacement X.sphere.orientation)
    (Y : Finset G.Constituent → KnottedHomologySphere),
    Y ∅ = X ∧ (∀ U ⊆ G.nodes, U.Nonempty →
      X.IsSurgeryResult (B.link.sublink {k | ∃ c ∈ U, ∃ b, G.target (k.1, b) = c}) (Y U)) ∧
    x = ∑ U ∈ G.nodes.powerset, (-1 : R) ^ U.card • KnottedHomologySphereModule.of R (Y U)

def HLMove (d : ℕ) (X Y : KnottedHomologySphere) : Prop :=
  ∃ G : Clasper X.knot, G.IsTreeWithNodes d ∧ G.HasNullHomologousLeaves ∧
    G.IsSurgeryResult X.sphere.orientation Y.sphere.orientation Y.knot.toFun

def HLEquivalent (d : ℕ) : KnottedHomologySphere → KnottedHomologySphere → Prop :=
  Relation.EqvGen fun X Y => X.Equivalent Y ∨ X.HLMove d Y

def HomotopyLoopMove (d : ℕ) (X Y : KnottedHomologySphere) : Prop :=
  ∃ G : Clasper X.knot, G.IsTreeWithNodes d ∧ G.HasNullHomotopicLeaves ∧
    G.IsSurgeryResult X.sphere.orientation Y.sphere.orientation Y.knot.toFun

def HomotopyLoopEquivalent (d : ℕ) : KnottedHomologySphere → KnottedHomologySphere → Prop :=
  Relation.EqvGen fun X Y => X.Equivalent Y ∨ X.HomotopyLoopMove d Y

end KnottedHomologySphere

namespace KnottedHomologySphereModule

variable (R : Type*) [CommRing R]

def loopFiltration (d : ℕ) : Submodule R (KnottedHomologySphereModule R) :=
  Submodule.span R {x | ∃ (X : KnottedHomologySphere) (G : Clasper X.knot), G.IsYGraphs ∧
    G.nodes.card = d ∧ G.HasNullHomologousLeaves ∧ X.IsYSurgerySum R G x}

def IsLoopFiniteType (d : ℕ) (v : KnottedHomologySphereModule R →ₗ[R] R) : Prop :=
  loopFiltration R (d + 1) ≤ LinearMap.ker v

end KnottedHomologySphereModule

structure ThreeSphereModel where
  sphere : IntegralHomologySphere
  chart : C(ℝ³, sphere)
  isOpenEmbedding_chart : Topology.IsOpenEmbedding chart
  exists_compl_range : ∃ p, (range chart)ᶜ = {p}
  chart_mem : ∀ f : C(SkeinCube, ℝ³), (∀ p, f p = !₂[(p : ℝ × ℝ × ℝ).1, (p : ℝ × ℝ × ℝ).2.1,
    (p : ℝ × ℝ × ℝ).2.2]) →
      ∃ β ∈ SkeinCube.orientedCharts sphere.orientation, chart.comp f ∈ isotopicBalls sphere β

namespace ThreeSphereModel

variable (S : ThreeSphereModel)

structure KnotMap where
  toFun : KnotType → KnottedHomologySphereClass
  toFun_mk : ∀ k : ParametrizedKnot, ∃ K : (KnottedHomologySphere.knotPattern S.sphere).Link,
    (∀ z, K.toFun (.inl ⟨(0 : Fin 1), z⟩) = S.chart (k.toFun z)) ∧
      toFun (KnotType.mk k) = Quot.mk _ ⟨S.sphere, K⟩

def KnotMap.linearMap {S : ThreeSphereModel} (ι : S.KnotMap) (R : Type*) [CommRing R] :
    (KnotType →₀ R) →ₗ[R] KnottedHomologySphereModule R :=
  Finsupp.lmapDomain R R ι.toFun

def HLPrimeMove (d : ℕ) (K K' : (KnottedHomologySphere.knotPattern S.sphere).Link) : Prop :=
  ∃ G : Clasper K, G.IsTreeWithNodes d ∧ G.HasNullHomologousLeaves ∧
    G.IsSurgeryResult S.sphere.orientation S.sphere.orientation K'.toFun ∧
    ∃ c, G.kind c = .leaf ∧ ∃ D : C(Metric.closedBall (0 : ℂ) 1, S.sphere), Function.Injective D ∧
      D '' {z | 1 / 2 ≤ ‖(z : ℂ)‖} = range (G.piece c) ∧
      Disjoint (D '' {z | ‖(z : ℂ)‖ < 1 / 2}) G.surface

def HLPrimeEquivalent (d : ℕ) :
    (KnottedHomologySphere.knotPattern S.sphere).Link →
      (KnottedHomologySphere.knotPattern S.sphere).Link → Prop :=
  Relation.EqvGen fun K K' => K.AmbientIsotopic K' ∨ S.HLPrimeMove d K K'

end ThreeSphereModel
