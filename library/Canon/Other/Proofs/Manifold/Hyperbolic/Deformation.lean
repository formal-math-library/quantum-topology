import Canon.Other.Proofs.Manifold.Hyperbolic.ComplexLength
import Canon.Other.Proofs.Manifold.Hyperbolic.Cusp
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Path

/-!
# Deformations of hyperbolic structures and generalised Dehn surgery

A complete hyperbolic structure `φ : U ≃ₜ Γ \ H³` makes hyperbolic space the universal cover of
`U`, so that an arbitrary, possibly incomplete, structure on `U` is given by a developing map from
hyperbolic space to itself, equivariant for a holonomy homomorphism on `Γ`. The behaviour of such
a structure at a torus end, cusped or with a generalised surgery coefficient, is described by the
developing map near the end.
-/

noncomputable section

namespace Canon

open UpperHalfSpace3 OnePoint Topology
open scoped MatrixGroups unitInterval ENNReal

universe v

variable {ι M : Type*} [TopologicalSpace M] {U : Set M}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}

/-- A hyperbolic structure, possibly incomplete, on the manifold `Γ \ H³`, given by a developing
map and its holonomy. The group `Γ` acts freely and properly discontinuously, so hyperbolic space
is the universal cover; the developing map is a local homeomorphism of it into hyperbolic space,
equivariant for the holonomy. The charts of the structure are the developing map composed with
the local inverses of the covering map, so their changes of coordinates are holonomy isometries.


-/
structure HyperbolicDevelopingPair (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) where
  /-- The developing map. -/
  developingMap : UpperHalfSpace3 → UpperHalfSpace3
  /-- The holonomy. -/
  holonomy : Γ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
  /-- The deck transformations act freely and properly discontinuously. -/
  isUniformizingGroup : IsUniformizingGroup Γ (MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
  isLocalHomeomorph : IsLocalHomeomorph developingMap
  map_smul : ∀ (γ : Γ) (p : UpperHalfSpace3),
    developingMap (γ • p) = holonomy γ (developingMap p)

/-- The family `F` of hyperbolic structures is a deformation of the complete one: the developing
maps depend continuously on parameter and point together and start at the identity, so the
holonomy starts at the inclusion of `Γ`. -/
def IsDeformationOfComplete (F : I → HyperbolicDevelopingPair Γ) : Prop :=
  Continuous (fun x : I × UpperHalfSpace3 => (F x.1).developingMap x.2) ∧
    (F 0).developingMap = id

/-- The elements `m` and `l` of `Γ` are the meridian and the longitude of the torus `e i`: the
torus can be pushed into `U` so that a lift of the pushed torus to hyperbolic space is moved by
`m` when going once round the meridian and by `l` when going once round the longitude.


-/
def IsPeripheralPair (e : ι → Torus → M)
    (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (i : ι) (m l : Γ) : Prop :=
  ∃ (H : C(Torus × I, M)) (w : C(ℝ × ℝ, UpperHalfSpace3)),
    (∀ x, H (x, 0) = e i x) ∧
    (∀ s t, w (s + 1, t) = l • w (s, t) ∧ w (s, t + 1) = m • w (s, t)) ∧
    ∀ s t, H ((Circle.exp (2 * Real.pi * s), Circle.exp (2 * Real.pi * t)), 1) =
      φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) (w (s, t)))

/-- The structure `D` has a cusp at the torus `e i`: a neighbourhood of the end develops
isometrically onto a horoball modulo two independent parabolic translations, which are the images
of the meridian `m` and the longitude `l`.


-/
def HasCuspEnd (e : ι → Torus → M) (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (D : HyperbolicDevelopingPair Γ) (i : ι) (m l : Γ) : Prop :=
  ∃ (g : SL(2, ℂ)) (h : ℝ) (a b : ℂ) (ψ : UpperHalfSpace3 → UpperHalfSpace3),
    0 < h ∧ LinearIndependent ℝ ![a, b] ∧ ContinuousOn ψ {p | h < p.height} ∧
    (∀ p, h < p.height → D.developingMap (ψ p) = g • p ∧
      ψ (translationMatrix a • p) = m • ψ p ∧ ψ (translationMatrix b • p) = l • ψ p) ∧
    (∀ p q, h < p.height → h < q.height → ψ p ∈ MulAction.orbit Γ (ψ q) →
      ∃ j k : ℤ, p = translationMatrix (j * a + k * b) • q) ∧
    ∀ t ≥ h, cuspRegion e φ (fun _ => ψ '' {p | t < p.height}) i ∈ 𝓝ˢ (Set.range (e i))

/-- The structure `D` has at the torus `e i` the end of a generalised Dehn surgery, with complex
lengths `u` of the meridian `m` and `v` of the longitude `l`: a neighbourhood of the end develops
isometrically onto a punctured tube about a geodesic, in the universal cover of the complement of
the geodesic, modulo the translations by `u` and `v` in cylindrical coordinates.


-/
def HasSurgeryEnd (e : ι → Torus → M) (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (D : HyperbolicDevelopingPair Γ) (i : ι) (m l : Γ) (u v : ℂ) : Prop :=
  ∃ (g : SL(2, ℂ)) (R : ℝ) (ψ : ℝ × ℂ → UpperHalfSpace3),
    0 < R ∧ LinearIndependent ℝ ![u, v] ∧ ContinuousOn ψ (Set.Ioo 0 R ×ˢ Set.univ) ∧
    (∀ r ∈ Set.Ioo 0 R, ∀ w : ℂ, D.developingMap (ψ (r, w)) = g • axisCoordinates r w ∧
      ψ (r, w + u) = m • ψ (r, w) ∧ ψ (r, w + v) = l • ψ (r, w)) ∧
    (∀ x ∈ Set.Ioo 0 R ×ˢ Set.univ, ∀ y ∈ Set.Ioo 0 R ×ˢ Set.univ,
      ψ x ∈ MulAction.orbit Γ (ψ y) → ∃ j k : ℤ, x = (y.1, y.2 + j * u + k * v)) ∧
    ∀ r ∈ Set.Ioc 0 R, cuspRegion e φ (fun _ => ψ '' (Set.Ioo 0 r ×ˢ Set.univ)) i ∈
      𝓝ˢ (Set.range (e i))

/-- The behaviour of the structure `D` at the torus `e i` is that of the generalised Dehn surgery
coefficient `d`: for `∞` a cusp; for a pair `(a, b)` a surgery end whose complex lengths satisfy
the equation `a u + b v = 2 π i`.


-/
def HasSurgeryCoefficient (e : ι → Torus → M)
    (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3) (D : HyperbolicDevelopingPair Γ)
    (i : ι) (m l : Γ) (u v : ℂ) : OnePoint (ℝ × ℝ) → Prop
  | ∞ => u = 0 ∧ v = 0 ∧ HasCuspEnd e φ D i m l
  | (d : ℝ × ℝ) => HasSurgeryEnd e φ D i m l u v ∧
      (d.1 : ℂ) * u + (d.2 : ℂ) * v = 2 * Real.pi * Complex.I

/-- The point of `ℝ² ∪ {∞}` given by a Dehn surgery coefficient: a pair of coprime integers read
as a pair of real numbers, and `∞` as `∞`.

-/
def PrimitiveSurgeryCoefficient.toReal : PrimitiveSurgeryCoefficient → OnePoint (ℝ × ℝ)
  | Option.none => ∞
  | Option.some pq => ((pq.1.1 : ℝ), (pq.1.2 : ℝ))

/-- The distance of the structure `D` between the points under `p` and `q`: the infimum of the
lengths, in the developing image, of the paths from `p` to the translates of `q`. -/
def HyperbolicDevelopingPair.pathEDist (D : HyperbolicDevelopingPair Γ) (p q : UpperHalfSpace3) :
    ℝ≥0∞ :=
  ⨅ (γ : Γ) (c : Path p (γ • q)), eVariationOn (fun s => D.developingMap (c s)) Set.univ

/-- The map `k` exhibits the metric completion of `U`, with the path metric of the structure `D`,
as a complete hyperbolic manifold, the interior of `N`: that interior has a complete hyperbolic
structure in whose coordinates `k` is the developing map of `D`, the image of `k` is dense, and `k`
keeps distances. As a complete metric space in which `U` lies densely and isometrically is the
completion of `U`, this determines the interior of `N` over `U`.


-/
def IsCompletedBy (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (D : HyperbolicDevelopingPair Γ) {N : Type*} [TopologicalSpace N] (k : C(U, N)) : Prop :=
  ∃ (Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3))
    (φ' : manifoldInterior 3 N ≃ₜ MulAction.orbitRel.Quotient Γ' UpperHalfSpace3),
    IsUniformizingGroup Γ' (manifoldInterior 3 N) ∧
    (∀ p, k (φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p)) =
      φ'.symm (Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3) (D.developingMap p))) ∧
    DenseRange (fun p => Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3) (D.developingMap p)) ∧
    ∀ p q, D.pathEDist p q = ⨅ γ : Γ', edist (D.developingMap p) (γ • D.developingMap q)

/-- The deformation `F` of the complete structure `φ` induces a hyperbolic structure on the space
`M_{d₁, …, dₖ}`: at each torus the complex lengths of meridian and longitude, continued from zero
along `F`, give the last structure the coefficient `d i`; where all coefficients are `∞` or
coprime integers, the completion of that structure is the filled manifold, by an embedding of `U`
that is the inclusion of `M` up to a homotopy not leaving `U`. -/
def InducesDeformedStructure {ι : Type*} [Finite ι] {M : Type v} [TopologicalSpace M] {U : Set M}
    (e : ι → Torus → M) (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (F : I → HyperbolicDevelopingPair Γ) (d : ι → OnePoint (ℝ × ℝ)) : Prop :=
  IsDeformationOfComplete F ∧
    (∀ i, ∃ (m l : Γ) (L : C(I, ℂ × ℂ)), IsPeripheralPair e φ i m l ∧ L 0 = 0 ∧
      (∀ t, HasComplexLengths ((F t).holonomy m) ((F t).holonomy l) (L t).1 (L t).2) ∧
      HasSurgeryCoefficient e φ (F 1) i m l (L 1).1 (L 1).2 (d i)) ∧
    ∀ d' : ι → PrimitiveSurgeryCoefficient, (∀ i, d i = (d' i).toReal) →
      ∃ (N : Type v) (_ : TopologicalSpace N) (j : C(M, N))
        (f : {i : ι // (d' i).isSome} → SolidTorus → N) (k : C(U, N)),
        IsDehnFillingBy (fun i : {i : ι // (d' i).isSome} => e i.1)
          (fun i => Slope.ofCoprime _ _ ((d' i.1).get i.2).2) j f ∧
        IsCompletedBy φ (F 1) k ∧
        (j.restrict U).HomotopicWith k fun g => Set.range g ⊆ Set.range k

/-- The space `M_{d₁, …, dₖ}` of generalised Dehn surgery on the complete hyperbolic manifold `U`
carries a hyperbolic structure: the complete structure `φ` can be deformed to a structure with the
coefficient `d i` at each torus `e i`.


-/
def AdmitsDeformedStructure {ι : Type*} [Finite ι] {M : Type v} [TopologicalSpace M] {U : Set M}
    (e : ι → Torus → M) (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3)
    (d : ι → OnePoint (ℝ × ℝ)) : Prop :=
  ∃ F : I → HyperbolicDevelopingPair Γ, InducesDeformedStructure e φ F d

end Canon

end
