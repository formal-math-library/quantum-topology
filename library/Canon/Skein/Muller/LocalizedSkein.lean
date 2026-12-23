/-
The localized skein algebra of a marked surface as a universal localization, and the
localization of the skein algebra at the monomials of a triangulation.
-/
import Canon.Skein.Muller.Cluster
import Canon.Skein.Muller.QuantumBracelet
import Canon.Skein.Muller.SkeinAlgebra
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# Localizations of the skein algebra of a marked surface

A boundary curve of a marked surface is a simple curve, not contractible, that can be pushed
into the boundary by a homotopy of curves: an arc stays fixed at its two ends, a loop stays a
loop, and neither passes over a marked point.  So the boundary curves are the arcs that join
adjacent marked points along the boundary and the loops parallel to a boundary component
without marked points.  The localized skein algebra is the universal algebra under the skein
algebra in which the class of every boundary curve is a unit.  For a triangulation of the marked
surface the localization at its monomials is the universal algebra in which the class of every
edge is a unit: the monomials are the products of these classes up to units of the ground ring,
so they are units exactly when the classes are.

Both algebras are built as quotients of a free algebra, so that they exist for every surface
and no Ore condition is assumed.

## Main definitions

* `Skein.MullerSkein.IsBoundaryCurve I P γ`: the curve `γ` is a boundary curve of `(S, P)`.
* `Skein.MullerSkein.boundaryCurveClasses o P R q`: their classes in the skein algebra.
* `Skein.MullerSkein.localizedSkeinAlgebra o P R q`: the localized skein algebra, with the map
  `Skein.MullerSkein.toLocalizedSkeinAlgebra o P R q`.
* `Skein.MullerSkein.triangulationLocalization o R v T`: the localization at the monomials of a
  triangulation, with the map `Skein.MullerSkein.toTriangulationLocalization o R v T`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.MullerSkein

/-- The relations by which the free algebra on the disjoint union of an algebra `A` and a set
`s ⊆ A` becomes the universal algebra under `A` in which every element of `s` is a unit: the
map of the first summand preserves sums, products and scalars, and the generator of the second
summand that belongs to `x ∈ s` is inverse to the image of `x` on both sides. -/
def LocalizationRel {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] (s : Set A)
    (x y : FreeAlgebra R (A ⊕ s)) : Prop :=
  (∃ a b : A, x = FreeAlgebra.ι R (.inl (a + b)) ∧
    y = FreeAlgebra.ι R (.inl a) + FreeAlgebra.ι R (.inl b)) ∨
  (∃ a b : A, x = FreeAlgebra.ι R (.inl (a * b)) ∧
    y = FreeAlgebra.ι R (.inl a) * FreeAlgebra.ι R (.inl b)) ∨
  (∃ r : R, x = FreeAlgebra.ι R (.inl (algebraMap R A r)) ∧ y = algebraMap R _ r) ∨
  (∃ a : s, x = FreeAlgebra.ι R (.inl (a : A)) * FreeAlgebra.ι R (.inr a) ∧ y = 1) ∨
  ∃ a : s, x = FreeAlgebra.ι R (.inr a) * FreeAlgebra.ι R (.inl (a : A)) ∧ y = 1

/-- The relation that says that the map from `A` preserves sums. -/
theorem LocalizationRel.map_add {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {s : Set A}
    (a b : A) : LocalizationRel s (FreeAlgebra.ι R (.inl (a + b)))
      (FreeAlgebra.ι R (.inl a) + FreeAlgebra.ι R (.inl b)) :=
  Or.inl ⟨a, b, rfl, rfl⟩

/-- The relation that says that the map from `A` preserves products. -/
theorem LocalizationRel.map_mul {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {s : Set A}
    (a b : A) : LocalizationRel s (FreeAlgebra.ι R (.inl (a * b)))
      (FreeAlgebra.ι R (.inl a) * FreeAlgebra.ι R (.inl b)) :=
  Or.inr (Or.inl ⟨a, b, rfl, rfl⟩)

/-- The relation that says that the map from `A` preserves scalars. -/
theorem LocalizationRel.map_algebraMap {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    {s : Set A} (r : R) :
    LocalizationRel s (FreeAlgebra.ι R (.inl (algebraMap R A r))) (algebraMap R _ r) :=
  Or.inr (Or.inr (Or.inl ⟨r, rfl, rfl⟩))

/-- The relation that says that the added generator is a right inverse. -/
theorem LocalizationRel.mul_inv {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {s : Set A}
    (a : s) :
    LocalizationRel s (FreeAlgebra.ι R (.inl (a : A)) * FreeAlgebra.ι R (.inr a)) 1 :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨a, rfl, rfl⟩)))

/-- The relation that says that the added generator is a left inverse. -/
theorem LocalizationRel.inv_mul {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] {s : Set A}
    (a : s) :
    LocalizationRel s (FreeAlgebra.ι R (.inr a) * FreeAlgebra.ι R (.inl (a : A))) 1 :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl, rfl⟩)))

/-- The algebra map from `A` to the quotient of the free algebra by `LocalizationRel`. -/
def localizationHom {R A : Type*} [CommRing R] [Semiring A] [Algebra R A] (s : Set A) :
    A →ₐ[R] RingQuot (LocalizationRel (R := R) s) :=
  let π := RingQuot.mkAlgHom R (LocalizationRel (R := R) s)
  { toFun a := π (FreeAlgebra.ι R (.inl a))
    map_one' := by
      have h := RingQuot.mkAlgHom_rel R (LocalizationRel.map_algebraMap (s := s) (1 : R))
      rw [map_one, map_one] at h
      exact h.trans (map_one _)
    map_mul' a b := (RingQuot.mkAlgHom_rel R (LocalizationRel.map_mul a b)).trans (map_mul π _ _)
    map_zero' := by
      have h := RingQuot.mkAlgHom_rel R (LocalizationRel.map_algebraMap (s := s) (0 : R))
      rw [map_zero, map_zero] at h
      exact h.trans (map_zero _)
    map_add' a b := (RingQuot.mkAlgHom_rel R (LocalizationRel.map_add a b)).trans (map_add π _ _)
    commutes' r := (RingQuot.mkAlgHom_rel R (LocalizationRel.map_algebraMap r)).trans
      (AlgHom.commutes π r) }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The continuous map `G` on the square `[0, 1] × [0, 1]` is a *homotopy of curves* from `γ`: it
starts at `γ`, a closed curve stays closed, and an end at a marked point stays where it is. -/
def IsBoundaryCurve.IsHomotopy (P : Set S) (γ : ℝ → S) (G : ℝ × ℝ → S) : Prop :=
  ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, G (0, t) = γ t) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (γ 0 = γ 1 → G (s, 0) = G (s, 1)) ∧
      (γ 0 ∈ P → G (s, 0) = γ 0) ∧ (γ 1 ∈ P → G (s, 1) = γ 1)

/-- The curve `γ` over `[0, 1]`, a loop or an arc between marked points, is a *boundary curve* of
the marked surface `(S, P)`, as far as its homotopy class goes: it is not contractible, and it
is homotopic to a curve in the boundary through curves that pass over no marked point, except
at the ends of an arc.  So an arc between adjacent marked points of a boundary component is a
boundary curve, and so is a loop parallel to a boundary component without marked points; an
arc along several boundary segments is none, since it would pass over a marked point, and a
curve that shrinks to a point is none.  That the curve is simple is asked where it is used. -/
def IsBoundaryCurve (I : ModelWithCorners ℝ E H) (P : Set S) (γ : ℝ → S) : Prop :=
  (∃ G, IsBoundaryCurve.IsHomotopy P γ G ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G (s, t) ∈ P → γ t ∈ P) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, G (1, t) ∈ I.boundary S) ∧
  ¬ ∃ G, IsBoundaryCurve.IsHomotopy P γ G ∧ ∀ t ∈ Icc (0 : ℝ) 1, G (1, t) = G (1, 0)

variable [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)

/-- The classes of the boundary curves in the skein algebra of the marked surface `(S, P)`: the
classes of the tangles with one component that stand vertically, at any heights, over a simple
curve that is a boundary curve (`Skein.MullerSkein.IsBoundaryCurve`). -/
def boundaryCurveClasses : Set (MullerSkein o P R q) :=
  {x | ∃ (T : MarkedTangle I P) (γ : ℝ → S) (η : ℝ → ℝ) (r : ℝ),
    IsQuantumBracelet.IsBandOver T γ η r ∧ IsBoundaryCurve I P γ ∧ x = mk o P R q T}

/-- The *localized skein algebra* of the marked surface `(S, P)`: the universal algebra with a
map from the skein algebra under which the class of every boundary curve is a unit.  It is the
quotient of a free algebra by the relations that say this, and its universal property holds for
every marked surface, without an Ore condition.

See more: muller-skein-cluster-marked-surfaces p.19
See more: muller-skein-cluster-marked-surfaces p.19
Convention: as for the skein algebra, S is any oriented manifold, P any subset and R any commutative ring with a unit q; a boundary curve is simple, not contractible and homotopic into the boundary passing over no marked point, as in the source's list; the heights of its ends change a class only by a unit. -/
def localizedSkeinAlgebra : AlgCat R :=
  AlgCat.of R (RingQuot (LocalizationRel (R := R) (boundaryCurveClasses o P R q)))

/-- The map `ι` from the skein algebra of a marked surface to its localized skein algebra, which
Muller's Proposition 5.2 shows to be injective.

See more: muller-skein-cluster-marked-surfaces p.19 -/
def toLocalizedSkeinAlgebra : MullerSkein o P R q →ₐ[R] localizedSkeinAlgebra o P R q :=
  localizationHom (boundaryCurveClasses o P R q)

section Triangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} (o : Manifold.Orientation (𝓡∂ 2) S)
  (R : Type*) [CommRing R] (v : Rˣ) {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E}

variable (T) in
/-- The classes of the edges of the triangulation `T`, boundary edges included. -/
def edgeClasses : Set (MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)) :=
  {x | ∃ e, IsEdgeClass o v T e x}

/-- The localization `Sk_q(S)[Δ⁻¹]` of the skein algebra of a marked surface, at `q = v ^ 2`, at
the monomials of a triangulation `Δ`: the universal algebra under the skein algebra in which
the class of every edge of the triangulation, boundary edge or not, is a unit.  A monomial is a
product of these classes up to a unit of the ground ring, so this is the algebra in which every
monomial of the triangulation is a unit.  Muller proves that the monomials form an Ore set,
which makes it the ring of fractions; the definition does not need this.

See more: muller-skein-cluster-marked-surfaces p.26
See more: muller-skein-cluster-marked-surfaces p.23
See more: muller-skein-cluster-marked-surfaces p.26
Convention: the triangulation is given by its triangles as in `IsTriangulation`, and the classes of its edges are those with simultaneous ends, at `q = v ^ 2`; the localization is the universal one, which at an Ore set is the Ore localization. -/
def triangulationLocalization (_hT : IsTriangulation o T) : AlgCat R :=
  AlgCat.of R (RingQuot (LocalizationRel (R := R) (edgeClasses o R v T)))

/-- The localization map `Sk_q(S) → Sk_q(S)[Δ⁻¹]` from the skein algebra of a marked surface to
its localization at the monomials of a triangulation, which Muller's Theorem 6.14 shows to be
injective.

See more: muller-skein-cluster-marked-surfaces p.26 -/
def toTriangulationLocalization (hT : IsTriangulation o T) :
    MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →ₐ[R] triangulationLocalization o R v hT :=
  localizationHom _

end Triangulation

end Skein.MullerSkein
