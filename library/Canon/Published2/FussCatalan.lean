/-
Fuss–Catalan planar algebras and subfactors.
-/
import Canon.Subfactor.TowerPlanarAlgebra
import Canon.TemperleyLieb.FussCatalan.PlanarMorphism
import Canon.TemperleyLieb.FussCatalan.Trace

/-!
# Fuss–Catalan planar algebras and subfactors

An intermediate subfactor `N ⊆ P ⊆ M` adds a projection to the Jones projections of `N ⊆ M`. When
nothing else lies in the higher relative commutants, these are quotients of the Fuss–Catalan
algebras of Bisch and Jones, and depend on the indices of `N ⊆ P` and `P ⊆ M` alone.

## Main definitions

* `Published2.IsFussCatalan a Φ Ψ`: the planar algebra `Φ` is the Fuss–Catalan planar algebra with
  loop values `a`, by means of the maps `Ψ`.
* `Published2.IsFussCatalanSubfactor α β N M`: the subfactor `N ⊆ M` is the free composition of two
  Temperley–Lieb–Jones subfactors of indices `α` and `β`.
-/

namespace Published2

open PlanarAlgebraB Subfactor TemperleyLiebB

universe v w

/-- The planar algebra `Φ` is the **Fuss–Catalan planar algebra** with the loop values `a` of `k`
colours. The linear maps `Ψ n` are defined on the algebras of coloured diagrams, and

* they form a morphism of planar algebras: they carry the values of tangles to values of tangles;
* they carry the reflection of diagrams to the adjoint;
* they are onto;
* their kernels consist of the negligible elements, those whose product with every element has
  trace zero.

For generic loop values there are no negligible elements, and the spaces of `Φ` have the diagrams
as bases.

See more: bisch-subfactors-planar-algebras p.5
See more: bisch-subfactors-planar-algebras p.6
Convention: the source's case is that of two colours; the loop values are complex, but only real ones occur, as adjoints are respected; the elements of `Φ` are the labels of its tangles. -/
structure IsFussCatalan {k : ℕ} [NeZero k] (a : Fin k → ℂ) {P : ℕ → Type v} [∀ n, Ring (P n)]
    [∀ n, StarRing (P n)] [∀ n, Algebra ℂ (P n)] {incl : ∀ n, P n →ₐ[ℂ] P (n + 1)}
    (Φ : Presentation ℂ P P incl) (Ψ : ∀ n, FussCatalan ℂ a n →ₗ[ℂ] P n) : Prop where
  /-- The maps respect all tangles. -/
  isPlanarMorphism : FussCatalan.IsPlanarMorphism a Φ Ψ
  /-- The maps respect adjoints. -/
  map_adjoint (n : ℕ) (x : FussCatalan ℂ a n) : Ψ n (FussCatalan.adjoint a n x) = star (Ψ n x)
  /-- The maps are onto. -/
  surjective (n : ℕ) : Function.Surjective (Ψ n)
  /-- The kernels consist of the negligible elements. -/
  map_eq_zero_iff (n : ℕ) (x : FussCatalan ℂ a n) :
    Ψ n x = 0 ↔ ∀ y, FussCatalan.markovTrace a n (x * y) = 0

/-- The subfactor `N ⊆ M` is the **Fuss–Catalan subfactor** of the indices `α` and `β`: the planar
algebra of its Jones tower, on the higher relative commutants, is the Fuss–Catalan planar algebra
with the loop values `√α` and `√β`.

This is the *free composition* of two subfactors `N ⊆ P` and `P ⊆ M` of indices `α` and `β` that
have only the Jones projections in their higher relative commutants: `N ⊆ M` has the index `α β` and
the smallest relative commutants that a chain with these indices allows.

See more: bisch-subfactors-planar-algebras p.6
See more: jones-morrison-snyder-index-5 p.38
Convention: the intermediate factor `P` is not part of the notion, and `α`, `β` are positive, as their roots have a positive product; the points on an edge have the colours `α β β α α β β α …`. -/
def IsFussCatalanSubfactor {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (α β : ℝ) (N M : VonNeumannAlgebra H) : Prop :=
  ∃ (B : Type w) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
    (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
    (incl : ∀ n, relativeCommutant (T 0) (T n) →ₐ[ℂ] relativeCommutant (T 0) (T (n + 1)))
    (Φ : Presentation ℂ (fun n => relativeCommutant (T 0) (T n))
      (fun n => relativeCommutant (T 0) (T n)) incl)
    (Ψ : ∀ n, FussCatalan ℂ ![(√α : ℂ), (√β : ℂ)] n →ₗ[ℂ] relativeCommutant (T 0) (T n)),
    IsTowerPlanarAlgebra N M (√α * √β) T e tr Φ ∧ IsFussCatalan ![(√α : ℂ), (√β : ℂ)] Φ Ψ

end Published2
