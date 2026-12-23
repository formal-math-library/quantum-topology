import Canon.Lemmas.Links2.Skein.LaminationClass
import Canon.Skein.Bracelet.Quantum

/-!
# Quantum bangles and quantum bands of integer laminations

An integer lamination of a surface with marked points on its boundary labels elements of the
skein algebra of Muller.  Its quantum bangle is the class of the simple diagram of the lamination,
in which a curve of weight `a` is present in `a` parallel copies and all ends at a marked point
have one height.  In its quantum band the `a` parallel copies of a loop are replaced by the
Chebyshev polynomial `U_a` of the loop.

## Main definitions

* `Published2.MarkedSurface.IsQuantumBangle o P R v μ x`: the element `x` is the quantum bangle of
  the integer lamination `μ`.
* `Published2.MarkedSurface.IsQuantumBand o P R v μ x`: the element `x` is the quantum band of the
  integer lamination `μ`.
-/

open Skein
open scoped Manifold ContDiff

namespace Published2.MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)

/-- The element `x` of the skein algebra of the marked surface `(S, P)`, over `R` at the parameter
`q = v ^ 2`, is the **quantum bangle** of the integer lamination `μ`: it is `v ^ n` times the
product of the powers `⟨C⟩ ^ μ C` over the curves `C` of `μ`, taken once each in any order, where
`⟨C⟩` is the class of a tangle that stands vertically over `C` and `n` is the exponent of Muller of
the product, the signed number of its pairs of ends at one marked point.

So `x` is the class of Muller of the simple diagram that consists of `μ C` parallel copies of every
curve `C`, with simultaneous ends at the marked points.  It is the common value of all the
normalised products: neither an order of the curves nor a band over a curve is chosen.

See more: thurston-positive-basis-skein p.6
See more: muller-skein-cluster-marked-surfaces p.14
See more: muller-skein-cluster-marked-surfaces p.20
Convention: `v` is the square root `q ^ (1/2)` of Muller, and the skein algebra is taken over any ring at `q = v ^ 2`; the marked points are finitely many points of the boundary. -/
def IsQuantumBangle (R : Type*) [CommRing R] (v : Rˣ) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R (v ^ 2)) : Prop :=
  IsWeightedClass o P R v Kauffman.quantumBangle μ x

/-- The element `x` of the skein algebra of the marked surface `(S, P)`, over `R` at the parameter
`q = v ^ 2`, is the **quantum band** of the integer lamination `μ`: it is `v ^ n` times the product
over the curves `C` of `μ`, taken once each in any order, of `U_a(⟨C⟩)` for a loop and of `⟨C⟩ ^ a`
for an arc, where `a = μ C` is the weight of `C`, `⟨C⟩` is the class of a tangle that stands
vertically over `C`, and `n` is the exponent of Muller of the product, the signed number of its
pairs of ends at one marked point.  Here `U_a` is the Chebyshev polynomial of the second kind with
`U_0 = 1`, `U_1 = z`, `U_(a+1) = z U_a - U_(a-1)`.

So `x` is the quantum bangle of `μ` with `U_a(⟨C⟩)` in the place of the `a` parallel copies of a
loop `C`.

See more: thurston-positive-basis-skein p.6
See more: muller-skein-cluster-marked-surfaces p.14
See more: muller-skein-cluster-marked-surfaces p.20
Convention: `v` is the square root `q ^ (1/2)` of Muller, and the skein algebra is taken over any ring at `q = v ^ 2`; the marked points are finitely many points of the boundary; a loop is a curve of the lamination without marked point. -/
def IsQuantumBand (R : Type*) [CommRing R] (v : Rˣ) (μ : Set S →₀ ℕ)
    (x : MullerSkein o P R (v ^ 2)) : Prop :=
  IsWeightedClass o P R v Kauffman.quantumBand μ x

end Published2.MarkedSurface
