import Canon.Other.Proofs.Skein.SkeinAlgebra
import Canon.Other.Proofs.Skein.CurveLift
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The Chebyshev–Frobenius homomorphism and the even skeins

For a root of unity `ζ` with `ζ⁴` of order `m` and `ε = ζ^(m²)`, the Chebyshev–Frobenius
homomorphism from the skein algebra at `ε` to the one at `ζ` threads each simple loop with `T_m`.
Here it is a property of an algebra homomorphism, built on that of threading the loops with
`T_m` for an arbitrary `m`. Also defined are the span of the even simple
diagrams and the classes of the peripheral loops.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- The skein of a simple closed curve: the class of its flat lift, at height `1/2` with the
framing upwards.
-/
def SimpleClosedCurve.skein (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (γ : SimpleClosedCurve I F) : SkeinAlgebra o R A :=
  SkeinAlgebra.mk o R A γ.flatLift

/-- An algebra map between skein algebras at two parameters threads the simple loops with the
Chebyshev polynomial `T_m`, where `T₀ = 2` and `T₁ = X`, when it sends every simple loop, the
contractible ones included, to `T_m` of the same loop. -/
def IsChebyshevThreading {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {ε ζ : Rˣ}
    (m : ℕ) (Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ) : Prop :=
  ∀ γ : SimpleClosedCurve I F,
    Ch (γ.skein o R ε) = Polynomial.aeval (γ.skein o R ζ) (Polynomial.Chebyshev.C R m)

/-- The Chebyshev–Frobenius homomorphism: `ζ` is a root of unity and, with `m` the order of `ζ⁴`,
the algebra map goes from the skein algebra at `ε = ζ^(m²)` to the one at `ζ` and sends each simple
loop to `T_m` of it. The source proves that there is exactly one.

-/
def IsChebyshevFrobenius {o : ManifoldOrientation I F} {R : Type*} [CommRing R] {ε ζ : Rˣ}
    (Ch : SkeinAlgebra o R ε →ₐ[R] SkeinAlgebra o R ζ) : Prop :=
  IsOfFinOrder ζ ∧ ε = ζ ^ (orderOf (ζ ^ 4) ^ 2) ∧ IsChebyshevThreading (orderOf (ζ ^ 4)) Ch

/-- The even skeins: the submodule spanned by the skeins of the even simple diagrams.
-/
def evenSkeins (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (SkeinAlgebra o R A) :=
  Submodule.span R ((fun D => SkeinAlgebra.mk o R A D.flatLift) ''
    {D : SimpleDiagram I F | D.IsEven})

/-- The skeins of the peripheral loops.
-/
def peripheralSkeins (o : ManifoldOrientation I F) (R : Type*) [CommRing R] (A : Rˣ) :
    Set (SkeinAlgebra o R A) :=
  (fun γ => γ.skein o R A) '' {γ : SimpleClosedCurve I F | γ.IsPeripheral}

end Canon
