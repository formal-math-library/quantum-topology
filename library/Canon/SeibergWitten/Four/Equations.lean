/-
The Seiberg-Witten equations of a spin-c structure on an oriented Riemannian four-manifold.
-/
import Canon.Manifold.SelfDual
import Canon.Manifold.SpincFour.Dirac
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Seiberg-Witten equations in dimension four

For a spin-c structure `S` on an oriented Riemannian four-manifold, a configuration is a pair
`(A, ψ)` of a unitary connection on the determinant line and a smooth positive spinor.  For a
self-dual real two-form `η` the perturbed Seiberg-Witten equations are

`D_A ψ = 0`,  `ρ(F_A⁺ - iη) = ψ ⊗ ψ* - (|ψ|² / 2) Id`,

where `F_A` is the imaginary-valued curvature form of `A` and `ρ` the action of two-forms on
positive spinors.

## Main definitions

* `Manifold.SpincStructureFour.cliffordTwoForm S i x β`: the matrix of `ρ(β)`.
* `Manifold.SpincStructureFour.spinorQuadratic φ`: the matrix `φ ⊗ φ* - (|φ|² / 2) Id`.
* `Manifold.SpincStructureFour.DeterminantConnection.curvature A`: the real form `F_A / i`.
* `Manifold.SpincStructureFour.Configuration S`: the pairs `(A, ψ)`.
* `Manifold.SpincStructureFour.Configuration.IsMonopole c η`: the equations.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- The **action of two-forms on positive spinors**: in the frame `i` at `x`, the matrix
`ρ(β) = ∑_{k < l} β(b k, b l) c(b k) c(b l)`, restricted to `S⁺`, of a two-form `β` on the
tangent space at `x`, for an orthonormal basis `b`.  With `c(v) = (0, -γ(v)ᴴ; γ(v), 0)` it is
`(1/2) ∑_{k, l} β(b k, b l) (-γ(b k)ᴴ γ(b l))`.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Salamon, Spin Geometry and Seiberg-Witten Invariants, §4.8, (4.39): the action of Λ²
on positive spinors through the Clifford algebra)
Convention: `e₀ ∧ e₁` acts as `c(e₀) c(e₁)`, with `c(v)² = -g(v, v)` as in the spin-c structure; computed with Mathlib's standard orthonormal basis of the tangent space, any orthonormal basis giving the same. -/
def cliffordTwoForm (S : SpincStructureFour g o) (i : S.Index) (x : M)
    (β : TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  haveI : FiniteDimensional ℝ (TangentSpace (𝓡 4) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 4)))
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 4) x)
  (1 / 2 : ℂ) • ∑ k, ∑ l,
    (β ![b k, b l] : ℂ) • -((S.clifford i x (b k))ᴴ * S.clifford i x (b l))

/-- The **quadratic map** of Seiberg-Witten theory in dimension four: the endomorphism
`q(φ) = φ ⊗ φ* - (|φ|² / 2) Id` of positive spinors, as a matrix in a unitary frame.  It is
Hermitian and of trace zero, and `⟨q(φ) φ, φ⟩ = |φ|⁴ / 2`.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (del Rio Guerra, Seiberg-Witten invariants of non-simple type and Einstein metrics,
arXiv:math/0002243, §2, Definition 1: the quadratic map q; Nicolaescu, Notes on Seiberg-Witten
Theory)
Convention: a function of the coordinates in a unitary frame; `φ ⊗ φ*` is `v ↦ ⟨v, φ⟩ φ`, the matrix `(φ a * star (φ b))`. -/
def spinorQuadratic (φ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  vecMulVec φ (star φ) - ((star φ ⬝ᵥ φ) / 2) • 1

/-- The **curvature** of the unitary connection `A` on the determinant line, divided by `i`: the
real two-form `F` with `F_A = i F`, which near `x` is the exterior derivative `dθ` of the real
connection form of the frame chosen at `x` (frames differ on overlaps by closed forms).

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Moore, Lecture Notes on Seiberg-Witten Invariants (Revised Second Edition), §1.4:
the curvature two-form `F_A` of a unitary connection `A` on the determinant line of a spin-c
structure, the special case of line bundles of the curvature of a connection)
Convention: the real form `F_A / i`, so `(i/2π) F_A` is `-F/2π` as in `Manifold.HermitianLineConnection.HasCurvature`. -/
def DeterminantConnection.curvature {S : SpincStructureFour g o}
    (A : DeterminantConnection S) : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ :=
  fun x => extDeriv (𝓡 4) (A.form (S.indexAt x)) x

/-- A **configuration** of Seiberg-Witten theory for the spin-c structure `S`: a pair `(A, ψ)` of
a smooth unitary connection on the determinant line bundle and a smooth positive spinor field.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (del Rio Guerra, Seiberg-Witten invariants of non-simple type and Einstein metrics,
arXiv:math/0002243, §2, Definition 1: the configuration space; Nicolaescu, Notes on Seiberg-Witten
Theory; Nicolaescu, Notes on the Reidemeister Torsion)
Convention: smooth configurations, no Sobolev completion; connection forms count only on their open sets, as in `Manifold.SpincStructureFour.DeterminantConnection`. -/
structure Configuration (S : SpincStructureFour g o) where
  /-- The connection `A`. -/
  connection : DeterminantConnection S
  /-- The spinor `ψ`. -/
  spinor : S.plusSections

namespace Configuration

variable {S : SpincStructureFour g o}

/-- The configuration `(A, ψ)` **solves the Seiberg-Witten equations** perturbed by the real
self-dual two-form `η`: `D_A ψ = 0`, and at every point, in the frame chosen there,
`ρ(F_A⁺ - iη) = q(ψ)`, where `F_A = i F` is the curvature and `F⁺` the self-dual part of `F`.

See more: standard notion (Becker, On the Riemannian geometry of Seiberg-Witten moduli spaces, arXiv:0709.2084,
§2, (2.0.1)-(2.0.2): the Seiberg-Witten equations and their perturbations; Nicolaescu, Notes on
Seiberg-Witten Theory, Definition 2.1.3; Moore, Lecture Notes on Seiberg-Witten Invariants)
Convention: the perturbed curvature equation is `F_A⁺ = q(ψ) + iη`, imaginary self-dual forms read as endomorphisms of `S⁺` by `ρ`; `D_A ψ = 0` says that some operator which is the Dirac operator of `A` kills `ψ`; `η` is meant self-dual, and only such are used. -/
def IsMonopole (c : Configuration S)
    (η : (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ) : Prop :=
  (∃ D, c.connection.IsDiracOperator D ∧ D c.spinor = 0) ∧
    ∀ x, Complex.I • S.cliffordTwoForm (S.indexAt x) x
        ((selfDualPart g o c.connection.curvature - η) x) =
      spinorQuadratic (c.spinor.1 x)

end Configuration

end Manifold.SpincStructureFour
