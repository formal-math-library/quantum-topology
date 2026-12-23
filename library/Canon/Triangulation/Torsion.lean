/-
The twisted simplicial chain complex and the Reidemeister torsion of a triangulated space.
-/
import Canon.Triangulation.TwistedBoundary
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Torsion.Acyclic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Reidemeister torsion of a triangulated space

Let `X` be a space with a base point `x₀` and a representation `ρ : π₁(X, x₀) → GL(k, F)` over a
field `F`.  A finite triangulation `T` of `X` with lifts `γ` of its simplices to the universal
covering gives the based chain complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k` of finite dimensional
vector spaces, whose boundary matrices are `TriangulationB.twistedBoundary T ρ γ`.  If this complex
is acyclic it has a torsion in `F`, a non-zero scalar; otherwise the torsion is set to `0`.

The torsion depends on the lifts and on the order of the basis, up to a sign and the determinant
of `ρ g` for some `g`, and a priori on the triangulation.  Instead of choosing, this file defines
the relation "`τ` is a torsion of `(X, ρ)`" between scalars and representations.

## Main definitions

* `TriangulationB.twistedChainComplex T ρ γ`: the twisted simplicial chain complex.
* `TriangulationB.twistedBasis T ρ γ e`: its basis of lifted simplices, ordered by `e`.
* `TriangulationB.twistedTorsion T ρ γ e`: the torsion computed from the triangulation `T`, the
  lifts `γ` and the order `e` of the basis.
* `TriangulationB.IsSimplicialTorsion x₀ ρ τ`: the scalar `τ` is a Reidemeister torsion of the
  space with coefficients twisted by `ρ`, computed from some finite triangulation.
-/

namespace TriangulationB

universe u

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {F : Type u} [Field F] {k : ℕ}

/-- The simplicial chain complex of the triangulated space `X` with coefficients twisted by the
representation `ρ : π₁(X, x₀) → GL(k, F)`: the complex `C_*(X̃) ⊗_{ℤ[π₁(X, x₀)]} F ^ k` of vector
spaces over `F`, for the universal covering `X̃` with the triangulation lifted from `T`.

Its chain space in degree `n` is the space of functions from the pairs `(s, i)`, `s` an
`n`-simplex of `T` and `i < k`, to `F`; the function that is `1` at `(s, i)` and `0` elsewhere
stands for `s̃ ⊗ eᵢ`, where `s̃` is the lift of `s` through the point of the universal covering
that `γ` gives over the least vertex of `s`.  The differential from degree `n + 1` to degree `n`
is multiplication by the matrix `TriangulationB.twistedBoundary T ρ γ n`.

See more: friedl-vidussi-survey-twisted-alexander p.3
Convention: cell structures are finite triangulations; chains are functions on the pairs of a simplex and an index below `k`; lifts and the action on coefficients are those of `TriangulationB.twistedBoundary`. -/
noncomputable def twistedChainComplex (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) : ChainComplex (ModuleCat.{u} F) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of F (T.Simplex n × Fin k → F))
    (fun n => ModuleCat.ofHom (Matrix.mulVecLin (T.twistedBoundary ρ γ n)))
    (fun n => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul,
        T.twistedBoundary_mul_twistedBoundary ρ γ n, Matrix.mulVecLin_zero]
      rfl)

/-- The basis of the twisted chain complex given by the lifted simplices: in degree `n`, the
functions that are `1` at one pair `(s, i)` and `0` elsewhere, listed in the order given by the
enumeration `e n` of these pairs. -/
noncomputable def twistedBasis (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) (n : ℕ) :
    Module.Basis (Fin (N n)) F ((T.twistedChainComplex ρ γ).X n) :=
  (Pi.basisFun F (T.Simplex n × Fin k)).reindex (e n)

/-- The torsion of the triangulated space with coefficients twisted by `ρ`, computed from the
triangulation `T`, the lifts `γ` and the order `e` of the basis: the torsion
`Torsion.acyclicTorsion` of the twisted chain complex in the basis of lifted simplices.  It is
`0` when the complex is not acyclic. -/
noncomputable def twistedTorsion (T : TriangulationB X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {N : ℕ → ℕ}
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)) : F :=
  Torsion.acyclicTorsion (T.twistedChainComplex ρ γ) (T.twistedBasis ρ γ e)

/-- The scalar `τ` is a **Reidemeister torsion** of the space `X` with coefficients twisted by
the representation `ρ : π₁(X, x₀) → GL(k, F)`, computed from a triangulation: there are a finite
triangulation `T` of `X`, lifts `γ` of its simplices to the universal covering (classes of paths
from `x₀` to the points of `X`, each simplex being lifted through the class at its least vertex)
and an order `e` of the resulting basis of every chain space, such that `τ` is the torsion
`Torsion.acyclicTorsion` of the twisted chain complex `TriangulationB.twistedChainComplex T ρ γ`
in the basis of lifted simplices.  In particular `τ = 0` when that complex is not acyclic.

It is a relation: nothing is chosen.  For a given triangulation, other lifts or another order
of the basis multiply the torsion by a sign and by the determinant of `ρ g` for some `g`.  A
space that is not path-connected has no lifts, hence no torsion.

See more: friedl-vidussi-survey-twisted-alexander p.3
Convention: cell structures are finite triangulations; the torsion of a based acyclic complex is Turaev's (`Torsion.acyclicTorsion`), so that a circle whose generator acts on `F` by `t ≠ 1` has torsion `± t ^ m * (t - 1)⁻¹`, the inverse of Milnor's. -/
def IsSimplicialTorsion (x₀ : X)
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F) (τ : F) : Prop :=
  ∃ (T : TriangulationB X) (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (N : ℕ → ℕ)
    (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)), T.twistedTorsion ρ γ e = τ

end TriangulationB
