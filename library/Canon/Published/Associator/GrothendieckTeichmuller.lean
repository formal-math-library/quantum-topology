/-
The defining equations of the Grothendieck–Teichmüller Lie algebra.
-/
import Canon.Algebra.Lie.FreeGraded
import Canon.ChordDiagram.DrinfeldKohno
import Canon.RingTheory.GradedCompletion

/-!
# The defining equations of the Grothendieck–Teichmüller Lie algebra

The Grothendieck–Teichmüller Lie algebra `grt`, also written `grt₁`, consists of the tangential
derivations `(0, ψ)` of the free Lie algebra in two variables for which the Lie series `ψ(x, y)`
satisfies a two-cycle, a hexagon and a pentagon equation. These are the linear forms of the
equations between the values of a Drinfeld associator. They are homogeneous.

* `Published.Associator.grtSolutions`: the series that satisfy the equations.
* `Published.Associator.grtPart`: the homogeneous Lie polynomials that satisfy them.
-/

noncomputable section

open ChordDiagram.DrinfeldKohnoLieAlgebra

namespace Published.Associator

variable (R : Type*) [CommRing R]

/-- The value `ψ(a, b)` of a Lie polynomial `ψ(x, y)` at two elements of a Lie algebra, as a linear
function of `ψ`. -/
def lieValue {L : Type*} [LieRing L] [LieAlgebra R L] (a b : L) :
    FreeLieAlgebra R (Fin 2) →ₗ[R] L :=
  (FreeLieAlgebra.lift R ![a, b]).toLinearMap

/-- The part of degree `n` of the **Grothendieck–Teichmüller Lie algebra**: the Lie polynomials
`ψ(x, y)`, homogeneous of degree `n`, with

* `ψ(x, y) = -ψ(y, x)`;
* `ψ(x, y) + ψ(y, z) + ψ(z, x) = 0` for `z = -x - y`;
* `ψ(t₁₂, t₂₃ + t₂₄) + ψ(t₁₃ + t₂₃, t₃₄) = ψ(t₂₃, t₃₄) + ψ(t₁₂ + t₁₃, t₂₄ + t₃₄) + ψ(t₁₂, t₂₃)`
  in the Drinfeld–Kohno Lie algebra on four strands.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.15
Convention: the tangential derivation `(0, ψ)` is given by `ψ`; strands are numbered from 0; the coefficients form any commutative ring, the source's being a field of characteristic zero. -/
def grtPart (n : ℕ) : Submodule R (FreeLieAlgebra R (Fin 2)) :=
  let x := FreeLieAlgebra.of R (0 : Fin 2)
  let y := FreeLieAlgebra.of R (1 : Fin 2)
  let t₁₂ := gen R (0 : Fin 4) 1 (by decide)
  let t₁₃ := gen R (0 : Fin 4) 2 (by decide)
  let t₂₃ := gen R (1 : Fin 4) 2 (by decide)
  let t₂₄ := gen R (1 : Fin 4) 3 (by decide)
  let t₃₄ := gen R (2 : Fin 4) 3 (by decide)
  FreeLieAlgebra.gradedPart R (Fin 2) n ⊓
    LinearMap.eqLocus (lieValue R x y) (-lieValue R y x) ⊓
    LinearMap.ker (lieValue R x y + lieValue R y (-x - y) + lieValue R (-x - y) x) ⊓
    LinearMap.eqLocus (lieValue R t₁₂ (t₂₃ + t₂₄) + lieValue R (t₁₃ + t₂₃) t₃₄)
      (lieValue R t₂₃ t₃₄ + lieValue R (t₁₂ + t₁₃) (t₂₄ + t₃₄) + lieValue R t₁₂ t₂₃)

/-- The solutions of the defining equations of the **Grothendieck–Teichmüller Lie algebra**: the Lie
series `ψ(x, y)` with

* `ψ(x, y) = -ψ(y, x)`;
* `ψ(x, y) + ψ(y, z) + ψ(z, x) = 0` for `z = -x - y`;
* `ψ(t₁₂, t₂₃ + t₂₄) + ψ(t₁₃ + t₂₃, t₃₄) = ψ(t₂₃, t₃₄) + ψ(t₁₂ + t₁₃, t₂₄ + t₃₄) + ψ(t₁₂, t₂₃)`
  in the Drinfeld–Kohno Lie algebra on four strands.

A series is given by the sequence of its homogeneous terms.

See more: alekseev-torossian-kashiwara-vergne-drinfeld-associators p.15
Convention: the tangential derivation `(0, ψ)` is given by `ψ`; the equations are homogeneous, so a series satisfies them exactly when its terms do; strands are numbered from 0; the coefficients form any commutative ring, the source's being a field of characteristic zero. -/
def grtSolutions : Submodule R (ℕ → FreeLieAlgebra R (Fin 2)) :=
  GradedCompletion.space (grtPart R)

end Published.Associator
