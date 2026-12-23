import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Based quantum tori

For a unit `u` of a commutative ring `R` and an integer square matrix `L`, the quantum torus
`BasedQuantumTorus u L` is the `R`-algebra presented by monomials `M^a`, `a : ι → ℤ`, subject to
`M^0 = 1` and `M^a * M^b = u ^ (aᵀ L b) • M^(a + b)`. That the monomials form a basis is shown
in `Canon.Lemmas.Skein.BasedQuantumTorus.Basis`.
-/

namespace Canon

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R]

/-- The defining relations between formal monomials: the monomial with exponent `0` is the unit,
and two monomials multiply to `u ^ (aᵀ L b)` times the monomial of the sum of their exponents. -/
def BasedQuantumTorus.Rel (u : Rˣ) (L : Matrix ι ι ℤ) (x y : FreeAlgebra R (ι → ℤ)) : Prop :=
  (x = FreeAlgebra.ι R 0 ∧ y = 1) ∨
    ∃ a b : ι → ℤ, x = FreeAlgebra.ι R a * FreeAlgebra.ι R b ∧
      y = ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) • FreeAlgebra.ι R (a + b)

/-- The based quantum torus of a unit `u` (playing the role of `q ^ (1/2)`) and an integer matrix
`L`: the `R`-algebra with monomials `M^a`, `a : ι → ℤ`, in which `M^0 = 1` and
`M^a * M^b = u ^ (aᵀ L b) • M^(a + b)`. The monomials form a basis (`BasedQuantumTorus.basis`).


-/
def BasedQuantumTorus (u : Rˣ) (L : Matrix ι ι ℤ) : Type _ :=
  RingQuot (BasedQuantumTorus.Rel u L)

namespace BasedQuantumTorus

variable (u : Rˣ) (L : Matrix ι ι ℤ)

noncomputable instance : Ring (BasedQuantumTorus u L) := inferInstanceAs (Ring (RingQuot _))

noncomputable instance : Algebra R (BasedQuantumTorus u L) :=
  inferInstanceAs (Algebra R (RingQuot _))

/-- The quotient map from formal combinations of products of monomials. -/
noncomputable def mk : FreeAlgebra R (ι → ℤ) →ₐ[R] BasedQuantumTorus u L :=
  RingQuot.mkAlgHom R (Rel u L)

theorem mk_rel {x y : FreeAlgebra R (ι → ℤ)} (h : Rel u L x y) : mk u L x = mk u L y :=
  RingQuot.mkAlgHom_rel R h

theorem mk_surjective : Function.Surjective (mk u L) :=
  RingQuot.mkAlgHom_surjective R (Rel u L)

/-- The monomial `M^a` of a quantum torus, the class of the formal monomial with exponent `a`.

-/
noncomputable def monomial (a : ι → ℤ) : BasedQuantumTorus u L :=
  mk u L (FreeAlgebra.ι R a)

/-- The distinguished generator `M^(e_i)` of a quantum torus.

-/
noncomputable def gen [DecidableEq ι] (i : ι) : BasedQuantumTorus u L :=
  monomial u L (Pi.single i 1)

end BasedQuantumTorus

end Canon
