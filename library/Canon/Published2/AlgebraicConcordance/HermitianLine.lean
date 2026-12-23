/-
Rank one hermitian forms and their Seifert forms.
-/
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs

/-!
# Rank one hermitian forms

Levine and Milnor decompose the bilinear forms that classify knots up to concordance into hermitian
forms over fields `F[x]/(p)` with the involution `x ↦ -x`.  These are sums of forms `c y σ(z)` in
one variable.

## Main definitions

* `Published2.AlgebraicConcordance.involution p hp`: the involution of `F[x]/(p)`.
* `Published2.AlgebraicConcordance.HermitianLine F`: a rank one hermitian form.
* `Published2.AlgebraicConcordance.HermitianLine.seifertForm a`: its bilinear form over `F`.
-/

open Polynomial

noncomputable section

namespace Published2.AlgebraicConcordance

variable {F : Type*} [Field F]

/-- The **involution** `x ↦ -x` of the algebra `F[x]/(p)`, where `p` is an even polynomial.

Original citation: Milnor, On isometries of inner product spaces.
See more: standard notion (Bayer-Fluckiger, Isometries of lattices and Hasse principles, arXiv:2001.07094
(after Milnor, 1969))
Convention: the usual variable is `t = (x - 1) / (x + 1)`, and its involution `t ↦ t⁻¹`. -/
def involution (p : F[X]) (hp : p.comp (-X) = p) : AdjoinRoot p →ₐ[F] AdjoinRoot p :=
  AdjoinRoot.liftAlgHom p (Algebra.ofId F _) (-AdjoinRoot.root p) <| by
    have h : aeval (AdjoinRoot.root p) (p.comp (-X)) = 0 := by
      rw [hp, aeval_def, AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root]
    rw [aeval_comp, map_neg, aeval_X] at h
    exact h

/-- A **rank one hermitian form** `(y, z) ↦ c y σ(z)` over a field `F[x]/(p)`, where `σ` is the
involution `x ↦ -x`: a monic irreducible even polynomial `p` and a nonzero element `c` of the field
that `σ` fixes.

Original citation: Levine, Invariants of knot cobordism.
See more: standard notion (Bayer-Fluckiger, Isometries of lattices and Hasse principles, arXiv:2001.07094, 11
(after Levine, 1969))
Convention: for fields `F` of characteristic other than two. -/
structure HermitianLine (F : Type*) [Field F] where
  /-- The polynomial `p`. -/
  poly : F[X]
  monic : poly.Monic
  irreducible : Irreducible poly
  even : poly.comp (-X) = poly
  /-- The coefficient `c`. -/
  coeff : AdjoinRoot poly
  coeff_ne_zero : coeff ≠ 0
  involution_coeff : involution poly even coeff = coeff

namespace HermitianLine

instance (a : HermitianLine F) : Fact (Irreducible a.poly) := ⟨a.irreducible⟩

/-- The **Seifert form** of a rank one hermitian form: the bilinear form
`(y, z) ↦ Tr (c (1 + x⁻¹) y σ(z))` over `F`, with the trace of `F[x]/(p)` over `F`.  Its symmetric
part is `Tr (2 c y σ(z))`, and `x` is the operator that takes its skew part to its symmetric part.

Original citation: Levine, Invariants of knot cobordism.
See more: standard notion (Bayer-Fluckiger, Isometries of lattices and Hasse principles, arXiv:2001.07094, 11
(after Levine, 1969)) -/
def seifertForm (a : HermitianLine F) : LinearMap.BilinForm F (AdjoinRoot a.poly) :=
  (Algebra.traceForm F (AdjoinRoot a.poly)).compl₁₂
    (LinearMap.mulLeft F (a.coeff * (1 + (AdjoinRoot.root a.poly)⁻¹)))
    (involution a.poly a.even).toLinearMap

/-- The **signature at `z`** of a rank one hermitian form over a subfield `F` of the real numbers.
At a purely imaginary root `z` of `p` the field `F[x]/(p)` embeds in the complex numbers by
`x ↦ z`.  The involution becomes complex conjugation and the form a hermitian form `c(z) y conj(z)`
on the complex numbers, whose signature is the sign of the real number `c(z)`.  The signature is
zero at all other complex numbers.

Original citation: Milnor, On isometries of inner product spaces.
See more: standard notion (Bayer-Fluckiger, Isometries of lattices and Hasse principles, arXiv:2001.07094
(after Milnor, 1969)) -/
def signature [Algebra F ℝ] (a : HermitianLine F) (z : ℂ) : ℤ :=
  open scoped Classical in
  if h : z.re = 0 ∧ a.poly.eval₂ (algebraMap F ℂ) z = 0 then
    SignType.sign (AdjoinRoot.lift (algebraMap F ℂ) z h.2 a.coeff).re
  else 0

end HermitianLine

end Published2.AlgebraicConcordance
