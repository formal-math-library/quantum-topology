/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.Interface.IdempotentClosure
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.Value

/-!
# The two laws of the induction

In a field with parameters `v`, `s`, the series in `Q` and `A` are read at `Q = s ^ (-2)`,
`A = v ^ 2`.  A root system has the pattern `G` when the closure in the solid torus of its braid,
of exponent sum `e`, is `s ^ e` times the image of `G` under the embedding of symmetric functions;
a germ obeys the link law when the evaluation of the closure at a transverse axis, times
`(v s) ^ n`, is `s ^ e` times its series.

## Main definitions

* `SkeinStructure.PlaneCurve.SkeinReading`.
* `SkeinStructure.PlaneCurve.SkeinReading.HasPattern`,
  `SkeinStructure.PlaneCurve.SkeinReading.HasLinkLaw`.
-/

noncomputable section

namespace SkeinStructure.PlaneCurve

open Homfly Homfly.FramedAnnulus Braid
open _root_.PlaneCurve (convergentSeries)

/-- A field with parameters, an evaluation at the unknot, an embedding of the symmetric functions
in the skein of the solid torus, and a reading of series at `Q = s ^ (-2)`, `A = v ^ 2`. -/
structure SkeinReading (K : Type) [Field K] (v s : Kˣ) where
  v_sq_ne_one : (v : K) ^ 2 ≠ 1
  s_pow_ne_one : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1
  ev : AnnulusAlgebra v s →ₗ[K] K
  isUnknotEvaluation_ev : IsUnknotEvaluation v s ev
  emb : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s
  isIdempotentClosure_emb :
    ∀ μ, IsIdempotentClosure v s μ (emb (SymmetricFunction.schur K μ))
  closure_mem_span : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    closure _ _ _ w ∈ Submodule.span K
      ((fun μ => emb (SymmetricFunction.schur K μ)) '' {μ : YoungDiagram | μ.cells.card = n})
  read : PowerSeries (Polynomial ℤ) →+* K
  read_injective : Function.Injective read
  read_X : read PowerSeries.X = (s : K) ^ (-2 : ℤ)
  read_A : read (PowerSeries.C Polynomial.X) = (v : K) ^ 2

namespace SkeinReading

variable {K : Type} [Field K] {v s : Kˣ} (R : SkeinReading K v s)

/-- A series of symmetric functions in the skein of the solid torus, Schur function by Schur
function. -/
def pattern (n : ℕ) (G : PowerSeries (MvPolynomial ℕ ℤ)) : AnnulusAlgebra v s :=
  ∑ᶠ μ : YoungDiagram, if μ.cells.card = n then
    R.read (PowerSeries.map (Int.castRingHom _) (schurSeries μ G)) •
      R.emb (SymmetricFunction.schur K μ) else 0

/-- The closure of the braid of the system is the pattern `G`. -/
def HasPattern {n : ℕ} (S : RootSystem n) (G : PowerSeries (MvPolynomial ℕ ℤ)) : Prop :=
  ∀ w : List (Fin (n - 1) × Bool), S.HasBraid (BraidGroup.mk n (FreeGroup.mk w)) →
    closure _ _ _ w =
      ((s : K) ^ Multiplicative.toAdd
        (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w)))) • R.pattern n G

/-- The evaluations of the closures at the transverse axes are the series of the germ. -/
def HasLinkLaw (f : convergentSeries) : Prop :=
  ∀ (n : ℕ) (u : ℂ × ℂ) (S : RootSystem n), IsOrder f n → ‖u.1‖ ^ 2 + ‖u.2‖ ^ 2 = 1 →
    form f n u ≠ 0 → S.IsCentred → S.Parametrizes (germFun f ∘ rotate u) →
    ∀ w : List (Fin (n - 1) × Bool), S.HasBraid (BraidGroup.mk n (FreeGroup.mk w)) →
      R.ev (closure _ _ _ w) * ((v : K) * s) ^ n =
        (s : K) ^ Multiplicative.toAdd
          (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk w))) * R.read (germSeries f)

end SkeinReading

end SkeinStructure.PlaneCurve
