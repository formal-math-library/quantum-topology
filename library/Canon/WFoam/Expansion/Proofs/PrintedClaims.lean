/-
The printed claims on expansions of w-foams and solutions of the Kashiwara–Vergne problem, as we read and formalise them, fail in Lean.
-/
import Canon.Lemmas.FurtherProofs.Refutations.EvenFoamExpansions
import Canon.Lemmas.FurtherProofs.Refutations.OrientableFoamExpansions
import Canon.WFoam.Expansion.Statements

/-!
# Expansions of w-foams and Kashiwara–Vergne solutions: the claims, as we read and formalise them, fail in Lean

**The w-tangled foams** (Bar-Natan–Dancso, Theorem 4.8). By the printed formula the Duflo function
of the solution attached to an expansion is `a = -2 c`, if the value on the cap is the exponential
of the wheels of `c`. *The witness* is an expansion that the bijection sends to an even solution.
Its Duflo function begins with `x² / 48`, like that of every solution. The equations for the values
on the vertex and on the cap give `a = 2 c`, so `-2 c` begins with `-x² / 48`. With `a = 2 c` the
theorem is true: `FurtherProofs.expansions_wTF_equiv_evenSolutions`.

**The orientable w-foams** (Theorem 4.23). *The witness* is a solution whose Duflo function has a
term of degree three. An expansion that commutes with all the operations takes a cap with a wen at
its end to the cap itself, so the Duflo function of its solution is even, and the witness is
attached to no expansion. For the operations that the printed proof uses the theorem is true:
`FurtherProofs.expansions_wTFo_equiv_solutions_of_operations`.

## Main results

* `WFoamB.expansions_wTF_equiv_even_solutions_refuted`: **Theorem 4.8, as we read and formalise it, fails in Lean.**
* `WFoamB.expansions_wTFo_equiv_solutions_refuted`: **Theorem 4.23, as we read and formalise it, fails in Lean.**
-/

universe u

namespace WFoamB

/-- **The printed sign of the Duflo function of an expansion of the w-tangled foams fails as we read it.** This
is the negation of `WFoamB.expansions_wTF_equiv_even_solutions`.

Route: the equations for the values on the vertex and on the cap
(`WFoamB.IsHomomorphicExpansion.coeff_smul_eq_two_smul_component`) and the coefficient of `x²` in a
Duflo function (`KV.coeff_two_of_isDufloFunction`). -/
theorem expansions_wTF_equiv_even_solutions_refuted :
    ¬ ((∃ Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m,
          IsHomomorphicExpansion ℚ Z ∧
            ∀ g, ArrowSpace.IsGroupLike ℚ false (Z (wTF.gen g).1 (wTF.gen g).2)) ∧
        ∃ e : {Z : ∀ α : skeletonSig.1, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m //
              IsHomomorphicExpansion ℚ Z ∧ (∀ α x, ArrowSpace.IsGroupLike ℚ false (Z α x)) ∧
                ArrowSpace.IsVSmall ℚ false Z ∧ ArrowSpace.IsWenValue ℚ Z 1} ≃
            {p : KV.tder ℚ 2 × PowerSeries ℚ // KV.IsSolution p.1 ∧
              KV.IsDufloFunction p.1 p.2 ∧ PowerSeries.constantCoeff p.2 = 0 ∧
              PowerSeries.evalNegHom p.2 = p.2},
          ∀ Z, ∃ (V : GradedCompletion (ArrowAlgebra.degreePart ℚ 2)) (c : KV.Ass ℚ (Fin 1)),
            ArrowSpace.IsVertexValue ℚ false Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1 ∧
              ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1))
                (GradedCompletion.exp
                  (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c))))
                (ArrowSpace.capValue ℚ false Z.1) ∧
              (∀ c' : KV.Ass ℚ (Fin 1),
                ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1))
                  (GradedCompletion.exp
                    (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c'))))
                  (ArrowSpace.capValue ℚ false Z.1) →
                  ∀ k, 2 ≤ k →
                    GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c' =
                      GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c) ∧
              ∀ k, PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι ℚ (0 : Fin 1) ^ k =
                (-2 : ℚ) • GradedCompletion.component (FreeAlgebra.gradedPart ℚ (Fin 1)) k c) :=
  FurtherProofs.not_expansions_wTF_equiv_even_solutions

/-- **Not every Kashiwara–Vergne solution is attached to an expansion of the orientable w-foams**
that commutes with all the operations. This is the negation of
`WFoamB.expansions_wTFo_equiv_solutions`.

Route: such an expansion has an even Duflo function
(`FurtherProofs.even_of_isVertexTangentialAut`), and there are solutions with another one
(`KV.exists_isDufloFunction_not_even`). -/
theorem expansions_wTFo_equiv_solutions_refuted :
    ¬ ∀ {K : Type u} [Field K] [CharZero K],
      (∃ Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
          IsHomomorphicExpansionO K Z ∧ ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
        ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
              IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
                ArrowSpace.IsVSmall K true Z} ≃
            {p : KV.tder K 2 × PowerSeries K // KV.IsSolution p.1 ∧ KV.IsDufloFunction p.1 p.2 ∧
              PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0},
          ∀ Z, ∃ (V : GradedCompletion (ArrowAlgebra.degreePart K 2)) (c : KV.Ass K (Fin 1)),
            ArrowSpace.IsVertexValue K true Z.1 V ∧ IsVertexTangentialAut V (e Z).1.1 ∧
              ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
                (GradedCompletion.exp
                  (ArrowAlgebra.wheelSum (Submodule.Quotient.mk (KV.tr.mk c))))
                (ArrowSpace.capValue K true Z.1) ∧
              ∀ k, PowerSeries.coeff k (e Z).1.2 • FreeAlgebra.ι K (0 : Fin 1) ^ k =
                (-2 : K) • GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 1)) k c :=
  FurtherProofs.not_expansions_wTFo_equiv_solutions

end WFoamB

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
