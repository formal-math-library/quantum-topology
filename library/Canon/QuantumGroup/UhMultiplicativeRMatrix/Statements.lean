import Canon.QuantumGroup.UhMultiplicativeRMatrix
import Canon.Hadic.Quasitriangular
import Canon.RootSystem.ReducedWord
import Mathlib.Algebra.Algebra.Rat

/-!
# The multiplicative formula for the universal R-matrix

The theorem of Kirillov–Reshetikhin, Levendorskii–Soibelman and Khoroshkin–Tolstoy.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

/-- The multiplicative formula along a reduced word of the longest element, whose roots list each
positive root once, gives a universal R-matrix of `U_h(𝔤)`; it is Drinfeld's universal R-matrix,
which is unique, and does not depend on the word.

Catalogue: qt-thm-w-multiplicative-formula-for-the-universal-r-matri
First proved or stated (we believe): Rosso (1989), An analogue of P.B.W. theorem and the universal R-matrix for U_h sl(N+1) [type A]; Kirillov, Reshetikhin (1990), q-Weyl group and a multiplicative formula for universal R-matrices; Levendorskii, Soibelman (1990), Some applications of the quantum Weyl groups.
See more: standard textbooks -/
theorem multiplicativeRMatrix_isUniversalRMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (k : Type*) [Field k] [CharZero k] (C : CartanDatum I) (hC : C.IsFiniteType)
    (w : List I) (hw : C.IsLongestWord w) :
    (Function.Injective (fun r => (⇑(C.wordRoot w r) : I → ℤ)) ∧
      Set.range (fun r => (⇑(C.wordRoot w r) : I → ℤ)) = C.positiveRoots) ∧
    Hadic.IsUniversalRMatrix k (drinfeldJimboComul k C 1) (multiplicativeRMatrix k C 1 hC w) ∧
    IsDrinfeldRMatrix k C 1 hC (multiplicativeRMatrix k C 1 hC w) ∧
    (∀ R, IsDrinfeldRMatrix k C 1 hC R → R = multiplicativeRMatrix k C 1 hC w) ∧
    ∀ w' : List I, C.IsLongestWord w' →
      multiplicativeRMatrix k C 1 hC w' = multiplicativeRMatrix k C 1 hC w := sorry

end UhB

end QuantumGroup
