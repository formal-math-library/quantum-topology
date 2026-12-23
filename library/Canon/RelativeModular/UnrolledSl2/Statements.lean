import Canon.RelativeModular
import Canon.QuantumGroup.UnrolledSimple
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledTwist

/-!
# The weight modules of the unrolled quantum group of `sl(2)` form a relative modular category

Statement of the theorem of Costantino, Geer and Patureau-Mirand: at `q = exp (π i / r)` with
`r ≥ 2` not divisible by `4`, the ribbon category of finite-dimensional weight modules of the
unrolled quantum group `U_q^H sl(2)` on which `E ^ r` and `F ^ r` vanish, graded by `ℂ / 2ℤ`, is
modular relative to the image of `ℤ` in `ℂ / 2ℤ` and to the one-dimensional modules `σ ^ k`.
-/

namespace QuantumGroup

namespace UnrolledSl2

open CategoryTheory

/-- Let `r ≥ 2` be an integer not divisible by `4` and `q = exp (π i / r)`.  The category of
finite-dimensional weight modules of the unrolled quantum group `U_q^H sl(2)` on which `E ^ r`
and `F ^ r` vanish, with the tensor product and the duals of modules over a Hopf algebra, the
braiding given by the R-matrix and the twist given by the inverse of the ribbon operator, is a
relative modular category over `ℂ`: with respect to its grading by `G = ℂ / 2ℤ`, in which a
module has degree `g` when all its weights lie in the class `g`, the set `X` of the classes of
the integers, and the one-dimensional modules `σ k`, for integers `k`, on which `E` and `F` act
by zero and `H` acts by `2 k r'`, where `r' = r` for odd `r` and `r' = r / 2` for even `r`.

Catalogue: qt-thm-newst-097
First proved or stated (we believe): Costantino, Geer, Patureau-Mirand (2014), Quantum invariants of 3-manifolds via link surgery presentations and non-semi-simple categories; Blanchet, Costantino, Geer, Patureau-Mirand (2016), Non-semi-simple TQFTs, Reidemeister torsion and Kashaev's invariants; De Renzi (2017), Non-semisimple extended topological quantum field theories. -/
theorem isRelativeModular_weightModule (r : ℕ) [NeZero r] (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    RelativeModular.IsDeRenziRelativeModular ℂ (WeightModuleB.twist r) (WeightModuleB.hasDegree r)
      (Set.range fun n : ℤ => ((n : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
      (sigmaModule r) := sorry

end UnrolledSl2

end QuantumGroup
