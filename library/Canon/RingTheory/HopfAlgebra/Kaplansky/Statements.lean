/-
Kaplansky's sixth conjecture and the divisibility theorems of Etingof and Gelaki.
-/
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Hopf.Quasitriangular
import Canon.RingTheory.HopfAlgebra.Kaplansky
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Dimensions of irreducible representations of semisimple Hopf algebras

* `HopfAlgebra.isOfFrobeniusType_of_isSemisimpleRing`: Kaplansky's sixth conjecture, which is
  open.
* `HopfAlgebra.isOfFrobeniusType_of_isUniversalRMatrix`: the theorem of Etingof and Gelaki for
  quasitriangular semisimple Hopf algebras.
* `HopfAlgebra.finrank_drinfeldDouble_and_isOfFrobeniusType`: the dimension of the Drinfeld
  double and the divisibility for its irreducible representations.
-/

namespace HopfAlgebra

open Module TensorProduct

universe u v

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (H : Type v) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]

/-- Kaplansky's sixth conjecture: when `k` is algebraically closed with `CharZero k`, each
semisimple Hopf algebra of finite dimension is of Frobenius type.

Catalogue: qt-thm-w-kaplansky-s-sixth-conjecture
First proved or stated (we believe): Kaplansky (1975), Bialgebras. -/
theorem isOfFrobeniusType_of_isSemisimpleRing : Algebra.IsOfFrobeniusType k H := sorry

/-- The divisibility theorem of Etingof and Gelaki: the dimension of a simple module divides
the dimension of `H` as soon as the semisimple Hopf algebra `H` has a universal R-matrix `R`.

Catalogue: qt-thm-w-etingofgelaki-divisibility-theorem-for-quasitria
First proved or stated (we believe): Etingof–Gelaki (1998), Some properties of finite-dimensional semisimple Hopf algebras. -/
theorem isOfFrobeniusType_of_isUniversalRMatrix (R : H ⊗[k] H)
    (hR : Hopf.IsUniversalRMatrix k R) : Algebra.IsOfFrobeniusType k H := sorry

/-- For semisimple `H` the Drinfeld double `D(H)` has dimension `(dim H) ^ 2` and is of Frobenius
type, and indeed the dimension of each of its simple modules, which are all finite-dimensional,
divides `dim H`.

Catalogue: qt-thm-w-irreducible-representations-of-the-drinfeld-doub
Convention: `D(H)` is `Hopf.DrinfeldDouble k H` on `H* ⊗ H`, its product twisting by the inverse of the bijective antipode; besides the weaker divisibility of `(dim H) ^ 2` the sharp one of the source, `dim V ∣ dim H`, is claimed.
First proved or stated (we believe): Etingof, Gelaki (1998), Some properties of finite-dimensional semisimple Hopf algebras. -/
theorem finrank_drinfeldDouble_and_isOfFrobeniusType :
    finrank k (Hopf.DrinfeldDouble k H) = finrank k H ^ 2 ∧
      Algebra.IsOfFrobeniusType k (Hopf.DrinfeldDouble k H) ∧
      ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V]
        [Module (Hopf.DrinfeldDouble k H) V]
        [@IsScalarTower k (Hopf.DrinfeldDouble k H) V
          (@Algebra.toSMul k (Hopf.DrinfeldDouble k H) _
            (@Ring.toSemiring (Hopf.DrinfeldDouble k H) inferInstance) inferInstance) _ _],
        IsSimpleModule (Hopf.DrinfeldDouble k H) V → finrank k V ∣ finrank k H := sorry

end HopfAlgebra
