/-
The bialgebra of linear chord diagrams.
-/
import Mathlib.RingTheory.Coalgebra.MulOpposite
import Canon.Lemmas.StrandChord.Comul

/-!
# The bialgebra of linear chord diagrams

The algebra `ChordAlgebra R (Fin 1)` of chord diagrams on one upward strand multiplies by
stacking, so the left factor of a product lies later along the strand.  The bialgebra of linear
chord diagrams lives on the opposite algebra, in which the left factor comes first along the
line, with the coproduct that distributes the chords of a diagram over two tensor factors.

## Main definitions

* `StrandChord.linearChordBialgebra R`: the bialgebra structure on `(ChordAlgebra R (Fin 1))ᵐᵒᵖ`.
-/

namespace StrandChord

open TensorProduct

variable (R : Type*) [CommRing R]

namespace linearChordBialgebra

/-- The comultiplication of linear chord diagrams: the coproduct of chord diagrams on one
strand, read in the opposite algebra. -/
noncomputable def comul : (ChordAlgebra R (Fin 1))ᵐᵒᵖ →ₗ[R]
    (ChordAlgebra R (Fin 1))ᵐᵒᵖ ⊗[R] (ChordAlgebra R (Fin 1))ᵐᵒᵖ :=
  TensorProduct.map (MulOpposite.opLinearEquiv R).toLinearMap
      (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ
    ChordAlgebra.comul R (Fin 1) ∘ₗ (MulOpposite.opLinearEquiv R).symm.toLinearMap

/-- The counit of linear chord diagrams: the coefficient of the diagram with no chord. -/
noncomputable def counit : (ChordAlgebra R (Fin 1))ᵐᵒᵖ →ₗ[R] R :=
  (ChordAlgebra.counit R (Fin 1)).toLinearMap ∘ₗ
    (MulOpposite.opLinearEquiv R).symm.toLinearMap

end linearChordBialgebra

/-- The **bialgebra of linear chord diagrams** over `R`.  Its elements are the finite
combinations of chord diagrams on one oriented line, of any degree, modulo four-term relations.
The product `op (of D) * op (of E)` is `op (of (E * D))`: as `E * D` stacks `E` on top of `D`,
this is the line of `D` continued by the line of `E`, each with its own chords.  The
comultiplication is the coproduct `ChordAlgebra.comul`: it sends a diagram to the sum, over all
subsets of its chord set, of the diagram on that subset tensor the diagram on the complement.
The unit is the diagram with no chord, and the counit reads off its coefficient.

See more: cdm-vassiliev-book p.116
See more: cdm-vassiliev-book p.115
See more: cdm-vassiliev-book p.116
Convention: `R` is any commutative ring (a field of characteristic zero in the source); the line is the strand `0 : Fin 1`, oriented upwards, and the carrier is the opposite of the stacking algebra, so that the left factor of a product comes first along the line. -/
@[instance_reducible]
noncomputable def linearChordBialgebra : Bialgebra R (ChordAlgebra R (Fin 1))ᵐᵒᵖ :=
  letI : Coalgebra R (ChordAlgebra R (Fin 1))ᵐᵒᵖ :=
    { comul := linearChordBialgebra.comul R
      counit := linearChordBialgebra.counit R
      coassoc := Coalgebra.coassoc (R := R) (A := (ChordAlgebra R (Fin 1))ᵐᵒᵖ)
      rTensor_counit_comp_comul :=
        Coalgebra.rTensor_counit_comp_comul (R := R) (A := (ChordAlgebra R (Fin 1))ᵐᵒᵖ)
      lTensor_counit_comp_comul :=
        Coalgebra.lTensor_counit_comp_comul (R := R) (A := (ChordAlgebra R (Fin 1))ᵐᵒᵖ) }
  Bialgebra.mk' R (ChordAlgebra R (Fin 1))ᵐᵒᵖ (map_one (ChordAlgebra.counit R (Fin 1)))
    (fun {a b} => (map_mul (ChordAlgebra.counit R (Fin 1)) b.unop a.unop).trans (mul_comm _ _))
    (by
      change TensorProduct.map _ _ (ChordAlgebra.comul R (Fin 1) 1) = _
      rw [ChordAlgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul]
      rfl)
    (fun {a b} => by
      change TensorProduct.map _ _ (ChordAlgebra.comul R (Fin 1) (b.unop * a.unop)) =
        TensorProduct.map _ _ (ChordAlgebra.comul R (Fin 1) a.unop) *
          TensorProduct.map _ _ (ChordAlgebra.comul R (Fin 1) b.unop)
      rw [ChordAlgebra.comul_mul]
      generalize ChordAlgebra.comul R (Fin 1) a.unop = x
      generalize ChordAlgebra.comul R (Fin 1) b.unop = y
      induction x with
      | zero => simp
      | tmul p q =>
        induction y with
        | zero => simp
        | tmul r s => simp
        | add u v hu hv => rw [map_add, mul_add, ← hu, ← hv, add_mul, map_add]
      | add u v hu hv => rw [map_add, add_mul, ← hu, ← hv, mul_add, map_add])

end StrandChord
