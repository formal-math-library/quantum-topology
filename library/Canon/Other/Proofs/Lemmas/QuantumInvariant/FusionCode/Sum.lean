import Canon.Other.Proofs.Lemmas.Category.Modular.Simple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Term
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# Weights of colourings and the dimension of the family

Without circles free of crossings a colouring is weighted by the product of the dimensions. Over
the classes of simple objects of a spherical fusion category the factor of a circle without
crossings is the global dimension.

## Main results

* `Canon.CrossingCode.colourWeight_of_ne_nil`: the weight;
* `Canon.familyDimension_rep`: the factor is the global dimension.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u t

section Sum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] (k : Type w) [Field k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  {ι : Type t} [Fintype ι] (J : ι → C) {g g' n : ℕ} {c : CrossingCode g g' n}

namespace CrossingCode

omit [Fintype ι] in
/-- Without circles free of crossings the weight of a colouring is the product of the
dimensions. -/
theorem colourWeight_of_ne_nil (hne : ∀ i, c.upper i ≠ []) (col : Fin g → ι) :
    c.colourWeight k J col = ∏ i, qdim k (J (col i)) :=
  Finset.prod_congr rfl fun i _ => by rw [if_neg (hne i), mul_one]

end CrossingCode

end Sum

/-- Over the classes of simple objects the dimension of the family is the global dimension. -/
theorem familyDimension_rep (k : Type w) [Field k] [IsAlgClosed k] (A : Type u) [Category.{v} A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [RigidCategory A] [PivotalCategory A] [IsSpherical A] [IsFusionCategory k A]
    [Finite (SimpleClass A)] :
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := A)
    StateSum.familyDimension k (fun s : SimpleClass A => s.rep) = globalDim k A :=
  globalDim_eq_sum_qdim_sq.symm

end Canon
