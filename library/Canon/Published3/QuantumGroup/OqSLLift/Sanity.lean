/-
Tests for the algebra homomorphisms from the quantum coordinate ring of SL(n).
-/
import Canon.Published3.QuantumGroup.OqSLLift
import Canon.Published3.QuantumGroup.SLPoint.Sanity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for the algebra homomorphisms from the quantum coordinate ring of `SL(n)`
-/

namespace Published3.OqSLLiftSanity

open QuantumGroup
open scoped TensorProduct

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ} {B : Type*} [Ring B] [Algebra R B]

/-- The homomorphism of a point sends the generators to its entries. -/
theorem lift_x (X : {X : Fin n → Fin n → B // IsQuantumSLPoint q X}) (i j : Fin n) :
    Published3.OqSL.lift q n B X (OqSL.x i j) = X.1 i j :=
  OqSL.lift_x X.1 (rel_iff.2 ⟨X.2.1, X.2.2⟩) i j

/-- The homomorphism is determined by the images of the generators. -/
theorem lift_unique (X : {X : Fin n → Fin n → B // IsQuantumSLPoint q X})
    (f : (OqSL R q n).1 →ₐ[R] B) (hf : ∀ i j, f (OqSL.x i j) = X.1 i j) :
    f = Published3.OqSL.lift q n B X :=
  OqSL.hom_ext fun i j => (hf i j).trans (lift_x X i j).symm

/-- The restriction to the centre on the generators. -/
theorem restrictCentre_x (i j : Fin n) :
    Published3.OqSL.restrictCentre q n (OqSL.x i j) = if i = j then .single 1 1 else 0 :=
  lift_x _ i j

/-- The restriction to the centre is a homomorphism of bialgebras. -/
theorem comul_restrictCentre (a : (OqSL R q n).1) :
    Coalgebra.comul (R := R) (Published3.OqSL.restrictCentre q n a) =
      Algebra.TensorProduct.map (Published3.OqSL.restrictCentre q n)
        (Published3.OqSL.restrictCentre q n) (Coalgebra.comul (R := R) a) := by
  have h : (Bialgebra.comulAlgHom R _).comp (Published3.OqSL.restrictCentre q n) =
      (Algebra.TensorProduct.map (Published3.OqSL.restrictCentre q n)
        (Published3.OqSL.restrictCentre q n)).comp (Bialgebra.comulAlgHom R _) := by
    refine OqSL.hom_ext fun i j => ?_
    have h1 : Coalgebra.comul (R := R) (OqSL.x i j : (OqSL R q n).1) =
        ∑ k, OqSL.x i k ⊗ₜ[R] OqSL.x k j := OqSL.coalgebra_comul_x i j
    by_cases hij : i = j
    · subst hij
      simp [restrictCentre_x, h1, TensorProduct.ite_tmul]
    · simp [restrictCentre_x, h1, TensorProduct.ite_tmul, hij]
  exact DFunLike.congr_fun h a

/-- The restriction to the centre is central: a function can be restricted in the first or in the
second factor of its coproduct. -/
theorem restrictCentre_central (a : (OqSL R q n).1) :
    (Published3.OqSL.restrictCentre q n).toLinearMap.rTensor _ (Coalgebra.comul (R := R) a) =
      TensorProduct.comm R _ _ ((Published3.OqSL.restrictCentre q n).toLinearMap.lTensor _
        (Coalgebra.comul (R := R) a)) := by
  have h : (Algebra.TensorProduct.map (Published3.OqSL.restrictCentre q n)
        (AlgHom.id R (OqSL R q n).1)).comp (Bialgebra.comulAlgHom R _) =
      ((Algebra.TensorProduct.comm R _ _).toAlgHom.comp (Algebra.TensorProduct.map
        (AlgHom.id R (OqSL R q n).1) (Published3.OqSL.restrictCentre q n))).comp
          (Bialgebra.comulAlgHom R _) := by
    refine OqSL.hom_ext fun i j => ?_
    have h1 : Coalgebra.comul (R := R) (OqSL.x i j : (OqSL R q n).1) =
        ∑ k, OqSL.x i k ⊗ₜ[R] OqSL.x k j := OqSL.coalgebra_comul_x i j
    simp [restrictCentre_x, h1, TensorProduct.ite_tmul]
  exact DFunLike.congr_fun h a

end Published3.OqSLLiftSanity
