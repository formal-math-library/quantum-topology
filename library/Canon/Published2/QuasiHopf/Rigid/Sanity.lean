/-
Tests for the duals of the representations of a quasi-Hopf algebra.
-/
import Canon.Hopf.FDRep.LeftDual
import Canon.Hopf.QuasiBialgebra.Sanity
import Canon.Lemmas.Links2.QuasiHopf.HopfAlgebra
import Canon.Published2.QuasiHopf.Rigid

/-!
# Tests for the duals of the representations of a quasi-Hopf algebra

For a Hopf algebra with its antipode the right duals are the known ones. The evaluations on both
sides have the expected values. For the functions on the group of order two with the associator of
value `-1` at `(-1, -1, -1)`, which is no Hopf algebra, they differ from the pairing by a sign.
-/

namespace Published2.QuasiHopfRigidSanity

open CategoryTheory TensorProduct QuasiHopf

universe u v

variable {k : Type u} {H : Type v} [Field k] [Ring H]

/-- Value. For a Hopf algebra with its antipode the right dual of a representation is the known
dual. -/
theorem rightDual_hopfAlgebra [HopfAlgebra k H] (M : Hopf.FDRep k H) :
    ((rightRigidCategory (isAntipode_baseOfBialgebra k H)).rightDual M).rightDual =
      Hopf.FDRep.dual M :=
  rfl

variable [Algebra k H] {Q : Hopf.QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}

/-- Value. The evaluation of the right dual is `φ ⊗ v ↦ φ(α v)`. -/
theorem rightDual_evaluation (h : Q.IsAntipode S α β) (M : Hopf.FDRep k H)
    (φ : Module.Dual k M.V) (v : M.V) :
    ((rightRigidCategory h).rightDual M).exact.evaluation'.1 (φ ⊗ₜ v) = φ (M.ρ α v) :=
  rfl

/-- Value. The evaluation of the left dual is `v ⊗ φ ↦ φ(a v)`, where `S(a) = α`. -/
theorem leftDual_evaluation (h : Q.IsAntipode S α β) (hS : Function.Bijective S)
    (M : Hopf.FDRep k H) (φ : Module.Dual k M.V) (v : M.V) (a : H) (ha : S a = α) :
    ((leftRigidCategory h hS).leftDual M).exact.evaluation'.1 (v ⊗ₜ φ) = φ (M.ρ a v) := by
  subst ha
  exact congrArg (fun b => φ (M.ρ b v)) ((LinearEquiv.ofBijective S hS).symm_apply_apply a)

variable (k) in
/-- The representation of the functions on the group of order two by their values at `-1`. -/
noncomputable def signRep : Hopf.FDRep k (ℤˣ → k) where
  V := k
  ρ := (Algebra.lmul k k).comp (Pi.evalAlgHom k (fun _ => k) (-1))

/-- Example. The evaluation of the right dual is minus the pairing. -/
theorem rightDual_signRep (φ : Module.Dual k k) (v : k) :
    ((rightRigidCategory (Hopf.QuasiBialgebra.isAntipode_sign (k := k))).rightDual
      (signRep k)).exact.evaluation'.1 (φ ⊗ₜ v) = -φ v := by
  refine (rightDual_evaluation _ (signRep k) φ v).trans ?_
  show φ ((if (-1 : ℤˣ) = -1 then (-1 : k) else 1) * v) = -φ v
  rw [if_pos rfl, neg_one_mul, map_neg]

/-- Example. The evaluation of the left dual is minus the pairing. -/
theorem leftDual_signRep (φ : Module.Dual k k) (v : k) :
    ((leftRigidCategory (Hopf.QuasiBialgebra.isAntipode_sign (k := k))
      Function.bijective_id).leftDual (signRep k)).exact.evaluation'.1 (v ⊗ₜ φ) = -φ v := by
  refine (leftDual_evaluation _ _ (signRep k) φ v _ rfl).trans ?_
  show φ ((if (-1 : ℤˣ) = -1 then (-1 : k) else 1) * v) = -φ v
  rw [if_pos rfl, neg_one_mul, map_neg]

end Published2.QuasiHopfRigidSanity
