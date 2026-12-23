import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.AnnulusStackSpace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.IdentityLeft

/-!
# The straight strands are units of stacking

Stacking the class of the straight strands of a boundary value on either side of a class of
annulus graphs gives that class back.
-/

open CategoryTheory MonoidalCategory Set Function

noncomputable section

namespace Canon.StringNet

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C]
  {V W : BoundaryValue Circle C}

/-- The straight strands of `V` are a left unit of stacking. -/
theorem stackSpace_identity_left (f : AnnulusSpace k V W) :
    stackSpace k (toSpace k _ _ _ (identityGraph V)) f = f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single F r =>
    rw [← Finsupp.smul_single_one F r, Submodule.Quotient.mk_smul, map_smul]
    congr 1
    exact (stackSpace_toSpace k (identityGraph V) F).trans
      (IdentityLeft.toSpace_stackGraph_identity F k)

/-- The straight strands of `W` are a right unit of stacking. -/
theorem stackSpace_identity_right (f : AnnulusSpace k V W) :
    stackSpace k f (toSpace k _ _ _ (identityGraph W)) = f := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single G r =>
    rw [← Finsupp.smul_single_one G r, Submodule.Quotient.mk_smul, map_smul,
      LinearMap.smul_apply]
    congr 1
    exact (stackSpace_toSpace k G (identityGraph W)).trans
      (IdentityRight.toSpace_stackGraph_identity G k)

end Canon.StringNet
