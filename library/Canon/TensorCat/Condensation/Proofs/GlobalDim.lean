import Canon.FurtherTheorems.LocalModules.Proofs.NormalisedMatrices
import Canon.TensorCat.Condensation.Statements

/-!
# The global dimension of the category of local modules

The proof of `TensorCat.premodularDim_localMod_of_isCondensable`.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]

/-- The proof of the statement on the global dimension of local modules.

Route: in Kirillov–Ostrik, Theorem 4.5, the algebra is rigid by hypothesis, and the local modules
are modular by Lemma 4.6 there, on the square of the S-matrix. Here the dimension of the algebra is
non-zero by `TensorCat.IsCondensable.ribbonScalarDim_ne_zero`, from the separability section, and
the local modules are modular (`TensorCat.LocalMod.isModularTensorCategory_twistIso`) by Müger's
criterion (`TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`) and their
trivial Müger centre (`TensorCat.LocalMod.hasTrivialMugerCenter`). The dimensions of modules
(Theorem 1.18 there) are `TensorCat.LocalMod.ribbonScalarDim_twistIso_eq_div`. Departure: where the
source computes with S-matrices, the formula follows here as in Davydov–Müger–Nikshych–Ostrik: the
centre of the category of modules is the Deligne product of the category and the local modules
(`TensorCat.LocalMod.isDeligneProduct_central_prod_centerLift`), its dimension is the square of that
of the modules (`TensorCat.globalDim_drinfeldCenter_eq_sq`), which is that of the category divided
by that of the algebra (`TensorCat.ProjMod.globalDim_mul_ribbonScalarDim`), so
`TensorCat.LocalMod.globalDim_mul_sq_ribbonScalarDim`. The Gauss sum `τ⁻` is counted over the simple
modules (`TensorCat.LocalMod.gaussSumAux_inv_twistIso`). On those that are not local the inverse
twist has trace zero, in the place of Lemma 4.3 there
(`TensorCat.RightMod.endScalar_ribbonTrace_inv_app_eq_zero`): as in Theorem 3.2, a module is local
if the twist is a module map (`TensorCat.RightMod.isLocal_of_act_comp_twist`). Then `τ⁺` follows
from `τ⁺ τ⁻ = dim` (`TensorCat.LocalMod.gaussSum_twistIso`). That the two maps between the
Grothendieck rings commute with the normalised matrices is Theorem 4.1 there
(`FurtherTheorems.Condensation.normalised_twistIso`); the S-matrix of a free module and a local one,
which the source compares by graphs, is compared by the trace of the twist
(`FurtherTheorems.Condensation.endScalar_sPairing_forget`). -/
theorem premodularDim_localMod_of_isCondensable_proved [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsModularTensorCategory k θ) (A : C) [MonObj A] [IsCommMonObj A]
    (hA : IsCondensable k A) (hθA : θ.hom.app A = 𝟙 A) :
    haveI : IsFusion k C := hC.1.1
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    ribbonScalarDim k θ A ≠ 0 ∧
      let L := Published5.LocalModules.ribbonCategory (hA.isRigidAlgebra hC.1.2 hθA) hθA
      let _ : RightRigidCategory (LocalMod A) := L.rightRigid
      let θA : 𝟭 (LocalMod A) ≅ 𝟭 (LocalMod A) := L.twist
      (∀ M : LocalMod A, (θA.hom.app M).1 = θ.hom.app M.X) ∧
        IsModularTensorCategory k θA ∧
        (∀ M : LocalMod A,
          ribbonScalarDim k θA M = ribbonScalarDim k θ M.X / ribbonScalarDim k θ A) ∧
        premodularDim k θA = premodularDim k θ / ribbonScalarDim k θ A ^ 2 ∧
        (∀ ε : ℤˣ, gaussSum k θA ε = gaussSum k θ ε / ribbonScalarDim k θ A) ∧
        ∀ [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
          [Fintype (SimpleClass (LocalMod A))] [DecidableEq (SimpleClass (LocalMod A))] (D ζ : k),
          let s := D⁻¹ • dualSMatrix k θ
          let t := ζ⁻¹ • twistMatrix k θ
          let sA := (D / ribbonScalarDim k θ A)⁻¹ • dualSMatrix k θA
          let tA := ζ⁻¹ • twistMatrix k θA
          let G := LocalMod.forgetMatrix k A
          let F := LocalMod.freeMatrix k A
          (s * t) ^ 3 = s ^ 2 → s ^ 4 = 1 →
            ((sA * tA) ^ 3 = sA ^ 2 ∧ sA ^ 4 = 1) ∧
              s * G = G * sA ∧ t * G = G * tA ∧ F * s = sA * F ∧ F * t = tA * F := by
  have : IsFusion k C := hC.1.1
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have hM : HasTrivialMugerCenter C := hC.hasTrivialMugerCenter k
  have hθ : IsRibbon θ := hC.1.2
  have hL : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hM hA
  refine ⟨hA.ribbonScalarDim_ne_zero hθA, ?_⟩
  intro L _ θA
  refine ⟨fun _ => rfl, LocalMod.isModularTensorCategory_twistIso k hM hA hθ hθA,
    LocalMod.ribbonScalarDim_twistIso_eq_div k hM hA hθ.1 hθA,
    LocalMod.premodularDim_twistIso k hM hA hθ hθA,
    LocalMod.gaussSum_twistIso k hM hA hθ (hC.isModular k) hθA, ?_⟩
  intro _ _ _ _ D ζ s t sA tA G F h3 h4
  exact FurtherTheorems.Condensation.normalised_twistIso k hC hA hθA (fun _ _ => rfl) (fun _ _ => rfl)
    h3 h4

end TensorCat
