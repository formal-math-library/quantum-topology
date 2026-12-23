/-
Lagrangian algebras are those with trivial category of local modules.
-/
import Canon.Lemmas.TensorCat.Condensation.LagrangianCriterion
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.FreeMod.GlobalDim
import Canon.TensorCat.GappedBoundary.Statements

/-!
# Proof of the criterion for a Lagrangian algebra

* `TensorCat.lagrangian_iff_localMod_isBraidedEquivalent_fgModuleCat_proved`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

universe v u

namespace TensorCat

-- the statement reads the linear structure of `FGModuleCat k` as `ModuleCat.instLinear`
attribute [local instance 1100] ModuleCat.instLinear

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The categorical dimension of a condensable algebra with trivial twist is the ratio of the
global dimensions of the category and of its right modules. -/
theorem ribbonScalarDim_eq_globalDim_div [BraidedCategory C] [RightRigidCategory C]
    [IsFusion k C] {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    [RightRigidCategory (RightMod A)] (hA : IsCondensable k A)
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ) (hA' : θ.hom.app A = 𝟙 A) :
    ribbonScalarDim k θ A = globalDim k C / globalDim k (RightMod A) := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hAr := isCondensable_revBraided k A hA
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have hP : IsFusion k (ProjMod (RevBraided.of A)) := ProjMod.isFusion k hAr
  have hA2 : (RevBraided.twist θ).hom.app (RevBraided.of A) = 𝟙 (RevBraided.of A) := by
    change θ.inv.app A = 𝟙 A
    have h := θ.hom_inv_id_app A
    rw [hA'] at h
    exact (Category.id_comp _).symm.trans h
  have h := ProjMod.globalDim_mul_ribbonScalarDim
    (RevBraided.isRibbon_twist_iff.2 hθ.2) hAr hA2
  rw [RevBraided.ribbonScalarDim_twist hθ.2] at h
  obtain ⟨F, hFm, hF, hFe⟩ := RightMod.isTensorEquivalent_projMod k A hA.2.1
  have := hF.additive
  have := hF.linear
  rw [← globalDim_eq_of_equivalence k F] at h
  rw [eq_div_iff (globalDim_ne_zero_of_charZero k (RightMod A)), mul_comm]
  exact h

/-- A connected étale algebra `A` of a non-degenerate braided fusion category is Lagrangian
exactly when its local modules are vector spaces, and exactly when every local module is a sum
of copies of `A`.

Route: Davydov–Müger–Nikshych–Ostrik, Corollary 3.32, read with global dimensions
(`TensorCat.globalDim_mul_localMod_eq_sq`), from their decomposition of the centre of `C_A`
(`TensorCat.exists_centreDecomposition_of_isTensorEquivalent`) and the dimension of a centre
(`TensorCat.globalDim_drinfeldCenter_eq_sq`); a fusion category of global dimension one is vector
spaces (`TensorCat.globalDim_eq_one_iff_forall_iso_unit`,
`TensorCat.isBraidedEquivalent_fgModuleCat_iff_globalDim_eq_one`), by positivity of squared
norms (Etingof–Nikshych–Ostrik) in place of Frobenius–Perron dimensions; `dim A` is
`dim C / dim C_A` (`TensorCat.ribbonScalarDim_eq_globalDim_div`). -/
theorem lagrangian_iff_localMod_isBraidedEquivalent_fgModuleCat_proved [BraidedCategory C]
    [RightRigidCategory C] [IsFusion k C] (hC : HasTrivialMugerCenter C) (A : C) [MonObj A]
    [IsCommMonObj A] (hA : IsCondensable k A) :
    haveI := IsMultitensor.hasCoequalizers k C
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      IsMultitensor.preservesColimits_tensorLeft k
    haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      IsMultitensor.preservesColimits_tensorRight k
    IsFusion k (RightMod A) ∧ IsFusion k (LocalMod A) ∧ globalDim k C ≠ 0 ∧
      ∀ [RightRigidCategory (RightMod A)],
        globalDim k (RightMod A) ≠ 0 ∧
        (∀ θ : 𝟭 C ≅ 𝟭 C, IsPremodular k θ → θ.hom.app A = 𝟙 A →
          ribbonScalarDim k θ A = globalDim k C / globalDim k (RightMod A)) ∧
        ((globalDim k C / globalDim k (RightMod A)) ^ 2 = globalDim k C ↔
          IsBraidedEquivalent k (LocalMod A) (FGModuleCat.{v} k)) ∧
        (IsBraidedEquivalent k (LocalMod A) (FGModuleCat.{v} k) ↔
          ∀ M : LocalMod A, ∃ (n : ℕ) (b : Bicone fun _ : Fin n => 𝟙_ (LocalMod A)),
            Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt)) := by
  have := IsMultitensor.hasCoequalizers k C
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft k
  have : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight k
  have hR : IsFusion k (RightMod A) := RightMod.isFusion_of_isCondensable k A hA
  have hL : IsFusion k (LocalMod A) := LocalMod.isFusion_of_isNondegenerate k hC hA
  refine ⟨hR, hL, globalDim_ne_zero_of_charZero k C, ?_⟩
  intro _
  let _ : RigidCategory (LocalMod A) := IsMultitensor.rigidCategory k (LocalMod A)
  have h1 := sq_div_eq_globalDim_iff_isBraidedEquivalent k hC hA
  exact ⟨globalDim_ne_zero_of_charZero k (RightMod A),
    fun θ hθ hA' => ribbonScalarDim_eq_globalDim_div hA hθ hA', h1,
    h1.symm.trans (sq_div_eq_globalDim_iff_forall_iso_biproduct k hC hA)⟩

end TensorCat
