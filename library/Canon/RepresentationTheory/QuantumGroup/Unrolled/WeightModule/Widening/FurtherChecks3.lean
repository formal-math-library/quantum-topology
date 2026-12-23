import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule.Widening.FurtherChecks2
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

universe u

namespace QuantumSl2

open Complex TensorProduct CategoryTheory

namespace WeightModule

namespace FurtherChecks3

variable {r : ℕ}

/-- The action of `U_q sl(2)` on a subspace `p` of a weight module `M` that every `ρ a` maps
into itself: `a ↦ (ρ a)|_p`.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
noncomputable def stableRestrict (M : WeightModule.{u} r) (p : Submodule ℂ M)
    (hp : ∀ a, ∀ v ∈ p, M.ρ a v ∈ p) :
    Restricted ℂ (qRootUnit r) r →ₐ[ℂ] Module.End ℂ p where
  toFun a := (M.ρ a).restrict (hp a)
  map_one' := LinearMap.ext fun v => Subtype.ext
    (show M.ρ 1 (v : M) = _ by rw [map_one]; rfl)
  map_mul' a b := LinearMap.ext fun v => Subtype.ext
    (show M.ρ (a * b) (v : M) = _ by rw [map_mul]; rfl)
  map_zero' := LinearMap.ext fun v => Subtype.ext
    (show M.ρ 0 (v : M) = _ by rw [map_zero]; rfl)
  map_add' a b := LinearMap.ext fun v => Subtype.ext
    (show M.ρ (a + b) (v : M) = _ by rw [map_add]; rfl)
  commutes' c := LinearMap.ext fun v => Subtype.ext
    (show M.ρ (algebraMap ℂ _ c) (v : M) = _ by rw [AlgHom.commutes]; rfl)

/-- The sub-weight-module of `M` on a subspace `p` stable under the action: its weight spaces
span it because those of `M` span `M` (`Module.End.genEigenspace_restrict_eq_top`).
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
noncomputable def stableSub (M : WeightModule.{u} r) (p : Submodule ℂ M)
    (hp : ∀ a, ∀ v ∈ p, M.ρ a v ∈ p) : WeightModule.{u} r where
  carrier := p
  ρ := stableRestrict M p hp
  iSup_eigenspace :=
    Module.End.genEigenspace_restrict_eq_top (k := 1) (hp _) M.iSup_eigenspace
  k_eq_qPow μ v hv := by
    have hv' : M.ρ (Restricted.gen .H) v = μ • (v : M) :=
      congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv)
    exact Subtype.ext (M.k_eq_qPow μ v (Module.End.mem_eigenspace_iff.mpr hv'))

/-- The inclusion `stableSub M p hp ⟶ M`.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
noncomputable def stableSubι (M : WeightModule.{u} r) (p : Submodule ℂ M)
    (hp : ∀ a, ∀ v ∈ p, M.ρ a v ∈ p) : stableSub M p hp ⟶ M :=
  ⟨p.subtype, fun _ => LinearMap.ext fun _ => rfl⟩

/-- A monomorphism of `C` is injective on the underlying spaces.
Catalogue: qt-def-the-c-2z-graded-ribbon-category-c-of-weight-modules. -/
theorem injective_of_mono {M N : WeightModule.{u} r} (f : M ⟶ N) [CategoryTheory.Mono f] :
    Function.Injective f.toLinearMap := by
  rw [← LinearMap.ker_eq_bot]
  have hp : ∀ a, ∀ v ∈ LinearMap.ker f.toLinearMap,
      M.ρ a v ∈ LinearMap.ker f.toLinearMap := by
    intro a v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← LinearMap.comp_apply, f.comm, LinearMap.comp_apply, hv, map_zero]
  have h0 : stableSubι M _ hp ≫ f = 0 ≫ f := by
    rw [CategoryTheory.Limits.zero_comp]
    exact Hom.ext (LinearMap.ext fun v => LinearMap.mem_ker.mp v.2)
  have hι := (CategoryTheory.cancel_mono f).mp h0
  refine eq_bot_iff.mpr fun v hv => ?_
  exact congrArg (fun g : stableSub M _ hp ⟶ M => g.toLinearMap ⟨v, hv⟩) hι

end FurtherChecks3

/-- `S_i = standardSimple r i` is a simple object of the category `C` of weight modules
(`r ≥ 2`, `0 ≤ i ≤ r − 1`): a monomorphism into `S_i` is an isomorphism if and only if it is
not `0`. A nonzero map into `S_i` is onto by `standardSimple_stable_eq_bot_or_eq_top` (its
image is stable); a monomorphism is injective; `S_i ≠ 0` since it has dimension `i + 1`.
See more: bcgp-non-semisimple-tqft, §2.1, unnumbered.
Catalogue: qt-def-the-standard-simple-modules-s-i. -/
theorem simple_standardSimple (r : ℕ) [r.AtLeastTwo] (i : Fin r) :
    CategoryTheory.Simple (standardSimple r i) where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hiso h0
      subst h0
      have h1 : CategoryTheory.CategoryStruct.id (standardSimple r i) = 0 :=
        (CategoryTheory.IsIso.inv_hom_id (0 : Y ⟶ standardSimple r i)).symm.trans
          CategoryTheory.Limits.comp_zero
      have h2 : (Pi.single 0 1 : Fin ((i : ℕ) + 1) → ℂ) 0 = (0 : Fin ((i : ℕ) + 1) → ℂ) 0 :=
        congrArg (fun g : standardSimple r i ⟶ standardSimple r i =>
          g.toLinearMap (Pi.single 0 1 : Fin ((i : ℕ) + 1) → ℂ) 0) h1
      rw [Pi.single_eq_same, Pi.zero_apply] at h2
      exact one_ne_zero h2
    · intro hf
      have hst := standardSimple_stable_eq_bot_or_eq_top r i (LinearMap.range f.toLinearMap)
        (by
          rintro a _ ⟨y, rfl⟩
          exact ⟨Y.ρ a y, by rw [← LinearMap.comp_apply, f.comm, LinearMap.comp_apply]⟩)
      have hsurj : Function.Surjective f.toLinearMap := by
        rcases hst with h | h
        · exact absurd (Hom.ext (LinearMap.range_eq_bot.mp h)) hf
        · exact LinearMap.range_eq_top.mp h
      have hinj := FurtherChecks3.injective_of_mono f
      let e := LinearEquiv.ofBijective f.toLinearMap ⟨hinj, hsurj⟩
      have he : ∀ x, f.toLinearMap (e.symm x) = x := fun x => e.apply_symm_apply x
      let g : standardSimple r i ⟶ Y := ⟨e.symm.toLinearMap, fun a => LinearMap.ext fun x => by
        apply hinj
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, he,
          ← LinearMap.comp_apply, f.comm, LinearMap.comp_apply, he]⟩
      refine ⟨⟨g, ?_, ?_⟩⟩
      · exact Hom.ext (LinearMap.ext fun y => hinj (he (f.toLinearMap y)))
      · exact Hom.ext (LinearMap.ext fun x => he x)

end WeightModule

end QuantumSl2
