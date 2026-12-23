import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.KnotExterior
import Canon.Other.Proofs.Lemmas.Skein.LocalizedRelations
import Canon.Other.Proofs.Lemmas.Skein.MeridianAction.CoreOperator
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The skein module of a knot exterior over the polynomials in the meridian

Adding a meridian is a linear operator `x` on the skein module of the complement of a knot. Skeins
that generate it as a module over the polynomials in `x` generate the localised skein module, so
this is finitely generated when that is.

## Main results

* `Canon.Knot.meridianAction_mk`
* `Canon.Knot.exists_meridianAction`
* `Canon.Knot.localizedSkeinModule_finite`
-/

noncomputable section

open Set Function
open Canon.SolidTorus (coreComplement coreMeridianAction)
open LaurentPolynomial
open scoped Manifold ContDiff TensorProduct

-- Needed to find the ring structure of a localisation below a tensor product.
set_option maxSynthPendingDepth 3

namespace Canon.Knot

variable {K : Knot}

section Space

variable {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) τ)
  (hcore : range (fun z : Circle => τ (z, 0)) = K.1.image)
  {R : Type*} [CommRing R] (A : Rˣ)

/-- The operator that adds a meridian of the knot, through a tube in space. -/
def meridianAction :
    SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A :=
  (complementSkeinEquiv hτ hcore A).conj (coreMeridianAction hτ hi ho R A)

/-- The operator sends every link to any of its meridian extensions. -/
theorem meridianAction_mk {L U : FramedLink (𝓡 3) K.sphereComplement}
    (h : K.IsMeridianExtension L U) :
    meridianAction hτ hi ho hcore A (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U := by
  obtain ⟨L', W, ε, hε, hmer, hW, hL', hU'⟩ := h.exists_coreMeridian_union hτ hi ho hcore
  have hval : ∀ V : FramedLink (𝓡 3) (coreComplement τ),
      complementSkeinEquiv hτ hcore A (SkeinModule.mk _ R A V) =
        SkeinModule.mk _ R A (V.map (contMDiff_complementInclusion hτ hcore)
          (complementInclusion_injective hτ hcore)
          (isOrientationPreserving_complementInclusion hτ hcore).injective_mfderiv) := fun V =>
    SkeinModule.map_mk (R := R) (A := A) (contMDiff_complementInclusion hτ hcore)
      (complementInclusion_injective hτ hcore)
      (isOrientationPreserving_complementInclusion hτ hcore) V
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hL', SkeinModule.mk_eq_mk_of_isIsotopic hU', ← hval,
    ← hval, meridianAction, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply,
    SolidTorus.coreMeridianAction_mk hτ hi ho R A hε hmer hW]

end Space

/-- On the skein module of every knot exterior some linear operator adds a meridian. -/
theorem exists_meridianAction (K : Knot) {R : Type*} [CommRing R] (A : Rˣ) :
    ∃ X : SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A,
      ∀ L U, K.IsMeridianExtension L U →
        X (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U := by
  obtain ⟨τ, hτ, hi, ho, hrange, -⟩ := KnotPolynomial.exists_colouredTube A K.2
  have : Subsingleton (Fin K.1.numComponents) := Fin.subsingleton_iff_le_one.2 K.2.le
  let i₀ : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq K.2.symm⟩
  have hcore : range (fun z : Circle => τ (z, 0)) = K.1.image := by
    rw [hrange i₀]
    exact subset_antisymm (subset_iUnion (fun i => range (K.1.curve i)) i₀)
      (iUnion_subset fun i => by rw [Subsingleton.elim i i₀])
  exact ⟨meridianAction hτ hi ho hcore A, fun L U h => meridianAction_mk hτ hi ho hcore A h⟩

variable (X : SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit →ₗ[ℂ[T;T⁻¹]]
    SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit)

/-- The class in the localised module of a skein. -/
def toLocalized (K : Knot) :
    SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit →+
      K.LocalizedSkeinModule :=
  AddMonoidHom.mk' (fun s => Submodule.Quotient.mk ((1 : LocalizedMeridianRing) ⊗ₜ s))
    fun s t => (congrArg Submodule.Quotient.mk (TensorProduct.tmul_add _ s t)).trans
      (Submodule.Quotient.mk_add _)

@[simp] theorem toLocalized_mk (K : Knot) (L : FramedLink (𝓡 3) K.sphereComplement) :
    K.toLocalized (SkeinModule.mk _ _ _ L) = K.localizedClass L := rfl

/-- Scalars pass to the localised module. -/
theorem toLocalized_smul (c : ℂ[T;T⁻¹])
    (s : SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit) :
    K.toLocalized (c • s) = algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing c • K.toLocalized s := by
  show Submodule.Quotient.mk ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] (c • s)) =
    algebraMap ℂ[T;T⁻¹] LocalizedMeridianRing c • Submodule.Quotient.mk _
  rw [TensorProduct.tmul_smul, ← algebraMap_smul LocalizedMeridianRing c,
    Submodule.Quotient.mk_smul]
  rfl

variable (hX : ∀ L U, K.IsMeridianExtension L U →
  X (SkeinModule.mk _ _ _ L) = SkeinModule.mk _ _ _ U)

include hX in
/-- In the localised module the operator is multiplication by `-(M + M⁻¹)`. -/
theorem toLocalized_apply
    (s : SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit) :
    K.toLocalized (X s) = meridianValue • K.toLocalized s := by
  have h : (1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] X s -
      meridianValue • ((1 : LocalizedMeridianRing) ⊗ₜ[ℂ[T;T⁻¹]] s) ∈ K.meridianRelations := by
    rw [K.meridianRelations_eq_range X hX]
    exact ⟨(1 : LocalizedMeridianRing) ⊗ₜ s, by simp⟩
  exact (Submodule.Quotient.eq _).2 h

include hX in
/-- In the localised module a polynomial in the operator is its value at `-(M + M⁻¹)`. -/
theorem toLocalized_aeval (q : Polynomial ℂ[T;T⁻¹])
    (s : SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit) :
    K.toLocalized (Polynomial.aeval X q s) =
      Polynomial.aeval meridianValue q • K.toLocalized s := by
  induction q using Polynomial.induction_on generalizing s with
  | C c => rw [Polynomial.aeval_C, Polynomial.aeval_C, Module.algebraMap_end_apply,
      toLocalized_smul]
  | add p q hp hq => rw [map_add, LinearMap.add_apply, map_add, hp, hq, map_add, add_smul]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval X),
      map_mul (Polynomial.aeval meridianValue), Polynomial.aeval_X, Polynomial.aeval_X,
      Module.End.mul_apply, ih, toLocalized_apply X hX, smul_smul]

include hX in
/-- Skeins that span over the polynomials in `x` give classes that span the localised module. -/
theorem span_toLocalized_eq_top
    {S : Set (SkeinModule K.complementOrientation ℂ[T;T⁻¹] (isUnit_T (R := ℂ) 1).unit)}
    (hS : Submodule.span (Polynomial ℂ[T;T⁻¹]) (Module.AEval'.of X '' S) = ⊤) :
    Submodule.span LocalizedMeridianRing (K.toLocalized '' S) = ⊤ := by
  have key : ∀ y : Module.AEval' X,
      K.toLocalized ((Module.AEval'.of X).symm y) ∈
        Submodule.span LocalizedMeridianRing (K.toLocalized '' S) := fun y => by
    have hy : y ∈ Submodule.span (Polynomial ℂ[T;T⁻¹]) (Module.AEval'.of X '' S) := by
      rw [hS]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      exact Submodule.subset_span ⟨s, hs, by rw [LinearEquiv.symm_apply_apply]⟩
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | smul q y _ hy =>
      rw [Module.AEval.of_symm_smul]
      exact (toLocalized_aeval X hX q _).symm ▸ Submodule.smul_mem _ _ hy
  refine eq_top_iff.2 ?_
  rw [← K.span_range_localizedClass, Submodule.span_le]
  rintro _ ⟨L, rfl⟩
  simpa using key (Module.AEval'.of X (SkeinModule.mk _ _ _ L))

include hX in
/-- A skein module finitely generated over the polynomials in `x` has a finitely generated
localisation. -/
theorem localizedSkeinModule_finite [Module.Finite (Polynomial ℂ[T;T⁻¹]) (Module.AEval' X)] :
    Module.Finite LocalizedMeridianRing K.LocalizedSkeinModule := by
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := Polynomial ℂ[T;T⁻¹]) (M := Module.AEval' X)
  classical
  refine ⟨(t.image fun y => K.toLocalized ((Module.AEval'.of X).symm y)), ?_⟩
  rw [Finset.coe_image, ← image_image]
  refine span_toLocalized_eq_top X hX ?_
  rw [image_image]
  simpa using ht

end Canon.Knot

end
