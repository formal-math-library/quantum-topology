import Canon.Other.Proofs.Lemmas.QuantumGroup.HopfLinkTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.DaggerTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.FormStar
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace

/-!
# The adjoint on modules of type one preserves negligible morphisms

At `|ζ| = 1` the star inverts `K_{2ρ}`, and on modules of type one traces after `K_{2ρ}` and after
its inverse agree. So in a ribbon class of such modules with the braiding and twist of the
R-matrix the adjoint of a negligible morphism is negligible.

## Main statements

* `Canon.LusztigSpecialisation.trace_star_pivotalElement`
* `Canon.LusztigSpecialisation.isNegligible_dagger`
-/

open CategoryTheory MonoidalCategory ComplexConjugate

noncomputable section

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type u} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}

omit [Fintype I] in
/-- The star of `K_{2ρ}` is its inverse. -/
theorem star_pivotalElement_mul (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) :
    star hζ (pivotalElement D ζ) * pivotalElement D ζ = 1 := by
  have e : lusztigForm.K D (-D.twoRho) * lusztigForm.K D D.twoRho = 1 :=
    Subtype.ext (by simp [lusztigForm.K, QuantumGroup.K_mul_K])
  rw [pivotalElement, star_ofForm, lusztigForm.star_K, ← map_mul, e, map_one]

omit [Fintype I] in
/-- On a module of type one traces after `K_{2ρ}` and after its star agree. -/
theorem trace_star_pivotalElement (hD : D.IsFiniteType)
    (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ)) {X : FinDimModule ℂ (LusztigSpecialisation D ζ)}
    (hX : IsTypeOne D ζ X) (f : X ⟶ X) :
    LinearMap.trace ℂ X (X.action (star hζ (pivotalElement D ζ)) ∘ₗ f.hom.hom.hom) =
      LinearMap.trace ℂ X (X.action (pivotalElement D ζ) ∘ₗ f.hom.hom.hom) := by
  let f' : X →ₗ[LusztigSpecialisation D ζ] X :=
    ⟨f.hom.hom.hom.toAddHom, fun u x => LinearMap.congr_fun (f.comm u) x⟩
  exact (trace_pivotalElement_comp hD hX f'
    (g' := X.action (star hζ (pivotalElement D ζ))) fun x => by
      rw [FinDimModule.smul_def, ← Module.End.mul_apply, ← map_mul, star_pivotalElement_mul hζ,
        map_one]
      rfl).symm

variable (P : ObjectProperty (FinDimModule ℂ (LusztigSpecialisation D ζ))) [P.IsMonoidal]
  [IsClosedUnderRightDuals P] [BraidedCategory P.FullSubcategory]

attribute [local instance] DualClosed.rightRigidCategory

variable [RibbonCategory P.FullSubcategory] {s : ℂˣ} {word : List I}

/-- In a ribbon class of modules with the braiding and twist of the R-matrix the adjoint of a
negligible morphism is negligible. -/
theorem isNegligible_dagger (hD : D.IsFiniteType) (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ))
    (hβ : ∀ X Y : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word X.obj Y.obj (β_ X Y).hom.hom.hom.hom.hom)
    (hθ : ∀ X : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word X.obj (RibbonCategory.twist X).hom.hom.hom.hom.hom)
    {A B : FinDimModule.FormObject P (star (D := D) hζ)} {f : A.obj ⟶ B.obj}
    (hf : IsNegligible f) : IsNegligible (FinDimModule.FormObject.dagger f) :=
  FinDimModule.FormObject.isNegligible_dagger (g := pivotalElement D ζ)
    (fun X g => catTrace_apply_one_eq_trace P hD (hβ _ _) (hθ X) g)
    (fun X g => trace_star_pivotalElement hD hζ (hθ X).2.2.2.1 g.hom) hf

end Canon.LusztigSpecialisation

end
