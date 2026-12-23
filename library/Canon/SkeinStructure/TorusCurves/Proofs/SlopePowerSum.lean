/-
Mapping classes permute the elements along slopes in the skein algebra of the torus.
-/
import Canon.SkeinStructure.TorusCurves.Statements
import Canon.Lemmas.SkeinStructure.Parameters
import Canon.Lemmas.SkeinStructure.TorusCurves.SlopePowerSum

/-!
# Proof that mapping classes permute the elements `P_x`
-/

noncomputable section

namespace SkeinStructure

open Matrix Homfly Homfly.TorusAlgebra

/-- The map of skeins induced by `γ ∈ SL₂(ℤ)` is an automorphism of the algebra of the thickened
torus, and takes `P_x` to `P_(γ x)`.

Route: functoriality of the map of skeins (`mappingClassMap_one`, `mappingClassMap_mul`,
`mappingClassMap_stacking`) gives the automorphism; that decoration by `γ'` followed by `γ` is
decoration by `γ γ'` (`mappingClassMap_decorate`) gives the image of `P_x`, and the independence of
the embedding (`isSlopePowerSum_unique`) gives uniqueness. Of the parameters only the infinite
order of `s` is used, for the existence of `P_x` (`zpow_parameter_ne_one`). -/
theorem exists_algEquiv_map_slopePowerSum_proved {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (_hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))
    (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ∃ Φ : TorusAlgebra v s ≃ₐ[K] TorusAlgebra v s,
      Φ.toLinearMap = mappingClassMap _ _ _ γ ∧
      ∀ x : ℤ × ℤ, x ≠ 0 →
        (∃! P, IsSlopePowerSum v s x P) ∧
        ∀ P, IsSlopePowerSum v s x P →
          IsSlopePowerSum v s (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2) (Φ P) :=
  ⟨mappingClassAlgEquiv _ _ _ γ, mappingClassAlgEquiv_toLinearMap _ _ _ γ, fun _ hx =>
    ⟨SkeinStructure.existsUnique_isSlopePowerSum v s hx fun j hj _ =>
        pow_two_mul_ne_one (fun _ hn => zpow_parameter_ne_one hs hn) j hj,
      fun _ hP => mappingClassAlgEquiv_slopePowerSum v s hP γ⟩⟩

end SkeinStructure
