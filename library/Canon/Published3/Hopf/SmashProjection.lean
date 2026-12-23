import Canon.Published3.Hopf.SmashProduct
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The projection of a smash product onto the group algebra

The counit of the first factor, applied to the coefficients of the elements `∑ x_g g` of a smash
product `K # k[Γ]`, is a map of bialgebras onto the group algebra `k[Γ]`.

## Main definition

* `Published3.SmashProduct.projection`: the projection `K # k[Γ] → k[Γ]`.
-/

open Coalgebra Bialgebra
open scoped TensorProduct

namespace Published3.SmashProduct

variable {k K A Γ : Type*} [CommRing k] [Ring K] [Bialgebra k K] [Ring A] [Bialgebra k A]
  [Group Γ] (S : SmashProduct k K A Γ)

/-- The linear map `x ↦ x g` of the first factor to the smash product, for a group element `g`. -/
def mulElt (g : Γ) : K →ₗ[k] A :=
  LinearMap.mulRight k (S.elt g : A) ∘ₗ (S.incl : K →ₗ[k] A)

lemma mulElt_apply (g : Γ) (x : K) : S.mulElt g x = S.incl x * (S.elt g : A) :=
  rfl

/-- The elements of the smash product as combinations `∑ x_g g` of group elements with coefficients
`x_g` in `K`. -/
noncomputable def combination : (Γ →₀ K) ≃ₗ[k] A :=
  LinearEquiv.ofBijective (Finsupp.lsum k S.mulElt) S.bijective_sum

lemma combination_single (g : Γ) (x : K) : S.combination (Finsupp.single g x) = S.mulElt g x :=
  Finsupp.sum_single_index (map_zero _)

lemma combination_symm_mulElt (g : Γ) (x : K) :
    S.combination.symm (S.mulElt g x) = Finsupp.single g x := by
  rw [← combination_single, LinearEquiv.symm_apply_apply]

/-- Linear maps from the smash product agree when they agree on the products `x g`. -/
lemma linearMap_ext {M : Type*} [AddCommMonoid M] [Module k M] {f₁ f₂ : A →ₗ[k] M}
    (h : ∀ g x, f₁ (S.mulElt g x) = f₂ (S.mulElt g x)) : f₁ = f₂ := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨f, rfl⟩ := S.combination.surjective a
  have : f₁ ∘ₗ S.combination.toLinearMap = f₂ ∘ₗ S.combination.toLinearMap :=
    Finsupp.lhom_ext fun g x => by simpa [combination_single] using h g x
  exact LinearMap.congr_fun this f

/-- The multiplication of the smash product: `(x g) (y h) = x (g · y) g h`. -/
lemma mulElt_mul_mulElt (g h : Γ) (x y : K) :
    S.mulElt g x * S.mulElt h y = S.mulElt (g * h) (x * S.action g y) := by
  rw [mulElt_apply, mulElt_apply, mul_assoc, ← mul_assoc (S.elt g : A), S.elt_mul_incl]
  simp [mulElt_apply, mul_assoc]

/-- The comultiplication of the smash product: `Δ(x g) = ∑ x₁ g ⊗ x₂ g` when
`Δ(x) = ∑ x₁ ⊗ x₂`. -/
lemma comul_mulElt (g : Γ) (x : K) :
    comul (R := k) (S.mulElt g x) = TensorProduct.map (S.mulElt g) (S.mulElt g) (comul x) := by
  have h : LinearMap.mulRight k ((S.elt g : A) ⊗ₜ[k] (S.elt g : A)) ∘ₗ
      TensorProduct.map (S.incl : K →ₗ[k] A) (S.incl : K →ₗ[k] A) =
      TensorProduct.map (S.mulElt g) (S.mulElt g) :=
    TensorProduct.ext' fun x y => by simp [mulElt]
  rw [← h]
  simp [mulElt]

/-- The counit of `K` applied to the coefficients of an element `∑ x_g g`. -/
noncomputable def counitCoeff : A →ₗ[k] MonoidAlgebra k Γ :=
  (Finsupp.lsum k fun g => (MonoidAlgebra.lsingle g : k →ₗ[k] MonoidAlgebra k Γ) ∘ₗ counit) ∘ₗ
    S.combination.symm.toLinearMap

lemma counitCoeff_comp_mulElt (g : Γ) :
    S.counitCoeff ∘ₗ S.mulElt g = MonoidAlgebra.lsingle g ∘ₗ counit := by
  ext1 x
  rw [counitCoeff, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    combination_symm_mulElt]
  simp

lemma counitCoeff_mulElt (g : Γ) (x : K) :
    S.counitCoeff (S.mulElt g x) = MonoidAlgebra.single g (counit (R := k) x) :=
  LinearMap.congr_fun (S.counitCoeff_comp_mulElt g) x

lemma counitCoeff_one : S.counitCoeff 1 = 1 := by
  simpa [mulElt_apply, MonoidAlgebra.one_def] using S.counitCoeff_mulElt 1 1

lemma counitCoeff_mul (a b : A) : S.counitCoeff (a * b) = S.counitCoeff a * S.counitCoeff b := by
  have : (LinearMap.mul k A).compr₂ S.counitCoeff =
      (LinearMap.mul k (MonoidAlgebra k Γ)).compl₁₂ S.counitCoeff S.counitCoeff := by
    refine S.linearMap_ext fun g x => S.linearMap_ext fun h y => ?_
    have e : counit (R := k) (S.action g y) = counit (R := k) y :=
      LinearMap.congr_fun (S.action g).counit_comp y
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      mulElt_mul_mulElt, counitCoeff_mulElt, MonoidAlgebra.single_mul_single,
      Bialgebra.counit_mul, e]
  exact LinearMap.congr_fun₂ this a b

lemma counit_counitCoeff (a : A) : counit (R := k) (S.counitCoeff a) = counit a := by
  have : counit ∘ₗ S.counitCoeff = (counit : A →ₗ[k] k) := S.linearMap_ext fun g x => by
    rw [LinearMap.comp_apply, counitCoeff_mulElt]
    simp [mulElt_apply]
  exact LinearMap.congr_fun this a

lemma comul_counitCoeff (a : A) :
    TensorProduct.map S.counitCoeff S.counitCoeff (comul a) = comul (S.counitCoeff a) := by
  have : TensorProduct.map S.counitCoeff S.counitCoeff ∘ₗ comul = comul ∘ₗ S.counitCoeff :=
    S.linearMap_ext fun g x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_mulElt, ← LinearMap.comp_apply,
        ← TensorProduct.map_comp, counitCoeff_comp_mulElt, TensorProduct.map_comp,
        counitCoeff_mulElt, MonoidAlgebra.comul_single]
      exact congrArg _ (LinearMap.congr_fun (counitCoalgHom k K).map_comp_comul x)
  exact LinearMap.congr_fun this a

/-- The **projection** of a smash product `K # k[Γ]` onto the group algebra `k[Γ]`: the map of
bialgebras `ε ⊗ id`, which sends `∑ x_g g` to `∑ ε(x_g) g` for the counit `ε` of `K`.

See more: standard textbooks
Convention: The group algebra is Mathlib's `MonoidAlgebra k Γ`, whose group elements are group-like. -/
noncomputable def projection : A →ₐc[k] MonoidAlgebra k Γ :=
  .ofAlgHom (.ofLinearMap S.counitCoeff S.counitCoeff_one S.counitCoeff_mul)
    (AlgHom.ext S.counit_counitCoeff) (AlgHom.ext S.comul_counitCoeff)

end Published3.SmashProduct
