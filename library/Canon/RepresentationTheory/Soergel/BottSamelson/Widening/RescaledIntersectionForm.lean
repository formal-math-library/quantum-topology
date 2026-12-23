import Canon.RepresentationTheory.Soergel.BottSamelson

namespace BottSamelsonWidening.RescaledIntersectionForm

open Module

local notation "𝓡ℤ" => SymmetricAlgebra ℤ (Dual ℤ ℤ)

/-- The realization of `A₁` (`W = {1, s}`) over `ℤ`: `𝔥 = ℤ`, `α_s^∨ = 2`, `α_s = id`, so
`⟨α_s^∨, α_s⟩ = 2` and `R = Sym(𝔥^*) ≅ ℤ[α_s]`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.6, unnumbered.
Catalogue: rt-con-rescaled-intersection-form-sum-bott-samelson-bimodules-posit. -/
def realA1Int : (CoxeterMatrix.A 1).Realization ℤ ℤ where
  coroot _ := 2
  root _ := LinearMap.id
  root_coroot _ := rfl
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact LinearMap.ext fun v ↦ involutive_preReflection (x := (2 : ℤ)) (f := LinearMap.id) rfl v
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- On `BS(∅) = R` over `ℤ` (realization `realA1Int`) the intersection form is multiplication:
`⟨f, g⟩ = f g` for the classes of `f, g ∈ R^{⊗1} = R`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.6, unnumbered.
Catalogue: rt-con-rescaled-intersection-form-sum-bott-samelson-bimodules-posit. -/
theorem intersectionForm_nil (f g : Fin 1 → 𝓡ℤ) :
    realA1Int.intersectionForm (CoxeterMatrix.A 1).toCoxeterSystem []
        (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ f))
        (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ g)) = f 0 * g 0 := by
  classical
  have h0 : realA1Int.bottSamelsonIdeal (CoxeterMatrix.A 1).toCoxeterSystem ([] : List (Fin 1)) =
      ⊥ := Ideal.span_eq_bot.mpr fun _ ⟨i, _⟩ ↦ i.elim0
  have hI : ∀ z ∈ realA1Int.bottSamelsonIdeal (CoxeterMatrix.A 1).toCoxeterSystem
      ([] : List (Fin 1)), realA1Int.bottSamelsonTrace [] z = 0 := by
    intro z hz
    rw [h0, Ideal.mem_bot] at hz
    rw [hz, map_zero]
  show (if ∀ y ∈ realA1Int.bottSamelsonIdeal (CoxeterMatrix.A 1).toCoxeterSystem [],
      realA1Int.bottSamelsonTrace [] y = 0 then
    (realA1Int.bottSamelsonTrace []).toAddMonoidHom else 0)
      (PiTensorProduct.tprod ℤ f * PiTensorProduct.tprod ℤ g) = _
  rw [if_pos hI, PiTensorProduct.tprod_mul_tprod]
  change realA1Int.bottSamelsonTrace [] (PiTensorProduct.tprod ℤ (f * g)) = _
  rw [CoxeterMatrix.Realization.bottSamelsonTrace, PiTensorProduct.lift.tprod]
  change (f * g) 0 * 1 = _
  rw [mul_one, Pi.mul_apply]

/-- The widening witness: over `ℤ` (realization `realA1Int`, Coxeter system
`(CoxeterMatrix.A 1).toCoxeterSystem`), two summands `BS(∅) = R`, scalars `λ = (1, -1)`, and
`b = (f, g)`, `b' = (f', g')`: `⟨b, b'⟩_λ = f f' - g g'`; and the source's standing assumption
fails: `λ₁ = -1` is not strictly positive.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.6, unnumbered.
Catalogue: rt-con-rescaled-intersection-form-sum-bott-samelson-bimodules-posit. -/
theorem widening_witness (f g f' g' : 𝓡ℤ) :
    realA1Int.rescaledIntersectionForm (CoxeterMatrix.A 1).toCoxeterSystem
        (fun _ : Fin 2 ↦ ([] : List (Fin 1))) ![1, -1]
        (fun a : Fin 2 ↦
          (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![(![f, g] : Fin 2 → 𝓡ℤ) a]) :
            realA1Int.BottSamelson (CoxeterMatrix.A 1).toCoxeterSystem []))
        (fun a : Fin 2 ↦
          (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![(![f', g'] : Fin 2 → 𝓡ℤ) a]) :
            realA1Int.BottSamelson (CoxeterMatrix.A 1).toCoxeterSystem [])) =
        f * f' - g * g' ∧
      ¬ (0 : ℤ) < (![1, -1] : Fin 2 → ℤ) 1 := by
  refine ⟨?_, by decide⟩
  have h2 (b b' : ∀ _ : Fin 2, realA1Int.BottSamelson (CoxeterMatrix.A 1).toCoxeterSystem []) :
      realA1Int.rescaledIntersectionForm (CoxeterMatrix.A 1).toCoxeterSystem
          (fun _ : Fin 2 ↦ ([] : List (Fin 1))) ![1, -1] b b' =
        (1 : ℤ) • realA1Int.intersectionForm (CoxeterMatrix.A 1).toCoxeterSystem [] (b 0) (b' 0) +
          (-1 : ℤ) • realA1Int.intersectionForm (CoxeterMatrix.A 1).toCoxeterSystem []
            (b 1) (b' 1) := by
    simp [CoxeterMatrix.Realization.rescaledIntersectionForm, Fin.sum_univ_two]
  refine (h2 _ _).trans ?_
  show (1 : ℤ) • realA1Int.intersectionForm (CoxeterMatrix.A 1).toCoxeterSystem []
      (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![f]))
      (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![f'])) +
    (-1 : ℤ) • realA1Int.intersectionForm (CoxeterMatrix.A 1).toCoxeterSystem []
      (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![g]))
      (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![g'])) = _
  rw [intersectionForm_nil, intersectionForm_nil]
  simp [sub_eq_add_neg]

end BottSamelsonWidening.RescaledIntersectionForm
