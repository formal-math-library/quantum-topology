import Canon.RepresentationTheory.Soergel.BottSamelson

namespace BottSamelsonWidening.IntersectionForm

open Module

local notation "𝓡ℤ" => SymmetricAlgebra ℤ (Dual ℤ ℤ)

/-- The realization of `A₁` (`W = {1, s}`) over `k = ℤ`: `𝔥 = ℤ`, `α_s^∨ = 2`, `α_s = id`, so
`⟨α_s^∨, α_s⟩ = 2` and `R = Sym(𝔥^*) ≅ ℤ[α_s]`. The source's base field is `ℝ`; `ℤ` is not a
field.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-intersection-form. -/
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
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-intersection-form. -/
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

/-- Over `k = ℤ` (realization `realA1Int`, Coxeter system
`(CoxeterMatrix.A 1).toCoxeterSystem`), on `BS(∅) = R` the intersection form gives
`⟨α_s, α_s⟩ = α_s²` and the `k`-valued form gives `⟨1, 1⟩‾ = 1`; and the source's standing
assumption (a real vector space `𝔥`, so a field of scalars)
fails: `ℤ` is not a field.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.4, unnumbered.
Catalogue: rt-def-intersection-form. -/
theorem widening_witness :
    realA1Int.intersectionForm (CoxeterMatrix.A 1).toCoxeterSystem []
        (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![SymmetricAlgebra.ι ℤ _ (realA1Int.root 0)]))
        (Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ ![SymmetricAlgebra.ι ℤ _ (realA1Int.root 0)]))
        = SymmetricAlgebra.ι ℤ _ (realA1Int.root 0) ^ 2 ∧
      realA1Int.intersectionFormBar (CoxeterMatrix.A 1).toCoxeterSystem [] 1 1 = 1 ∧
      ¬ IsField ℤ := by
  refine ⟨?_, ?_, Int.not_isField⟩
  · rw [intersectionForm_nil, sq]
    rfl
  · have h1 : (1 : realA1Int.BottSamelson (CoxeterMatrix.A 1).toCoxeterSystem []) =
        Ideal.Quotient.mk _ (PiTensorProduct.tprod ℤ (1 : Fin 1 → 𝓡ℤ)) := by
      rw [← PiTensorProduct.one_def, map_one]
      rfl
    show SymmetricAlgebra.algebraMapInv
      (realA1Int.intersectionForm (CoxeterMatrix.A 1).toCoxeterSystem [] 1 1) = 1
    rw [h1, intersectionForm_nil, Pi.one_apply, mul_one]
    exact map_one _

end BottSamelsonWidening.IntersectionForm
