import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Complex.Basic

universe u v

noncomputable section

namespace GeometricLanglands

open AlgebraicGeometry CategoryTheory Limits

/-- The admissible (base field, coefficient field) pairs: `F ≅ ℂ` and `k ≅ ℂ`, or `F` an
algebraic extension of `𝔽_p` and `k ≅ ℚ̄_ℓ` for a prime `ℓ ≠ p`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.1.
Catalogue: rt-con-base-field-curve-coefficient-ring-global-theory. -/
def IsGlobalCoefficientPair (F : Type u) [Field F] (k : Type v) [Field k] : Prop :=
  (Nonempty (F ≃+* ℂ) ∧ Nonempty (k ≃+* ℂ)) ∨
    ∃ p ℓ : ℕ, ∃ _ : Fact ℓ.Prime, p.Prime ∧ ℓ ≠ p ∧ CharP F p ∧
      Algebra.IsAlgebraic (⊥ : Subfield F) F ∧ Nonempty (k ≃+* AlgebraicClosure ℚ_[ℓ])

/-- The standing data of the global theory: an algebraically closed base field `F`, a smooth
proper connected curve `Σ` over `F`, and a coefficient field `k`. The finite-field data used in
positive characteristic (`q`, `√q` and the `𝔽_q`-model of `Σ`) is `FiniteGlobalCurveSetting`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.1.
Catalogue: rt-con-base-field-curve-coefficient-ring-global-theory. -/
structure GlobalCurveSetting (F : Type u) [Field F] (k : Type v) [Field k] where
  /-- The base field `F` is algebraically closed. -/
  isAlgClosed : IsAlgClosed F
  /-- `(F, k)` is `(ℂ, ℂ)` or `(𝔽̄_p, ℚ̄_ℓ)` with `ℓ ≠ p`. -/
  coefficients : IsGlobalCoefficientPair F k
  /-- The curve `Σ`. -/
  curve : Scheme.{u}
  /-- The structure morphism `Σ → Spec F`. -/
  structureMorphism : curve ⟶ Spec (CommRingCat.of F)
  /-- `Σ` is smooth of relative dimension `1` over `F`. -/
  smooth : SmoothOfRelativeDimension 1 structureMorphism
  /-- `Σ` is proper over `F`. -/
  proper : IsProper structureMorphism
  /-- `Σ` is connected. -/
  connected : ConnectedSpace curve

/-- The global setting in positive characteristic `p`: a global curve setting together with a
finite subfield `𝔽_q ⊆ F` with `q = p^n` (`n > 0`), a curve `Σ₀` over `𝔽_q` whose base change to
`F` is `Σ` (over `Spec F`), and a fixed square root `√q ∈ k` of `q`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §10.1.1.
Catalogue: rt-con-base-field-curve-coefficient-ring-global-theory. -/
structure FiniteGlobalCurveSetting (F : Type u) [Field F] (k : Type v) [Field k]
    extends GlobalCurveSetting F k where
  /-- The base field has positive characteristic. -/
  ringChar_ne_zero : ringChar F ≠ 0
  /-- The cardinality `q` of the field of definition `𝔽_q`. -/
  q : ℕ
  /-- `q` is a positive power of the characteristic of `F`. -/
  q_spec : ∃ n : ℕ, 0 < n ∧ q = ringChar F ^ n
  /-- The fixed square root `√q ∈ k`. -/
  sqrtQ : k
  /-- `√q` squares to `q`. -/
  sqrtQ_sq : sqrtQ ^ 2 = q
  /-- The field of definition `𝔽_q ⊆ F`. -/
  baseField : Subfield F
  /-- The field of definition has `q` elements. -/
  card_baseField : Nat.card baseField = q
  /-- The `𝔽_q`-model `Σ₀` of the curve. -/
  model : Scheme.{u}
  /-- The structure morphism `Σ₀ → Spec 𝔽_q`. -/
  modelMorphism : model ⟶ Spec (CommRingCat.of baseField)
  /-- The identification of `Σ` with the base change `Σ₀ ×_{Spec 𝔽_q} Spec F`. -/
  modelIso : curve ≅
    pullback modelMorphism (Spec.map (CommRingCat.ofHom (algebraMap baseField F)))
  /-- The identification `Σ ≅ Σ₀ ×_{Spec 𝔽_q} Spec F` is over `Spec F`. -/
  modelIso_hom_snd : modelIso.hom ≫ pullback.snd _ _ = structureMorphism

end GeometricLanglands

end
