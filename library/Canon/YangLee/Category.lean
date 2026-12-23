/-
The Galois conjugates of the Fibonacci modular category.
-/
import Canon.Lemmas.FusionMat.FibonacciComplex
import Canon.Lemmas.FusionMat.FibonacciModular
import Canon.TensorCat.FusionRules
import Canon.TensorCat.LinearRibbonCat

/-!
# The Galois conjugates of the Fibonacci category

The Fibonacci category is presented by the F-symbols of the parameters `a = φ⁻¹` and `b = √a`,
the R-symbols `ζ⁶`, `ζ³` and the twist `ζ⁴`, for `ζ = e^{πi/5}`; all lie in a number field
containing `√5`.  A field endomorphism `σ` of `ℂ` applied to these numbers gives again a braided
category with a twist: the Fibonacci category itself for `σ = id`, and the Yang-Lee category or
its complex conjugate when `σ √5 = -√5`.

## Main definitions

* `YangLee.FibonacciConjugate σ`: the category with the structure constants conjugated by `σ`.
* `YangLee.FibonacciConjugate.label σ`: its two simple objects `1` and `τ`.
* `YangLee.FibonacciConjugate.twist σ`: its twist.
-/

noncomputable section

namespace YangLee

open CategoryTheory MonoidalCategory Limits FSymbol.Fibonacci

/-- The parameters of the Fibonacci category, with `σ` applied to them. -/
def conjugateParameters (σ : ℂ →+* ℂ) : Datum ℂ where
  a := σ (zeta - zeta ^ 4 - 1)
  b := σ sqrtInvPhi
  b_mul_self := by rw [← map_mul, sqrtInvPhi_mul_self]
  a_mul_self_add := by rw [← map_mul, ← map_add, invPhi_sq_add zeta zeta_cyclotomic, map_one]

/-- The image of `ζ` is a primitive tenth root of unity. -/
theorem cyclotomic_sigma_zeta (σ : ℂ →+* ℂ) :
    σ zeta ^ 4 - σ zeta ^ 3 + σ zeta ^ 2 - σ zeta + 1 = 0 := by
  simpa using congrArg σ zeta_cyclotomic

/-- The conjugated F-symbols satisfy the laws of a monoidal structure. -/
theorem coherent_conjugate (σ : ℂ →+* ℂ) :
    FusionMat.Coherent fusion
      (FSymbol.Fibonacci.fSymbol (σ (zeta - zeta ^ 4 - 1)) (σ sqrtInvPhi))
      (fSymbolInv (σ (zeta - zeta ^ 4 - 1)) (σ sqrtInvPhi)) 0 :=
  (conjugateParameters σ).coherent

/-- The conjugated R-symbols satisfy the forward hexagon. -/
theorem hexagon_conjugate (σ : ℂ →+* ℂ) :
    FSymbol.HexagonForward
      (FSymbol.Fibonacci.fSymbol (σ (zeta - zeta ^ 4 - 1)) (σ sqrtInvPhi))
      (rSymbol (σ zeta ^ 6) (σ zeta ^ 3)) := by
  have h : σ (zeta - zeta ^ 4 - 1) = σ zeta - σ zeta ^ 4 - 1 := by simp
  rw [h]
  exact hexagonForward (σ zeta) (σ sqrtInvPhi) (cyclotomic_sigma_zeta σ)
    (by rw [← map_mul, sqrtInvPhi_mul_self, h])

/-- The inverses of the conjugated R-symbols satisfy the forward hexagon. -/
theorem hexagon_inv_conjugate (σ : ℂ →+* ℂ) :
    FSymbol.HexagonForward
      (FSymbol.Fibonacci.fSymbol (σ (zeta - zeta ^ 4 - 1)) (σ sqrtInvPhi))
      (rSymbol (σ zeta ^ 4) (σ zeta ^ 7)) := by
  have h : σ (zeta - zeta ^ 4 - 1) = σ zeta - σ zeta ^ 4 - 1 := by simp
  rw [h]
  exact hexagonForward_inv (σ zeta) (σ sqrtInvPhi) (cyclotomic_sigma_zeta σ)
    (by rw [← map_mul, sqrtInvPhi_mul_self, h])

/-- The tensor product of finite sets labelled by `Fin 2` with the Fibonacci fusion rules,
associated by the conjugated F-symbols. -/
@[reducible] def conjugateMonoidal (σ : ℂ →+* ℂ) : MonoidalCategory (FusionMat.Obj ℂ (Fin 2)) :=
  FusionMat.monoidalCategory fusion
    (FSymbol.Fibonacci.fSymbol (σ (zeta - zeta ^ 4 - 1)) (σ sqrtInvPhi))
    (fSymbolInv (σ (zeta - zeta ^ 4 - 1)) (σ sqrtInvPhi)) 0 (coherent_conjugate σ)

/-- The automorphism that multiplies the unit by `1` and `τ` by `σ (e^{4πi/5})` satisfies the
balancing law for the conjugated R-symbols, and is compatible with duals whichever duals are
chosen. -/
theorem isRibbon_scalarAut (σ : ℂ →+* ℂ) :
    letI := Fib.braidedCategory (conjugateParameters σ) (σ zeta) (cyclotomic_sigma_zeta σ)
      (by simp [conjugateParameters])
    let θ : 𝟭 (Fib (conjugateParameters σ)) ≅ 𝟭 (Fib (conjugateParameters σ)) :=
      Fib.twist (conjugateParameters σ) (σ zeta) (cyclotomic_sigma_zeta σ)
    TensorCat.IsTwist θ ∧
      ∀ _ : RightRigidCategory (Fib (conjugateParameters σ)), TensorCat.IsRibbon θ :=
  have ha : (conjugateParameters σ).a = σ zeta - σ zeta ^ 4 - 1 := by simp [conjugateParameters]
  ⟨Fib.isTwist_twist (conjugateParameters σ) (cyclotomic_sigma_zeta σ) ha,
    fun r => @Fib.isRibbon_twist ℂ _ (conjugateParameters σ) (σ zeta) (cyclotomic_sigma_zeta σ)
      ha r⟩

/-- The category obtained from the Fibonacci modular category, in the presentation with
`F^{τττ}_τ = [[a, b], [b, -a]]`, `a = φ⁻¹`, `b = √a`, R-symbols `e^{6πi/5}` and `e^{3πi/5}` and
`θ_τ = e^{4πi/5}`, by applying the field endomorphism `σ` to every structure constant, as one
object: a linear ribbon category, with the fusion rules `τ ⊗ τ = 1 ⊕ τ` left as they are.  For
`σ = id` it is the Fibonacci category; for `σ √5 = -√5` it is the Yang-Lee category or its
complex conjugate.

See more: rowell-stong-wang-classification-mtc p.4 ; rowell-stong-wang-classification-mtc p.36
See more: fghttw-galois-conjugates-topological p.3
Convention: `σ` acts entrywise on the explicit Fibonacci data: `σ = id` gives Fibonacci, `σ √5 = -√5` Yang-Lee; any field endomorphism of `ℂ` is allowed, Galois automorphisms included; symmetric gauge in the matrix model; one chosen right dual per object, the twist being ribbon for every choice. -/
def FibonacciConjugate (σ : ℂ →+* ℂ) : TensorCat.LinearRibbonCat.{1, 0} ℂ where
  Obj := FusionMat.Obj ℂ (Fin 2)
  category := FusionMat.category
  preadditive := FusionMat.preadditive
  linear := FusionMat.linear
  monoidal := conjugateMonoidal σ
  monoidalPreadditive := FusionMat.monoidalPreadditiveB _ _ _ _ (coherent_conjugate σ)
  monoidalLinear := FusionMat.monoidalLinear _ _ _ _ (coherent_conjugate σ)
  rightRigid := (Fib.nonempty_rigidCategory (conjugateParameters σ)).some.toRightRigidCategory
  braided := FusionMat.braidedCategory (coherent_conjugate σ) symmFusion
    (R := rSymbol (σ zeta ^ 6) (σ zeta ^ 3)) (R' := rSymbol (σ zeta ^ 4) (σ zeta ^ 7))
    (isInverseBraiding (σ zeta) (cyclotomic_sigma_zeta σ)) (hexagon_conjugate σ)
    (hexagon_inv_conjugate σ)
  twist := FusionMat.scalarAut (Fib.twistUnit (σ zeta) (cyclotomic_sigma_zeta σ))
  isRibbon := (isRibbon_scalarAut σ).2 _

namespace FibonacciConjugate

variable (σ : ℂ →+* ℂ)

instance category : Category.{0} (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).category

instance preadditive : Preadditive (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).preadditive

instance linear : Linear ℂ (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).linear

/-- The tensor product with `τ ⊗ τ = 1 ⊕ τ` and the unit `1`, associated by the F-symbols
conjugated by `σ`: all trivial except
`F^{τττ}_τ = σ [[φ⁻¹, φ^{-1/2}], [φ^{-1/2}, -φ⁻¹]]`.

See more: rowell-stong-wang-classification-mtc p.36 -/
instance monoidalCategory : MonoidalCategory (FibonacciConjugate σ).Obj :=
  conjugateMonoidal σ

instance monoidalPreadditive : MonoidalPreadditive (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).monoidalPreadditive

instance monoidalLinear : MonoidalLinear ℂ (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).monoidalLinear

instance rightRigidCategory : RightRigidCategory (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).rightRigid

instance hasFiniteBiproducts : HasFiniteBiproducts (FibonacciConjugate σ).Obj :=
  FusionMat.hasFiniteBiproducts

/-- The braiding by the R-symbols conjugated by `σ`: `R^{ττ}_1 = σ (e^{-4πi/5})` and
`R^{ττ}_τ = σ (e^{3πi/5})`, the others trivial.

See more: rowell-stong-wang-classification-mtc p.36 -/
instance braidedCategory : BraidedCategory (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).braided

/-- The category is a fusion category. -/
@[instance] theorem isFusion : TensorCat.IsFusion ℂ (FibonacciConjugate σ).Obj :=
  Fib.isFusion (conjugateParameters σ)

/-- The simple objects of the conjugated Fibonacci category: the unit for the label `0` and `τ`
for the label `1`.

See more: rowell-stong-wang-classification-mtc p.4 ; rowell-stong-wang-classification-mtc p.36 -/
def label (i : Fin 2) : (FibonacciConjugate σ).Obj :=
  FusionMat.unitObj (k := ℂ) i

/-- Each label is a simple object. -/
@[instance] theorem simple_label (i : Fin 2) : Simple (label σ i) :=
  (Fib.realization (conjugateParameters σ)).simple
    (Fib.realization_generates (conjugateParameters σ)) i

/-- The twist of the conjugated Fibonacci category: `1` on the unit and `σ (e^{4πi/5})` on `τ`.
It is a twist, `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`, and a ribbon structure,
`θ_{X^*} = (θ_X)^*`, for every choice of duals.

See more: rowell-stong-wang-classification-mtc p.4 ; rowell-stong-wang-classification-mtc p.36 -/
def twist : 𝟭 (FibonacciConjugate σ).Obj ≅ 𝟭 (FibonacciConjugate σ).Obj :=
  (FibonacciConjugate σ).twist

end FibonacciConjugate

end YangLee

end
