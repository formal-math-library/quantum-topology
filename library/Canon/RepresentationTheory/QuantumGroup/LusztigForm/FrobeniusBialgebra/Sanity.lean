import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Mathlib.Algebra.Lie.SerreConstruction

noncomputable section
universe u

namespace FrobeniusBialgebraSanity

open CategoryTheory MonoidalCategory TensorProduct

local notation "𝔘" => UniversalEnvelopingAlgebra ℚ
  (Matrix.ToLieAlgebra ℚ (Matrix.of fun (_ _ : Unit) => (2 : ℤ)))

section ModuleCatEquiv

local notation "𝔓" => Polynomial ℚ
local notation "𝔛" => (Polynomial.X : Polynomial ℚ)

/-- The regular `ℚ[X]`-module as a representation: `X` acts on `X + 1` by multiplication, giving
`X² + X` (a reading with the trivial action, or with `k`-scalars only, gives `X + 1`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem ofModule_regular_ρ :
    (BialgebraRep.ofModule (k := ℚ) 𝔓).ρ 𝔛 (𝔛 + 1 : 𝔓) = (𝔛 ^ 2 + 𝔛 : 𝔓) := by
  change 𝔛 • (𝔛 + 1) = 𝔛 ^ 2 + 𝔛
  rw [smul_eq_mul]
  ring

/-- Through the equivalence: the inverse of `equivModuleCat` (that is `ofModuleCat`) sends the
regular `ℚ[X]`-module to the representation in which `X²` acts on `1` by `X²`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem equivModuleCat_inverse_ρ :
    ((BialgebraRep.equivModuleCat ℚ 𝔓).inverse.obj (ModuleCat.of 𝔓 𝔓)).ρ (𝔛 ^ 2) (1 : 𝔓) =
      (𝔛 ^ 2 : 𝔓) := by
  change 𝔛 ^ 2 • (1 : 𝔓) = 𝔛 ^ 2
  rw [smul_eq_mul, mul_one]

/-- Back to modules: in `toModuleCat` of the regular representation, `X • (X + 1) = X² + X`
(the `U`-module structure is `ρ`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem toModuleCat_regular_smul :
    (𝔛 • (show (BialgebraRep.toModuleCat ℚ 𝔓).obj ((BialgebraRep.ofModuleCat ℚ 𝔓).obj
        (ModuleCat.of 𝔓 𝔓)) from (𝔛 + 1 : 𝔓)) : 𝔓) = 𝔛 ^ 2 + 𝔛 := by
  change 𝔛 * (𝔛 + 1) = 𝔛 ^ 2 + 𝔛
  ring

/-- The forgetful functor through the equivalence: `toModuleCatCompRestrictScalarsIso` is the
identity on the vector `X + 1` of the regular representation, where the scalar `2 ∈ ℚ` acts by
`2 (X + 1)` on both sides (through `algebraMap ℚ ℚ[X]` on the left).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem toModuleCatCompRestrictScalarsIso_smul :
    ((BialgebraRep.toModuleCatCompRestrictScalarsIso ℚ 𝔓).hom.app
        ((BialgebraRep.ofModuleCat ℚ 𝔓).obj (ModuleCat.of 𝔓 𝔓))).hom
        ((2 : ℚ) • (show (ModuleCat.restrictScalars (algebraMap ℚ 𝔓)).obj
          ((BialgebraRep.toModuleCat ℚ 𝔓).obj ((BialgebraRep.ofModuleCat ℚ 𝔓).obj
            (ModuleCat.of 𝔓 𝔓))) from (𝔛 + 1 : 𝔓))) = (2 * 𝔛 + 2 : 𝔓) := by
  change Polynomial.C (2 : ℚ) * (𝔛 + 1) = 2 * 𝔛 + 2
  rw [show Polynomial.C (2 : ℚ) = 2 from rfl]
  ring

/-- `Hom(U, -) ≅ forget` at `U = ℚ[X]`: the inverse sends `m = X` to the map `a ↦ a • X`, whose
value at `a = X` is `X²` (a reading `m ↦ (a ↦ m)` gives `X`).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem coyonedaRegularIso_inv_apply :
    ((BialgebraRep.coyonedaRegularIso 𝔓).inv.app (ModuleCat.of 𝔓 𝔓) 𝔛).hom 𝔛 = 𝔛 ^ 2 := by
  change 𝔛 • 𝔛 = 𝔛 ^ 2
  rw [smul_eq_mul, sq]

/-- `Rep(ℚ[X])` as an object of `Pr ℚ` has all small coproducts (a reading with the
finite-dimensional representations only fails: they have no infinite coproducts).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem toPr_hasCoproducts : Limits.HasCoproducts.{0} (BialgebraRep.toPr 𝔓 ℚ) := fun _ => by
  have := (BialgebraRep.toPr 𝔓 ℚ).isLocallyPresentable
  obtain ⟨κ, _, h⟩ := IsLocallyPresentable.exists_cardinal.{0} (BialgebraRep.toPr 𝔓 ℚ)
  infer_instance

/-- The forgetful functor of `Rep(ℚ[X])` preserves all small colimits (an application of
`BialgebraRep.forget_preservesColimits` at an infinite-dimensional algebra).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem forget_preservesColimits_polynomial :
    Limits.PreservesColimitsOfSize.{0, 0} (BialgebraRep.forget ℚ 𝔓) :=
  BialgebraRep.forget_preservesColimits 𝔓 ℚ

end ModuleCatEquiv

section PrTensor

/-- `Rep(U(sl₂))` over `ℚ` is a tensor category in `Pr ℚ` (an application of
`BialgebraRep.toPr_isTensorCategory` at an infinite-dimensional cocommutative bialgebra).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.18,
pdf p. 24.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem toPr_sl2_isTensorCategory : Pr.IsTensorCategory ℚ (BialgebraRep.toPr 𝔘 ℚ) :=
  inferInstance

/-- Tensoring with the regular representation of `U(sl₂)` (infinite-dimensional) preserves all
small colimits.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.18,
pdf p. 24.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem tensorLeft_regular_preservesColimits :
    Limits.PreservesColimitsOfSize.{0, 0}
      (MonoidalCategory.tensorLeft (BialgebraRep.ofModule (k := ℚ) (U := 𝔘) 𝔘)) :=
  BialgebraRep.tensorLeft_preservesColimits _

/-- Restriction along the counit `ε : U(sl₂) → ℚ` (the functor `Vec → Rep(U(sl₂))` giving each space
the trivial action) preserves all small colimits.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem restrict_counit_preservesColimits :
    Limits.PreservesColimitsOfSize.{0, 0}
      (BialgebraRep.restrict (k := ℚ) (U' := ℚ) (Bialgebra.counitAlgHom ℚ 𝔘)) :=
  BialgebraRep.restrict_preservesColimits _

/-- The 1-morphism of `Pr ℚ` given by restriction along the counit of `U(sl₂)` sends the
one-dimensional space `ℚ` to the trivial representation: `e` acts on `1` by `ε(e) = 0` (a reading
with restriction along the identity would not typecheck; one through `Δ` would give `e ⊗ 1 + …`).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21; Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §5.2, pdf p. 109.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem restrictPr_counit_trivial
    (x : Matrix.ToLieAlgebra ℚ (Matrix.of fun (_ _ : Unit) => (2 : ℤ))) :
    ((BialgebraRep.restrictPr (k := ℚ) (Bialgebra.counitAlgHom ℚ 𝔘)).functor.obj
      (BialgebraRep.ofModule (k := ℚ) (U := ℚ) ℚ)).ρ
        (UniversalEnvelopingAlgebra.ι ℚ x) (1 : ℚ) = 0 := by
  change Bialgebra.counitAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ x) • (1 : ℚ) = 0
  rw [show Bialgebra.counitAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ x) = 0 from
    UniversalEnvelopingAlgebra.lift_ι_apply ℚ _ _, zero_smul]

end PrTensor

end FrobeniusBialgebraSanity
