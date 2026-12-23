/-
The ribbon category of the vector representation of quantum sl_n.
-/
import Canon.Lemmas.Links3.SLnSkein.SignedKink
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# The ribbon category of the vector representation of quantum `sl_n`

A strand of an `SL_n` web is coloured by the vector comodule `V` of `O_q(SL_n)` or by its dual. The
tensor products of these two comodules form a ribbon category, in which tangles and webs have their
values.

## Main definitions

* `Published3.SLnVector.VectorCat`: the category.
* `Published3.SLnVector.VectorCat.braidedCategory`: its braiding.
* `Published3.SLnVector.VectorCat.twist`: its twist.
-/

open CategoryTheory MonoidalCategory QuantumGroup FDComod

namespace Published3.SLnVector

/-- The factor `q^(-1/n)` of the braiding: its `n`-th power is `q⁻¹`. -/
theorem scale_pow_mul (v : ℂˣ) (n : ℕ) :
    (((v ^ 2)⁻¹ : ℂˣ) : ℂ) ^ n * ((v ^ (2 * n) : ℂˣ) : ℂ) = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, ← pow_mul, inv_mul_cancel,
    Units.val_one]

/-- The **finite tensor products of the vector comodule** of `O_q(SL_n)` **and its duals**, at
`q = v^(2n)`.

See more: douglas-quantum-traces-sl p.52
Convention: `v` is a chosen `2n`-th root of `q`; every comodule with an exact pairing with the vector comodule counts as a dual of it, and they are all isomorphic. -/
inductive IsStrandProduct (v : ℂˣ) (n : ℕ) : ObjectProperty (FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1)
  /-- The unit is the product of no factors. -/
  | unit : IsStrandProduct v n (𝟙_ _)
  /-- The vector comodule. -/
  | vector : IsStrandProduct v n (OqSL.vectorComodule _ n)
  /-- A dual of the vector comodule. -/
  | dual {D : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
      (p : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n) D) : IsStrandProduct v n D
  /-- The tensor product of two such products. -/
  | tensor {X Y : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1} (hX : IsStrandProduct v n X)
      (hY : IsStrandProduct v n Y) : IsStrandProduct v n (X ⊗ Y)

instance (v : ℂˣ) (n : ℕ) : (IsStrandProduct v n).IsMonoidal where
  prop_unit := .unit
  prop_tensor _ _ := .tensor

/-- The **category of the vector representation** of quantum `sl_n`, at `q = v^(2n)`. The objects
are the right comodules of `O_q(SL_n)` that are finite tensor products of copies of the vector
comodule `V` and of its duals, and the morphisms are all linear maps that commute with the
coactions. It is a ribbon category with the tensor product of comodules, the braiding
`Published3.SLnVector.VectorCat.braidedCategory` and the twist
`Published3.SLnVector.VectorCat.twist`.

See more: douglas-quantum-traces-sl p.52
Convention: `v` is a chosen `2n`-th root of `q`, any complex number other than `0`; the objects are those of `Published3.SLnVector.IsStrandProduct`. -/
abbrev VectorCat (v : ℂˣ) (n : ℕ) : Type 1 := (IsStrandProduct v n).FullSubcategory

variable {v : ℂˣ} {n : ℕ}

/-- Every tensor product of copies of the vector comodule and of its duals has a dual of this
kind. -/
theorem IsStrandProduct.exists_dual {X : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
    (hX : IsStrandProduct v n X) : ∃ D, IsStrandProduct v n D ∧ Nonempty (ExactPairing X D) := by
  let _ := (OqSL.rForm (scale_pow_mul v n)).braidedCategory
  induction hX with
  | unit => exact ⟨𝟙_ _, .unit, ⟨exactPairingUnit⟩⟩
  | vector =>
    obtain ⟨d⟩ := nonempty_hasRightDual (OqSL.vectorComodule (v ^ (2 * n)) n)
    exact ⟨_, .dual d.exact, ⟨d.exact⟩⟩
  | @dual D p => exact ⟨_, .vector, ⟨BraidedCategory.exactPairing_swap _ D⟩⟩
  | tensor _ _ hX hY =>
    obtain ⟨D, hD, ⟨p⟩⟩ := hX
    obtain ⟨E, hE, ⟨r⟩⟩ := hY
    exact ⟨E ⊗ D, hE.tensor hD, ⟨ExactPairing.tensor⟩⟩

/-- The kink of the signed pivot is invertible on the tensor products of copies of the vector
comodule and of its duals. -/
theorem IsStrandProduct.isIso_signedKink {X : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1}
    (hX : IsStrandProduct v n X) : IsIso (signedKink (scale_pow_mul v n) X) := by
  have h (Y : FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1) : IsIso (((-1 : ℂ) ^ (n - 1) *
      ((((v ^ 2)⁻¹ : ℂˣ) : ℂ) * ((v ^ (2 * n) : ℂˣ) : ℂ) ^ n)) • 𝟙 Y) :=
    isIso_smul_id (by simp) Y
  induction hX with
  | unit => rw [signedKink_unit]; infer_instance
  | vector => rw [signedKink_vectorComodule]; exact h _
  | dual p => rw [signedKink_dual _ p]; exact h _
  | tensor _ _ hX hY => rw [signedKink_tensor]; infer_instance

namespace VectorCat

/-- A dual of every object. -/
noncomputable instance rightRigidCategory : RightRigidCategory (VectorCat v n) where
  rightDual X :=
    let h := X.property.exists_dual
    let _ : ExactPairing ((IsStrandProduct v n).ι.obj X)
        ((IsStrandProduct v n).ι.obj ⟨h.choose, h.choose_spec.1⟩) := h.choose_spec.2.some
    { rightDual := ⟨h.choose, h.choose_spec.1⟩
      exact := .ofFullyFaithful (IsStrandProduct v n).ι X ⟨h.choose, h.choose_spec.1⟩ }

variable (v n)

/-- The vector comodule, the colour of one strand, as an object of the category. -/
noncomputable abbrev strand : VectorCat v n := ⟨OqSL.vectorComodule _ n, .vector⟩

/-- The **braiding** of the category of the vector representation: `x ⊗ y` goes to
`∑ y₀ ⊗ x₀ r'(y₁, x₁)`, where `x ↦ ∑ x₀ ⊗ x₁` is the coaction and `r'` is the inverse, for the
convolution product, of the universal r-form `r` of `O_q(SL_n)` with the factor `q^(-1/n)` on the
generators. In other words, the braiding of `X` and `Y` is the inverse of the map from `Y ⊗ X` to
`X ⊗ Y` that sends `y ⊗ x` to `∑ x₀ ⊗ y₀ r(y₁, x₁)`.

See more: douglas-quantum-traces-sl p.49
See more: douglas-quantum-traces-sl p.52
Convention: on the tensor products of the vector comodule and its duals, at `q^(-1/n) = v^(-2)`. -/
noncomputable instance braidedCategory : BraidedCategory (VectorCat v n) :=
  let _ := (OqSL.rForm (scale_pow_mul v n)).braidedCategory
  let _ := reverseBraiding (FDComod ℂ (OqSL ℂ (v ^ (2 * n)) n).1)
  ObjectProperty.fullBraidedSubcategory _

/-- The **twist** of the category of the vector representation: `x` goes to `∑ x₀ ζ'(x₁)`, where
`x ↦ ∑ x₀ ⊗ x₁` is the coaction and `ζ'` is the inverse, for the convolution product, of the central
linear form `ζ` on `O_q(SL_n)` with the value `(-1)^(n-1) q^((n²-1)/n)` on the diagonal generators,
`0` on the other generators and `ζ(ab) = ∑ r(b₁, a₁) r(a₂, b₂) ζ(a₃) ζ(b₃)`. So the twist of the
vector comodule is `(-1)^(n-1) q^((1-n²)/n)`.

See more: douglas-quantum-traces-sl p.51
Convention: `ζ` is computed as `ζ(a) = ∑ r(a₃, a₁) π(a₂)` with the character `π` of the signed pivot. -/
noncomputable def twist : 𝟭 (VectorCat v n) ≅ 𝟭 (VectorCat v n) :=
  Iso.symm <| NatIso.ofComponents (F := 𝟭 (VectorCat v n)) (G := 𝟭 (VectorCat v n))
    (fun X => have := X.property.isIso_signedKink
      (IsStrandProduct v n).isoMk (asIso (signedKink (scale_pow_mul v n) X.obj)))
    fun f => ObjectProperty.hom_ext _ (signedKink_naturality _ f.hom)

end VectorCat

end Published3.SLnVector
