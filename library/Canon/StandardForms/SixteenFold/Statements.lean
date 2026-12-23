import Canon.ModularExtension.Basic
import Canon.StandardForms.SixteenFold
import Canon.TensorCat.GaussSum
import Canon.TensorCat.Pseudounitary
import Canon.TensorCat.ToricCode
import Canon.TensorCat.Witt
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The sixteen-fold way in standard form

The minimal modular extensions of super vector spaces are pseudounitary and are, up to braided
equivalence, the eight Ising categories `I_ζ` and the eight pointed categories `C(G_κ, q_κ)`,
told apart by the multiplicative central charge.
-/

universe v u v' u'

namespace StandardForms.SixteenFold

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open Classical in
/-- **The sixteen-fold way** (Lan–Kong–Wen, Theorem 4.25).

1. Let `C` be a non-degenerate braided fusion category and `ι : sVec ⥤ C` a minimal
   extension, with `ψ` the image of the fermion.  Then `C` is pseudounitary, and there is exactly
   one ribbon structure `θ` for which every simple object has positive dimension; it makes `C` modular, `dim ψ = 1`
   and `θ_ψ = -1`, and the central charge `ξ` is `exp(2πin/16)` for exactly one `n` in `ℤ/16`.
   `C` is some `I_ζ`, `ζ⁸ = -1`, exactly when `n` is odd, and `ζ` is then unique, the simple
   object `σ` has dimension `√2` and twist `εζ⁻¹ = ξ`, with `ε = 1` if `ζ² + ζ⁻² = √2` and
   `ε = -1` otherwise.  `C` is some `C(G_κ, q_κ)`, `κ⁸ = 1`, with `u` at `ψ`, exactly when
   `n` is even, and then `κ = ξ`; no other `κ` occurs for any twist and any position of `u`.
2. For each `ζ` with `ζ⁸ = -1` and each `κ` with `κ⁸ = 1` there is such a category, and each
   one is a pseudounitary minimal extension of `sVec`, for `C(G_κ, q_κ)` with the fermion at
   `u`.
3. Two categories `I_ζ` with the same `ζ` are braided equivalent; so are two categories
   `C(G_κ, q_κ)` with the same `κ`, by an equivalence respecting `u`.  For `κ = 1` it is the
   toric code, the Drinfeld centre of the `ℤ/2`-graded vector spaces, and for `κ = -1` the
   three-fermion category.
4. Categories of two different ones of the sixteen kinds are neither braided equivalent nor
   Witt equivalent.

Catalogue: qt-thm-w-std-newst-121

Convention: a spherical structure of a braided fusion category is given by its ribbon structure; non-degenerate is trivial Müger centre, part of a minimal extension; existence is stated with objects in `Type 1`, morphisms in `Type 0`; braided and Witt inequivalence for morphisms in one universe. -/
theorem minimalExtension_sVec_classification :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C] (ι : SVec.1 ⥤ C) [ι.Braided],
      IsMinimalExtension ι → IsPseudounitary C ∧
      ∃ θ : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ ∧
        (∀ θ' : 𝟭 C ≅ 𝟭 C, IsPositiveTwist (RingHom.id ℂ) θ' → θ' = θ) ∧
        IsModular ℂ θ ∧
        ribbonScalarDim ℂ θ (ι.obj SVec.fermion) = 1 ∧
        twistScalar ℂ θ (ι.obj SVec.fermion) = -1 ∧
        ∃ n : ZMod 16,
          centralCharge (RingHom.id ℂ) θ = Complex.exp (2 * Real.pi * Complex.I * n.val / 16) ∧
          (∀ m : ZMod 16, centralCharge (RingHom.id ℂ) θ =
            Complex.exp (2 * Real.pi * Complex.I * m.val / 16) → m = n) ∧
          ((∃ ζ : ℂ, ζ ^ 8 = -1 ∧ IsIsingCategory C ζ) ↔ Odd n.val) ∧
          (∀ ζ ζ' : ℂ, IsIsingCategory C ζ → IsIsingCategory C ζ' → ζ = ζ') ∧
          (∀ ζ : ℂ, IsIsingCategory C ζ →
            ∀ σ : C, Simple σ → IsEmpty (σ ≅ 𝟙_ C) → IsEmpty (σ ≅ ι.obj SVec.fermion) →
              ribbonScalarDim ℂ θ σ = Real.sqrt 2 ∧
              twistScalar ℂ θ σ =
                (if ζ ^ 2 + ζ ^ (-2 : ℤ) = (Real.sqrt 2 : ℂ) then 1 else -1) * ζ⁻¹ ∧
              twistScalar ℂ θ σ = centralCharge (RingHom.id ℂ) θ) ∧
          ((∃ κ : ℂ, κ ^ 8 = 1 ∧ IsPointedCategory κ θ (ι.obj SVec.fermion)) ↔ Even n.val) ∧
          ∀ (κ : ℂ) (θ' : 𝟭 C ≅ 𝟭 C) (ψ : C), IsPointedCategory κ θ' ψ →
            κ = centralCharge (RingHom.id ℂ) θ ∧ Even n.val) ∧
    (∀ ζ : ℂ, ζ ^ 8 = -1 →
      ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C),
        IsIsingCategory C ζ) ∧
    (∀ κ : ℂ, κ ^ 8 = 1 →
      ∃ (C : Type 1) (_ : Category.{0} C) (_ : Preadditive C) (_ : Linear ℂ C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C) (_ : RightRigidCategory C)
        (θ : 𝟭 C ≅ 𝟭 C) (ψ : C), IsPointedCategory κ θ ψ) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C],
      (∀ ζ : ℂ, IsIsingCategory C ζ → IsPseudounitary C ∧
        ∃ (ι : SVec.1 ⥤ C) (_ : ι.Braided), IsMinimalExtension ι) ∧
      ∀ (κ : ℂ) (θ : 𝟭 C ≅ 𝟭 C) (ψ : C), IsPointedCategory κ θ ψ → IsPseudounitary C ∧
        (∃ (ι : SVec.1 ⥤ C) (_ : ι.Braided), IsMinimalExtension ι ∧
          Nonempty (ι.obj SVec.fermion ≅ ψ)) ∧
        (κ = 1 → IsBraidedEquivalent ℂ C ToricCode.1 ∧ IsToricCode C) ∧
        (κ = -1 → IsBraidedEquivalent ℂ C ThreeFermion.1)) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C]
      (D : Type u') [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D],
      (∀ ζ : ℂ, IsIsingCategory C ζ → IsIsingCategory D ζ → IsBraidedEquivalent ℂ C D) ∧
      ∀ (κ : ℂ) (θ : 𝟭 C ≅ 𝟭 C) (ψ : C) (θ' : 𝟭 D ≅ 𝟭 D) (ψ' : D),
        IsPointedCategory κ θ ψ → IsPointedCategory κ θ' ψ' →
        ∃ (F : C ⥤ D) (_ : F.Braided), IsTensorFunctor ℂ F ∧ F.IsEquivalence ∧
          Nonempty (F.obj ψ ≅ ψ')) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [BraidedCategory C] [RightRigidCategory C]
      (D : Type u') [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
      [BraidedCategory D] [RightRigidCategory D],
      (∀ ζ ζ' : ℂ, ζ ≠ ζ' → IsIsingCategory C ζ → IsIsingCategory D ζ' →
        ¬ IsBraidedEquivalent ℂ C D ∧ ¬ IsWittEquivalent ℂ C D) ∧
      (∀ (κ κ' : ℂ) (θ : 𝟭 C ≅ 𝟭 C) (ψ : C) (θ' : 𝟭 D ≅ 𝟭 D) (ψ' : D), κ ≠ κ' →
        IsPointedCategory κ θ ψ → IsPointedCategory κ' θ' ψ' →
        ¬ IsBraidedEquivalent ℂ C D ∧ ¬ IsWittEquivalent ℂ C D) ∧
      ∀ (ζ κ : ℂ) (θ : 𝟭 D ≅ 𝟭 D) (ψ : D), IsIsingCategory C ζ → IsPointedCategory κ θ ψ →
        ¬ IsBraidedEquivalent ℂ C D ∧ ¬ IsWittEquivalent ℂ C D) :=
  sorry

end StandardForms.SixteenFold
