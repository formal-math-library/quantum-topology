import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Noetherian.Defs

noncomputable section

universe u v

open CategoryTheory IsLocalRing

namespace Algebra

variable (O : Type u) [CommRing O]

/-- An `O`-algebra `A` is an object of `C_O`: a noetherian local ring, complete and Hausdorff for
its maximal ideal `𝔪_A`, whose residue field is the image of `O` (`O → A/𝔪_A` is surjective).
Only the objects of `C_O` are rendered here, not its morphisms; the pairs `(A, π_A)` and their
morphisms are `AugmentedCompleteLocalAlgCat`'s. Regime: in the source `O` is the valuation ring
of a finite extension of `ℚ_ℓ`; here `O` is any commutative ring, not assumed local. For local
`O` the residue condition says that the structure map is local and `k → A/𝔪_A` is bijective:
`Algebra.NumericalCriterionSanity.isCompleteLocalNoetherian_iff_bijective_residueField_map`.
This is the object condition of Schlessinger's category
(nt-def-category-of-complete-local-noetherian-algebras-schlessinger), which `C_O^•` needs.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5, p. 137, prose (recalling §2.6, p. 73).
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
structure IsCompleteLocalNoetherian (A : Type v) [CommRing A] [Algebra O A] : Prop where
  /-- `A` is a local ring. -/
  isLocalRing : IsLocalRing A
  /-- `A` is noetherian. -/
  isNoetherianRing : IsNoetherianRing A
  /-- `A` is complete and Hausdorff for the `𝔪_A`-adic topology. -/
  isAdicComplete : IsAdicComplete (@maximalIdeal A _ isLocalRing) A
  /-- The residue field of `A` is the image of `O`. -/
  surjective_residue : Function.Surjective fun x : O ↦
    Ideal.Quotient.mk (@maximalIdeal A _ isLocalRing) (algebraMap O A x)

/-- An object `A` of `C_O` which is finite and flat as an `O`-module. Regime: in the source `O` is
the valuation ring of a finite extension of `ℚ_ℓ`, and `A` is asked to be finitely generated with
no nonzero `O`-torsion. Over a Dedekind domain, in particular over that discrete valuation ring,
this is the same condition: `Algebra.NumericalCriterionSanity.isFiniteFlat_iff_torsionFree`. Here
`O` is any commutative ring, and over rings with zero divisors flatness is the stronger condition:
`Algebra.NumericalCriterionSanity.not_isFiniteFlat_zmod_two`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, p. 138, prose.
Catalogue: nt-def-finite-flat-object-of-c-o. -/
structure IsFiniteFlat (A : Type v) [CommRing A] [Algebra O A] : Prop
    extends IsCompleteLocalNoetherian O A where
  /-- `A` is finitely generated as an `O`-module. -/
  finite : Module.Finite O A
  /-- `A` is flat as an `O`-module. -/
  flat : Module.Flat O A

/-- A finite flat object `A` of `C_O` is a complete intersection if it is isomorphic, as an
`O`-algebra, to `O[[X_1,…,X_n]]/(f_1,…,f_n)` for some `n`: as many relations as variables.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, Definition 5.1.
Catalogue: nt-def-complete-intersection. -/
structure IsCompleteIntersection (A : Type v) [CommRing A] [Algebra O A] : Prop
    extends IsFiniteFlat O A where
  /-- A presentation `A ≅ O[[X_1,…,X_n]]/(f_1,…,f_n)`. -/
  exists_presentation : ∃ (n : ℕ) (f : Fin n → MvPowerSeries (Fin n) O),
    Nonempty (A ≃ₐ[O] MvPowerSeries (Fin n) O ⧸ Ideal.span (Set.range f))

/-- A finite flat object `A` of `C_O` is Gorenstein if `Hom_O(A, O) ≅ A` as `A`-modules, where
`a` acts on `Hom_O(A, O)` by `(a · φ)(x) = φ(a x)`. Equivalently, some `φ ∈ Hom_O(A, O)`
generates it freely: `a ↦ φ(a · -)` is bijective.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, Definition 5.8.
Catalogue: nt-def-gorenstein-ring. -/
structure IsGorenstein (A : Type v) [CommRing A] [Algebra O A] : Prop
    extends IsFiniteFlat O A where
  /-- A free generator `φ` of `Hom_O(A, O)` as an `A`-module. -/
  exists_dual_generator : ∃ φ : Module.Dual O A,
    Function.Bijective fun a : A ↦ φ ∘ₗ LinearMap.mulLeft O a

end Algebra

/-- The category `C_O^•` of augmented rings. An object is a pair `(A, π_A)` of an object `A` of
`C_O` and an `O`-algebra map `π_A : A → O`, its augmentation (surjective, being a retraction of
`O → A`). Morphisms are the `O`-algebra maps compatible with the augmentations. It is the full
subcategory of `Over O` in `CommAlgCat O` on the objects of `C_O`. The source takes local
homomorphisms as morphisms; locality is automatic
(`Algebra.NumericalCriterionSanity.isLocalHom_hom`), and `O`-linearity is read from §2.6,
p. 73. `O` is any commutative ring, and the category is empty unless `O` is local
(`Algebra.NumericalCriterionSanity.isEmpty_augmentedCompleteLocalAlgCat`).
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, p. 138, prose.
Catalogue: nt-def-category-of-augmented-o-algebras-c-o. -/
abbrev AugmentedCompleteLocalAlgCat (O : Type u) [CommRing O] : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : Over (CommAlgCat.of O O) ↦
    Algebra.IsCompleteLocalNoetherian O X.left

namespace AlgHom

variable {O : Type u} [CommRing O] {A : Type v} [CommRing A] [Algebra O A]

/-- The congruence ideal `η_A = π_A(Ann_A(ker π_A))` of an augmented `O`-algebra `(A, π_A)`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.1, p. 138, prose.
Catalogue: nt-def-congruence-ideal. -/
def congruenceIdeal (π : A →ₐ[O] O) : Ideal O :=
  (Submodule.annihilator (RingHom.ker π)).map π

end AlgHom

namespace CommAlgCat

variable (O : Type u) [CommRing O] [IsLocalRing O]

/-- The special fibre `A/𝔪_O A = A/λA` of an `O`-algebra `A`, where `λ` is a uniformiser.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.9, unnumbered.
Catalogue: nt-con-reduction-functor-from-c-o-to-c-k. -/
abbrev SpecialFibre (A : Type v) [CommRing A] [Algebra O A] : Type v :=
  A ⧸ (maximalIdeal O).map (algebraMap O A)

/-- `A/𝔪_O A` is an algebra over the residue field `k = O/𝔪_O`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.9, unnumbered.
Catalogue: nt-con-reduction-functor-from-c-o-to-c-k. -/
instance (A : Type v) [CommRing A] [Algebra O A] : Algebra (ResidueField O) (SpecialFibre O A) :=
  Ideal.Quotient.algebraQuotientMapQuotient

/-- The `k`-algebra structure on `A/𝔪_O A` restricts to its `O`-algebra structure.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.9, unnumbered.
Catalogue: nt-con-reduction-functor-from-c-o-to-c-k. -/
instance (A : Type v) [CommRing A] [Algebra O A] :
    IsScalarTower O (ResidueField O) (SpecialFibre O A) :=
  Ideal.Quotient.tower_quotient_map_quotient

/-- The reduction functor `A ↦ Ā = A/λA` from `O`-algebras to `k`-algebras, `k = O/𝔪_O`. On
`C_O` it is the functor `C_O → C_k`.
See more: Darmon–Diamond–Taylor, Fermat's Last Theorem, §5.9, unnumbered.
Catalogue: nt-con-reduction-functor-from-c-o-to-c-k. -/
def reduction : CommAlgCat.{v} O ⥤ CommAlgCat.{v} (ResidueField O) where
  obj A := of _ (SpecialFibre O A)
  map {A B} f := ofHom <| AlgHom.extendScalarsOfSurjective residue_surjective <|
    Ideal.quotientMapₐ _ f.hom <| Ideal.map_le_iff_le_comap.2 fun x hx ↦ by
      simpa using Ideal.mem_map_of_mem (algebraMap O B) hx
  map_id A := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  map_comp f g := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

end CommAlgCat
