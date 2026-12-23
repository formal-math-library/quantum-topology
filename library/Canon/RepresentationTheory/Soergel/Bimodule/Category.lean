import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Skeleton
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Shift.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory ZeroObject

namespace CategoryTheory

namespace Soergel

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]
  {J : Type w}

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The objects of `SC²`: those isomorphic to a finite direct sum `⨁ₐ B_{jₐ}(mₐ)` of shifts
(`mₐ ∈ ℤ`) of the Bott–Samelson objects `bs`; the empty sum (a zero object) is allowed.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, unnumbered.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 21, prose.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, §5.1, unnumbered (p. 30, prose).
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered.
See more: Elias–Williamson, *Soergel calculus*, §1.3, unnumbered.
Catalogue: rt-def-category-soergel-bimodules. -/
def shiftedSums (bs : J → C) : ObjectProperty C := fun X ↦
  ∃ (n : ℕ) (j : Fin n → J) (m : Fin n → ℤ), Nonempty (X ≅ ⨁ fun a ↦ (bs (j a))⟦m a⟧)

/-- `SC²`: the full subcategory on the shifted sums of the Bott–Samelson objects `bs`, with all
(degree-preserving) morphisms of the ambient category.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, unnumbered.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 21, prose.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, §5.1, unnumbered (p. 30, prose).
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered.
See more: Elias–Williamson, *Soergel calculus*, §1.3, unnumbered.
Catalogue: rt-def-category-soergel-bimodules. -/
abbrev ShiftedSumCat (bs : J → C) : Type u := (shiftedSums bs).FullSubcategory

/-- The category `SC = SBim` of Soergel bimodules: the Karoubi envelope of `SC²`.
See more: Elias–Khovanov, *Diagrammatics for Soergel categories*, §2.3, unnumbered.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 21, prose.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, §5.1, unnumbered (p. 30, prose).
See more: Lusztig, *Hecke algebras with unequal parameters*, §16.2, unnumbered.
See more: Elias–Williamson, *Soergel calculus*, §1.3, unnumbered.
Catalogue: rt-def-category-soergel-bimodules. -/
abbrev SBim (bs : J → C) : Type (max u v) := Idempotents.Karoubi (ShiftedSumCat bs)

/-- Soergel's special bimodules (the category `B`), by the criterion of his Lemma 5.13: `X` is
special if `X ⊕ Y ≅ Z` for finite direct sums `Y`, `Z` of shifted Bott–Samelson objects.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Remark 6.12 (unnumbered definition within the remark).
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
def IsSpecial (bs : J → C) : ObjectProperty C := fun X ↦
  ∃ Y Z : C, shiftedSums bs Y ∧ shiftedSums bs Z ∧ Nonempty (X ⊞ Y ≅ Z)

/-- `add B`: the objects realisable as a direct summand of a special object, `Y ≅ X ⊕ X'`.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Remark 6.12 (unnumbered definition within the remark).
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
def IsAddB (bs : J → C) : ObjectProperty C := fun X ↦
  ∃ Y X' : C, IsSpecial bs Y ∧ Nonempty (Y ≅ X ⊞ X')

/-- The category `add B`, full in the ambient category.
See more: Soergel, *Kazhdan–Lusztig polynomials and indecomposable bimodules over polynomial
rings*, Remark 6.12 (unnumbered definition within the remark).
Catalogue: rt-def-additive-closure-add-b-special-bimodules. -/
abbrev AddB (bs : J → C) : Type u := (IsAddB bs).FullSubcategory

/-- An object is p-split if each of its indecomposable direct summands `Y` (`X ≅ Y ⊕ Y'`) is
isomorphic to `B'(m)` for some `m : ℤ` and some `B'` satisfying `IsPerverse`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.2, unnumbered (p. 30).
Catalogue: rt-def-p-split-soergel-bimodule. -/
def IsPSplit (IsPerverse : ObjectProperty C) : ObjectProperty C := fun X ↦
  ∀ Y Y' : C, Nonempty (X ≅ Y ⊞ Y') → Indecomposable Y →
    ∃ (B : C) (m : ℤ), IsPerverse B ∧ Nonempty (Y ≅ B⟦m⟧)

end Soergel

section Semiring

variable (D : Type u) [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
  [MonoidalCategory D] [MonoidalPreadditive D]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The semiring of isomorphism classes `⟨M⟩` of objects: `⟨M⟩ + ⟨N⟩ = ⟨M ⊕ N⟩`,
`⟨M⟩ ⟨N⟩ = ⟨M ⊗ N⟩`; `NB(S₃)` is its value at `SBim(S₃)`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 27, prose.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
def SplitGrothendieckSemiring : Type u := Skeleton D

namespace SplitGrothendieckSemiring

variable {D}

/-- The class `⟨M⟩` of an object.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 27, prose.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
noncomputable def mk (X : D) : SplitGrothendieckSemiring D := toSkeleton X

/-- A representative of a class.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 27, prose.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
noncomputable abbrev out (a : SplitGrothendieckSemiring D) : D := (fromSkeleton D).obj a

local notation "ι" => fromSkeletonToSkeletonIso

/-- The semiring structure: sum from `⊕`, product from `⊗` (Mathlib's `Skeleton.instMonoid`).
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 27, prose.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
noncomputable instance : Semiring (SplitGrothendieckSemiring D) where
  __ := (inferInstanceAs (Monoid (Skeleton D)) : Monoid (Skeleton D))
  zero := mk 0
  add a b := mk (a.out ⊞ b.out)
  add_assoc a b c := congr_toSkeleton_of_iso <| biprod.mapIso (ι _) (Iso.refl _) ≪≫
    biprod.associator _ _ _ ≪≫ biprod.mapIso (Iso.refl _) (ι _).symm
  zero_add a := (congr_toSkeleton_of_iso <| biprod.mapIso (ι 0) (Iso.refl _) ≪≫
    (isoZeroBiprod (isZero_zero D)).symm).trans (toSkeleton_fromSkeleton_obj a)
  add_zero a := (congr_toSkeleton_of_iso <| biprod.mapIso (Iso.refl _) (ι 0) ≪≫
    (isoBiprodZero (isZero_zero D)).symm).trans (toSkeleton_fromSkeleton_obj a)
  add_comm a b := congr_toSkeleton_of_iso (biprod.braiding _ _)
  nsmul := @nsmulRec _ ⟨mk 0⟩ ⟨fun a b ↦ mk (a.out ⊞ b.out)⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  left_distrib a b c := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft a.out)
    exact congr_toSkeleton_of_iso <| whiskerLeftIso a.out (ι _) ≪≫
      (tensorLeft a.out).mapBiprod _ _ ≪≫ biprod.mapIso (ι _).symm (ι _).symm
  right_distrib a b c := by
    have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight c.out)
    exact congr_toSkeleton_of_iso <| whiskerRightIso (ι _) c.out ≪≫
      (tensorRight c.out).mapBiprod _ _ ≪≫ biprod.mapIso (ι _).symm (ι _).symm
  zero_mul a := congr_toSkeleton_of_iso <| whiskerRightIso (ι 0) a.out ≪≫
    ((tensorRight a.out).map_isZero (isZero_zero D)).iso (isZero_zero D)
  mul_zero a := congr_toSkeleton_of_iso <| whiskerLeftIso a.out (ι 0) ≪≫
    ((tensorLeft a.out).map_isZero (isZero_zero D)).iso (isZero_zero D)

end SplitGrothendieckSemiring

namespace SplitGrothendieckSemiring

variable {D} [HasShift D ℤ]

/-- Multiplication by `vⁿ`: the grading shift `v ⟨M⟩ = ⟨M(1)⟩`, `vⁿ ⟨M⟩ = ⟨M(n)⟩`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 27, prose.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
noncomputable def vShift (n : ℤ) (a : SplitGrothendieckSemiring D) : SplitGrothendieckSemiring D :=
  mk (a.out⟦n⟧)

/-- The action of `ℕ[v, v⁻¹] = AddMonoidAlgebra ℕ ℤ`: `(Σₙ pₙ vⁿ) ⟨M⟩ = Σₙ pₙ ⟨M(n)⟩`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules*, p. 27, prose.
Catalogue: rt-def-semiring-nb-soergel-bimodules-up-isomorphism. -/
noncomputable instance : SMul (AddMonoidAlgebra ℕ ℤ) (SplitGrothendieckSemiring D) where
  smul p a := p.coeff.sum fun n c ↦ c • vShift n a

end SplitGrothendieckSemiring

end Semiring

end CategoryTheory
