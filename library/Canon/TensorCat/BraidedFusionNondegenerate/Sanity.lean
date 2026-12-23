import Canon.TensorCat.BraidedFusionNondegenerate
import Canon.TensorCat.Nondegenerate.Sanity
import Canon.Lemmas.TensorCat.STilde
import Canon.Lemmas.TensorCat.STildeTrivialBraiding
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.STildeMatrix
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Tests for non-degenerate braided fusion categories

Throughout, `k` is an algebraically closed field and `C` is a braided fusion category over `k`.

* Invertibility of `S̃` does not depend on how the finitely many classes of simple objects are
  enumerated; it is the non-degeneracy of `S̃` as a bilinear form, the non-vanishing of its
  determinant, and the existence of a two-sided inverse matrix.
* The notion is `TensorCat.IsNondegenerate`, which is stated for a braided category without
  chosen duals, and it does not depend on the duals.
* A non-degenerate braided fusion category has trivial Müger centre, and a braided fusion
  category with a ribbon structure is modular exactly when it is non-degenerate.
* Examples: finite-dimensional vector spaces; the semion category; graded vector spaces of a
  finite abelian group with the braiding of an abelian 3-cocycle `(ω, c)`, exactly when no
  element other than the identity has trivial double braiding scalar `c(g,h) c(h,g)` with all
  elements.
* Non-examples: a braided fusion category with two classes of simple objects in which all
  double braidings of simple objects are trivial, such as a symmetric one; graded vector spaces
  of a non-trivial group with the trivial braiding, and super vector spaces, where all entries
  of `S̃` are `1`.
-/

namespace BraidedFusion

namespace NondegenerateSanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C]

section Rigid

variable [RightRigidCategory C] [IsFusion k C]

/-- Property. A braided fusion category is non-degenerate exactly when its matrix `S̃` is
non-degenerate as a bilinear form: a square matrix over a field is invertible exactly when its
left and right kernels are trivial. -/
theorem isNondegenerate_iff_nondegenerate [Finite (SimpleClass C)] :
    IsNondegenerate k C ↔ (sTildeMatrix k C).Nondegenerate := by
  classical
  constructor
  · rintro ⟨hF, hS⟩
    rw [Matrix.nondegenerate_iff_det_ne_zero]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hS).ne_zero
  · intro hS
    let _ := Fintype.ofFinite (SimpleClass C)
    exact ⟨inferInstance, (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (Matrix.nondegenerate_iff_det_ne_zero.1 hS))⟩

/-- Property. For any enumeration of the finitely many classes of simple objects: the category
is non-degenerate exactly when the determinant of `S̃` is not zero. -/
theorem isNondegenerate_iff_det_ne_zero [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] : IsNondegenerate k C ↔ (sTildeMatrix k C).det ≠ 0 := by
  rw [isNondegenerate_iff_nondegenerate, Matrix.nondegenerate_iff_det_ne_zero]

/-- Property, the source's form of the definition. For any enumeration of the finitely many
classes of simple objects: the category is non-degenerate exactly when `S̃` is an invertible
matrix. -/
theorem isNondegenerate_iff_isUnit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    IsNondegenerate k C ↔ IsUnit (sTildeMatrix k C) := by
  rw [isNondegenerate_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Property. In a non-degenerate braided fusion category some matrix is a two-sided inverse
of `S̃`. -/
theorem exists_mul_eq_one [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (h : IsNondegenerate k C) :
    ∃ M : Matrix (SimpleClass C) (SimpleClass C) k,
      sTildeMatrix k C * M = 1 ∧ M * sTildeMatrix k C = 1 := by
  obtain ⟨u, hu⟩ := (isNondegenerate_iff_isUnit k).1 h
  exact ⟨↑u⁻¹, by rw [← hu, Units.mul_inv], by rw [← hu, Units.inv_mul]⟩

/-- Link. The notion is `TensorCat.IsNondegenerate`, the notion of a non-degenerate braided
fusion category that is stated for a braided category without chosen duals. -/
theorem isNondegenerate_iff_tensorCat :
    IsNondegenerate k C ↔ TensorCat.IsNondegenerate k C := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  rw [isNondegenerate_iff_nondegenerate, isNondegenerate_iff_nondegenerate_sTildeMatrix]

/-- Property. A non-degenerate braided fusion category has trivial Müger centre: a simple
object that centralizes every object is isomorphic to the unit object. -/
theorem nonempty_iso_unit_of_isNondegenerate (h : IsNondegenerate k C) (X : C) [Simple X]
    (hX : ∀ Y : C, Centralize X Y) : Nonempty (X ≅ 𝟙_ C) :=
  TensorCat.NondegenerateSanity.nonempty_iso_unit_of_isNondegenerate k
    ((isNondegenerate_iff_tensorCat k).1 h) X hX

/-- Property. A braided fusion category with a ribbon structure `θ` is modular, that is, its
S-matrix is non-degenerate, exactly when it is non-degenerate. -/
theorem isModular_iff_isNondegenerate (θ : 𝟭 C ≅ 𝟭 C) (hθ : IsRibbon θ) :
    IsModular k θ ↔ IsNondegenerate k C := by
  rw [isNondegenerate_iff_tensorCat]
  exact TensorCat.NondegenerateSanity.isModular_iff_isNondegenerate k θ ⟨inferInstance, hθ⟩

/-- Non-example. A braided fusion category in which the double braiding `c_{Y,X} ∘ c_{X,Y}` of
any two simple objects is the identity, for instance a symmetric fusion category, is degenerate
as soon as it has two non-isomorphic simple objects: the numerator of `s̃_{X,Y}` is then
`d₋(X) d₊(Y)`, so that the rows of `S̃` are proportional. -/
theorem not_isNondegenerate_of_doubleBraiding_eq_id
    (hsymm : ∀ (X Y : C) [Simple X] [Simple Y], (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    {X Y : C} [Simple X] [Simple Y] (hXY : IsEmpty (X ≅ Y)) : ¬ IsNondegenerate k C := by
  classical
  rintro ⟨hF, hU⟩
  exact not_isUnit_sTildeMatrix_of_doubleBraiding_eq_id k hsymm
    ⟨SimpleClass.mk X, SimpleClass.mk Y,
      fun h => not_nonempty_iff.2 hXY ((SimpleClass.mk_eq_mk_iff X Y).1 h)⟩ hU

end Rigid

/-- Property. The choice of the duals is harmless: for any two choices of duals of a braided
fusion category, it is non-degenerate with the one exactly when it is with the other. -/
theorem isNondegenerate_iff_of_rightRigidCategory [IsFusion k C]
    (r₁ r₂ : RightRigidCategory C) :
    @IsNondegenerate k _ _ C _ _ _ _ _ r₁ _ ↔ @IsNondegenerate k _ _ C _ _ _ _ _ r₂ _ := by
  rw [@isNondegenerate_iff_tensorCat k _ _ C _ _ _ _ _ r₁ _,
    @isNondegenerate_iff_tensorCat k _ _ C _ _ _ _ _ r₂ _]

end General

section Examples

/-- Example. The category of finite-dimensional vector spaces over an algebraically closed
field, with its symmetric braiding, is a non-degenerate braided fusion category: it has one
class of simple objects and `S̃ = (1)`. -/
theorem isNondegenerate_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k] :
    @IsNondegenerate k _ _ (FGModuleCat.{u} k) _ _ _ _ _ _ fgModuleCat_isFusion := by
  have hF : IsFusion k (FGModuleCat.{u} k) := fgModuleCat_isFusion
  exact (isNondegenerate_iff_tensorCat k).2
    (TensorCat.NondegenerateSanity.isNondegenerate_fgModuleCat k)

end Examples

section GradedVectorSpaces

open groupCohomology VecG

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G] [Finite G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- Property. Graded vector spaces of a finite abelian group with the braiding of an abelian
3-cocycle `(ω, c)` are non-degenerate exactly when no element other than the identity has
trivial double braiding scalar `c(g,h) c(h,g)` with every element `h`. -/
theorem isNondegenerate_vecG_iff :
    IsNondegenerate k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ↔
      ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  rw [isNondegenerate_iff_nondegenerate, nondegenerate_sTildeMatrix_iff]

/-- Non-example. With the trivial abelian 3-cocycle, graded vector spaces of a non-trivial
finite abelian group are a symmetric fusion category; all entries of `S̃` are `1` and the
category is degenerate. -/
theorem not_isNondegenerate_vecG_one [Nontrivial G] :
    ¬ IsNondegenerate k
      (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) := by
  classical
  rintro ⟨hF, hS⟩
  exact not_isUnit_sTildeMatrix_one hS

/-- Non-example. Super vector spaces, the graded vector spaces of the group of order two with
the braiding scalar `-1` of the non-trivial object with itself, are degenerate: the double
braiding is trivial. -/
theorem not_isNondegenerate_sVec :
    ¬ IsNondegenerate k (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k))) := by
  rw [isNondegenerate_vecG_iff]
  intro h
  have h1 := h (Multiplicative.ofAdd 1) fun b => sVecCocycle_pairing _ b
  exact absurd h1 (by decide)

/-- Example. The semion category, graded vector spaces of the group of order two with the
cyclic abelian 3-cocycle of the fourth root of unity `i` (braiding scalar `i` of the
non-trivial object with itself), is a non-degenerate braided fusion category. -/
theorem isNondegenerate_semion :
    IsNondegenerate ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semionCyclic)) := by
  classical
  let _ := Fintype.ofFinite (SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle semionCyclic)))
  exact ⟨inferInstance, isUnit_sTildeMatrix_semion⟩

end GradedVectorSpaces

end NondegenerateSanity

end BraidedFusion
