import Canon.TensorCat.PivotalSMatrix
import Canon.TensorCat.Modular.Sanity
import Canon.TensorCat.TwistPivotal.Sanity
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.TwistPivotalTrace

/-!
# Tests for the S-matrix of a pivotal structure

* Link with the S-matrix of a twist: for the pivotal structure `u ∘ θ` of a twist `θ` the
  matrix is `TensorCat.sMatrix k θ`, and every pivotal structure of a braided category with
  duals is of this form for one twist.
* The entries in the form of the source: at the classes of two simple objects the entry is
  the trace of their double braiding, whatever the representatives; when `End 𝟙 = k` the entry
  times the identity of the unit object is that trace; for a spherical structure the left
  trace gives the same entry.
* Rules: the matrix is symmetric; in a fusion category its column of the unit class consists
  of the dimensions; for the spherical structure of a ribbon structure it does not change when
  both classes are replaced by their duals; a pre-modular category is modular exactly when
  this matrix is non-degenerate.
* Values: vector spaces, `S = (1)`; graded vector spaces of an abelian group with the braiding
  `c` of an abelian 3-cocycle, `S = (c g h * c h g)`; the semion category,
  `S = (1, 1; 1, -1)`, which is non-degenerate; super vector spaces, where every entry is `1`
  and the matrix is degenerate; the pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3`
  over `ℤ/7`, `S = (4 ^ (x y))`, where the entry at `1`, `1` is `4` and not its inverse `2`,
  and the entries of the row of `1` are `1, 4, 2`, not all equal.
* A pivotal structure that is not spherical, on the same pointed category: the entry at
  `1`, `0` is `2`, while the left trace of the same double braiding is `4`.
-/

namespace TensorCat

namespace PivotalSMatrixSanity

universe w v u

open CategoryTheory MonoidalCategory Pointed TwistPivotalSanity

/-! ### General rules -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- For the pivotal structure `u ∘ θ` of a twist `θ` the S-matrix is the S-matrix of `θ`. -/
theorem pivotalSMatrix_twistPivotal (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) :
    pivotalSMatrix k (twistPivotal θ h) = sMatrix k θ :=
  rfl

/-- The S-matrix of any pivotal structure is the S-matrix of a twist, the one twist of which
it is the pivotal structure. -/
theorem existsUnique_pivotalSMatrix_eq_sMatrix (P : PivotalCategoryB C) :
    ∃! θ : 𝟭 C ≅ 𝟭 C, ∃ h : IsTwist θ, twistPivotal θ h = P ∧
      pivotalSMatrix k P = sMatrix k θ := by
  obtain ⟨θ, ⟨h, hP⟩, huniq⟩ := existsUnique_twistPivotal_eq P
  refine ⟨θ, ⟨h, hP, ?_⟩, fun θ' ⟨h', hP', _⟩ => huniq θ' ⟨h', hP'⟩⟩
  subst hP
  rfl

/-- The entry at the classes of two simple objects is the trace of their double braiding:
the choice of representatives does not matter. -/
theorem pivotalSMatrix_mk (P : PivotalCategoryB C) (X Y : C) [Simple X] [Simple Y] :
    pivotalSMatrix k P (SimpleClass.mk X) (SimpleClass.mk Y) =
      endScalar k (rightTraceOf P ((β_ X Y).hom ≫ (β_ Y X).hom)) := by
  obtain ⟨θ, ⟨h, rfl⟩, -⟩ := existsUnique_twistPivotal_eq P
  exact ModularSanity.sMatrix_mk k θ X Y

/-- When the endomorphisms of the unit object are the scalars, the entry is the scalar of the
source: the entry times the identity of the unit object is the trace of the double braiding. -/
theorem pivotalSMatrix_smul_id_unit (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (P : PivotalCategoryB C) (a b : SimpleClass C) :
    pivotalSMatrix k P a b • 𝟙 (𝟙_ C) =
      rightTraceOf P ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom) :=
  endScalar_smul_id_eq hU _

/-- For a spherical structure the left trace gives the same entry. -/
theorem pivotalSMatrix_eq_leftTraceOf (P : PivotalCategoryB C) (hP : IsSphericalOf P)
    (a b : SimpleClass C) :
    pivotalSMatrix k P a b =
      endScalar k (leftTraceOf P ((β_ a.out b.out).hom ≫ (β_ b.out a.out).hom)) :=
  congrArg (endScalar k) (@IsSpherical.leftTrace_eq_rightTrace C _ _ _ P hP _ _).symm

/-- The S-matrix is symmetric. -/
theorem pivotalSMatrix_symm_apply (P : PivotalCategoryB C) (a b : SimpleClass C) :
    pivotalSMatrix k P a b = pivotalSMatrix k P b a := by
  obtain ⟨θ, ⟨h, rfl⟩, -⟩ := existsUnique_twistPivotal_eq P
  exact ModularSanity.sMatrix_symm_apply k θ a b

/-- In a fusion category the column of the unit class consists of the dimensions, the traces
of the identities: `s_{X,𝟙} = d(X)`. -/
theorem pivotalSMatrix_unit_right [IsFusion k C] (P : PivotalCategoryB C) (a : SimpleClass C) :
    pivotalSMatrix k P a (SimpleClass.unit k C) = endScalar k (rightTraceOf P (𝟙 a.out)) := by
  obtain ⟨θ, ⟨h, rfl⟩, -⟩ := existsUnique_twistPivotal_eq P
  exact ModularSanity.sMatrix_unit_right_eq k θ a

/-- For the spherical structure of a ribbon structure on a fusion category the S-matrix does
not change when both classes are replaced by their duals: `s_{X^*,Y^*} = s_{X,Y}`. -/
theorem pivotalSMatrix_dual_dual [IsFusion k C] (θ : 𝟭 C ≅ 𝟭 C) (h : IsRibbon θ)
    (a b : SimpleClass C) :
    pivotalSMatrix k (twistPivotal θ h.1) (SimpleClass.dual k a) (SimpleClass.dual k b) =
      pivotalSMatrix k (twistPivotal θ h.1) a b :=
  ModularSanity.sMatrix_dual_dual k θ ⟨inferInstance, h⟩ a b

/-- A pre-modular category is modular exactly when the S-matrix of its spherical structure is
non-degenerate. -/
theorem isModular_iff_nondegenerate_pivotalSMatrix (θ : 𝟭 C ≅ 𝟭 C)
    (h : IsPremodular k θ) :
    IsModular k θ ↔
      ∃ _ : Finite (SimpleClass C), (pivotalSMatrix k (twistPivotal θ h.2.1)).Nondegenerate :=
  ⟨fun hM => hM.2, fun hS => ⟨h, hS⟩⟩

end General

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- The only entry of the S-matrix of vector spaces, with the pivotal structure of the trivial
twist, is `1`. -/
theorem pivotalSMatrix_vec (a b : SimpleClass (FGModuleCat.{u} k)) :
    pivotalSMatrix k
      (twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} k))) (isTwist_refl_fgModuleCat k)) a b = 1 :=
  ModularSanity.sMatrix_vec k a b

end Vec

/-! ### Graded vector spaces with the braiding of an abelian 3-cocycle -/

section VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- For graded vector spaces of an abelian group with the braiding `c` of an abelian
3-cocycle and the spherical structure of the twist `c g g`, the entry of the S-matrix at the
classes of `δ_g` and `δ_h` is `c g h * c h g`. -/
theorem pivotalSMatrix_vecG (g h : G) :
    pivotalSMatrix k (twistPivotal (VecG.twist ζ) (VecG.isRibbon_twist ζ).1)
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g)
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) h) =
      ζ.1.2 g h * ζ.1.2 h g :=
  ModularSanity.sMatrix_vecG ζ g h

/-- The S-matrix of the semion category has the entries `1, 1, 1, -1`. -/
theorem pivotalSMatrix_semion (a b : Multiplicative (ZMod 2)) :
    pivotalSMatrix ℂ
      (twistPivotal (VecG.twist ModularSanity.semionCocycle)
        (VecG.isRibbon_twist ModularSanity.semionCocycle).1)
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle ModularSanity.semionCocycle) a)
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle ModularSanity.semionCocycle) b) =
      (-1) ^ (a.toAdd.val * b.toAdd.val) :=
  ModularSanity.sMatrix_semion a b

/-- The S-matrix of the semion category is non-degenerate. -/
theorem nondegenerate_pivotalSMatrix_semion :
    (pivotalSMatrix ℂ
      (twistPivotal (VecG.twist ModularSanity.semionCocycle)
        (VecG.isRibbon_twist ModularSanity.semionCocycle).1)).Nondegenerate :=
  ModularSanity.isModular_semion.2.2

/-- Every entry of the S-matrix of super vector spaces is `1`. -/
theorem pivotalSMatrix_superVec (a b : Multiplicative (ZMod 2)) :
    pivotalSMatrix k
      (twistPivotal (VecG.twist (ModularSanity.superCocycle k))
        (VecG.isRibbon_twist (ModularSanity.superCocycle k)).1)
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle (ModularSanity.superCocycle k)) a)
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle (ModularSanity.superCocycle k)) b) =
      1 := by
  rw [pivotalSMatrix_vecG, ← Units.val_mul]
  change ((cyclicBraid (-1 : kˣ) a b * cyclicBraid (-1 : kˣ) b a : kˣ) : k) = _
  rw [cyclicBraid_mul_cyclicBraid, neg_one_sq, one_pow, Units.val_one]

/-- The S-matrix of super vector spaces is degenerate. -/
theorem not_nondegenerate_pivotalSMatrix_superVec :
    ¬ (pivotalSMatrix k
      (twistPivotal (VecG.twist (ModularSanity.superCocycle k))
        (VecG.isRibbon_twist (ModularSanity.superCocycle k)).1)).Nondegenerate :=
  fun h => ModularSanity.not_isModular_superVec
    ⟨ModularSanity.isPremodular_vecG _, inferInstance, h⟩

end VecG

/-! ### The pointed category of `ℤ/3` over `ℤ/7` -/

section PointedThree

attribute [local instance] fact_prime_seven

/-- For the spherical structure of the twist of the quadratic form the S-matrix is
`(4 ^ (x y))`: the entry at `x`, `y` is the double braiding `b(x, y) b(y, x)`. -/
theorem pivotalSMatrix_twistThree (x y : ZMod 3) :
    pivotalSMatrix (ZMod 7)
      (twistPivotal twistThree (Pointed.isRibbon_quadraticTwist bicharThree).1)
      (SimpleClass.mk (⟨x⟩ : Pointed bicharThree))
      (SimpleClass.mk (⟨y⟩ : Pointed bicharThree)) = 4 ^ (x.val * y.val) :=
  ModularSanity.sMatrix_twistThree x y

/-- The entry at the degrees `1`, `1` is `4`; it is not `2`, the trace of the inverse of the
double braiding, and not `1`, the product of the dimensions. -/
theorem pivotalSMatrix_twistThree_one_one :
    pivotalSMatrix (ZMod 7)
      (twistPivotal twistThree (Pointed.isRibbon_quadraticTwist bicharThree).1)
      (SimpleClass.mk (⟨1⟩ : Pointed bicharThree))
      (SimpleClass.mk (⟨1⟩ : Pointed bicharThree)) = 4 := by
  rw [pivotalSMatrix_twistThree]
  decide

/-- The entries of the row of the degree `1` are `1`, `4`, `2`: the entry depends on the
second class. -/
theorem pivotalSMatrix_twistThree_row_one :
    pivotalSMatrix (ZMod 7)
        (twistPivotal twistThree (Pointed.isRibbon_quadraticTwist bicharThree).1)
        (SimpleClass.mk (⟨1⟩ : Pointed bicharThree))
        (SimpleClass.mk (⟨0⟩ : Pointed bicharThree)) = 1 ∧
      pivotalSMatrix (ZMod 7)
        (twistPivotal twistThree (Pointed.isRibbon_quadraticTwist bicharThree).1)
        (SimpleClass.mk (⟨1⟩ : Pointed bicharThree))
        (SimpleClass.mk (⟨2⟩ : Pointed bicharThree)) = 2 := by
  rw [pivotalSMatrix_twistThree, pivotalSMatrix_twistThree]
  decide

/-- A pivotal structure that is not spherical: the twist of the quadratic form multiplied by
the character `2 ^ x` is a twist, and for its pivotal structure the entry at the degrees
`1`, `0` is `2`. -/
theorem pivotalSMatrix_charTwistThree_one_zero :
    IsTwist charTwistThree ∧ ∀ h : IsTwist charTwistThree,
      pivotalSMatrix (ZMod 7) (twistPivotal charTwistThree h)
        (SimpleClass.mk (⟨1⟩ : Pointed bicharThree))
        (SimpleClass.mk (⟨0⟩ : Pointed bicharThree)) = 2 := by
  refine ⟨(isTwist_autOfUnits_iff _).2 (by decide), fun h => ?_⟩
  rw [pivotalSMatrix, out_mk, out_mk, rightTrace_twistPivotal, endScalar_eq_scalar,
    scalar_ribbonTrace, charTwistThree, scalar_autOfUnits_hom_app]
  simp only [scalar_comp, scalar_braiding_hom]
  decide

/-- For that pivotal structure the left trace of the same double braiding is `4`, not `2`: the
entry is the right trace. -/
theorem endScalar_leftTrace_charTwistThree_one_zero (h : IsTwist charTwistThree) :
    endScalar (ZMod 7) (@PivotalCategoryB.leftTrace _ _ _ _ (twistPivotal charTwistThree h) _
      ((β_ (⟨1⟩ : Pointed bicharThree) (⟨0⟩ : Pointed bicharThree)).hom ≫
        (β_ (⟨0⟩ : Pointed bicharThree) (⟨1⟩ : Pointed bicharThree)).hom)) = 4 := by
  rw [leftTrace_twistPivotal, endScalar_eq_scalar, scalar_ribbonTrace, charTwistThree,
    scalar_autOfUnits_hom_app]
  simp only [scalar_rightAdjointMate, scalar_comp, scalar_braiding_hom]
  decide

end PointedThree

end PivotalSMatrixSanity

end TensorCat
