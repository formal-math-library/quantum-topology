/-
Tests for the S-matrix of a ribbon category.
-/
import Canon.TensorCat.RibbonSMatrix
import Canon.TensorCat.Modular
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.TensorCat.PremodularTrace
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.Lemmas.TensorCat.VecG.CyclicThreeComplex
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for the S-matrix of a ribbon category

* The entry: `s_{X,Y}` is the trace of the composite `X ⊗ Y ⟶ Y ⊗ X ⟶ X ⊗ Y` of two
  braidings.
* Properties: the array is symmetric; isomorphic labels give equal entries; the row of the
  unit object lists the dimensions, and its entry at the unit object is the identity; in a
  symmetric category `s_{X,Y}` is the dimension of `X ⊗ Y`; a braided functor that preserves
  the twists carries entries to entries.
* The matrix of scalars: in a linear category the scalar of `s_{X,Y}` is the entry of
  `TensorCat.sMatrix` at the classes of `X` and `Y`, and, when the endomorphisms of the unit
  object are the scalars, the entries at the chosen representatives of two classes are the
  entries of `TensorCat.sMatrix` times the identity.
* Values: for vector spaces every entry is the identity; for the vector spaces graded by an
  abelian group with the braiding of an abelian 3-cocycle `(ω, c)` the entry at the
  one-dimensional objects of degrees `g`, `h` is `c(g, h) c(h, g)`; for the semion the array
  on the two one-dimensional objects is `(1, 1; 1, -1)`, so that `s` is not the product of the
  dimensions; for the group of order three with `c(x, y) = ω ^ (x y)` the entries are
  `ω ^ (2 x y)`, not the `ω ^ (x y)` of the array with a dual label or an inverse braiding.
-/

namespace TensorCat

namespace RibbonSMatrixSanity

open CategoryTheory MonoidalCategory Limits Module groupCohomology
  groupCohomology.mulAbelianCocycles₃ Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v₂ u₂

/-! ### The entries and their first properties -/

section General

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)

/-- The entry at `(X, Y)` is the trace with respect to `θ` of `c_{Y,X} ∘ c_{X,Y}`, the
composite `X ⊗ Y ⟶ Y ⊗ X ⟶ X ⊗ Y` of two braidings. -/
theorem ribbonSMatrix_apply (X Y : {X : C // Simple X}) :
    ribbonSMatrix hθ X Y = ribbonTrace θ ((β_ X.1 Y.1).hom ≫ (β_ Y.1 X.1).hom) :=
  rfl

/-- The S-matrix is symmetric: `s_{X,Y} = s_{Y,X}`. -/
theorem ribbonSMatrix_symm (X Y : {X : C // Simple X}) :
    ribbonSMatrix hθ X Y = ribbonSMatrix hθ Y X :=
  sPairing_symm θ X.1 Y.1

/-- Isomorphic labels have equal rows and equal columns, so that the array is one on the
isomorphism classes of simple objects. -/
theorem ribbonSMatrix_eq_of_iso {X X' Y Y' : {X : C // Simple X}} (e : X.1 ≅ X'.1)
    (e' : Y.1 ≅ Y'.1) : ribbonSMatrix hθ X Y = ribbonSMatrix hθ X' Y' :=
  sPairing_congr θ e e'

/-- The row of the unit object, when it is simple, lists the dimensions: `s_{𝟙,Y} = dim Y`. -/
theorem ribbonSMatrix_unit_left [Simple (𝟙_ C)] (Y : {X : C // Simple X}) :
    ribbonSMatrix hθ ⟨𝟙_ C, inferInstance⟩ Y = ribbonDim θ Y.1 :=
  sPairing_unit_left θ Y.1

/-- The entry at the unit object twice is the identity of the unit object. -/
theorem ribbonSMatrix_unit_unit [Simple (𝟙_ C)] :
    ribbonSMatrix hθ ⟨𝟙_ C, inferInstance⟩ ⟨𝟙_ C, inferInstance⟩ = 𝟙 (𝟙_ C) :=
  (sPairing_unit_left θ (𝟙_ C)).trans (ribbonDim_unit θ hθ.1.app_unit)

/-- A braided monoidal functor that preserves the twists carries the entry at `(X, Y)` to the
entry at `(F X, F Y)`, when these are simple, along the unit isomorphism of the functor. -/
theorem ribbonSMatrix_map {D : Type u₂} [Category.{v₂} D] [HasZeroMorphisms D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] (F : C ⥤ D) [F.Braided]
    {θ' : 𝟭 D ≅ 𝟭 D} (hθ' : IsRibbon θ') (h : PreservesTwist F θ θ')
    (X Y : {X : C // Simple X}) (hX : Simple (F.obj X.1)) (hY : Simple (F.obj Y.1)) :
    ribbonSMatrix hθ' ⟨F.obj X.1, hX⟩ ⟨F.obj Y.1, hY⟩ =
      ε F ≫ F.map (ribbonSMatrix hθ X Y) ≫ η F :=
  sPairing_map F h X.1 Y.1

end General

section Symmetric

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [MonoidalCategory C]
  [SymmetricCategory C] [RightRigidCategory C]

/-- In a symmetric category, with the identity as ribbon structure, the double braiding is
trivial and `s_{X,Y}` is the dimension of `X ⊗ Y`. -/
theorem ribbonSMatrix_refl_of_symmetric (X Y : {X : C // Simple X}) :
    ribbonSMatrix (isRibbon_refl_of_symmetric (C := C)) X Y =
      ribbonDim (Iso.refl (𝟭 C)) (X.1 ⊗ Y.1) :=
  sPairing_refl_of_symmetric X.1 Y.1

end Symmetric

/-! ### The matrix of scalars of a linear category -/

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : IsRibbon θ)

/-- In a `k`-linear category the scalar of the entry at `(X, Y)` is the entry of the matrix
`TensorCat.sMatrix` at the classes of `X` and `Y`. -/
theorem endScalar_ribbonSMatrix (X Y : C) [hX : Simple X] [hY : Simple Y] :
    endScalar k (ribbonSMatrix hθ ⟨X, hX⟩ ⟨Y, hY⟩) =
      sMatrix k θ (SimpleClass.mk X) (SimpleClass.mk Y) :=
  (sMatrix_mk_mk k θ X Y).symm

/-- When the endomorphisms of the unit object are the scalars, as in a fusion category, the
entries at the chosen representatives of two classes of simple objects are the entries of
`TensorCat.sMatrix`, times the identity of the unit object. -/
theorem ribbonSMatrix_out (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (a b : SimpleClass C) :
    ribbonSMatrix hθ ⟨a.out, inferInstance⟩ ⟨b.out, inferInstance⟩ =
      sMatrix k θ a b • 𝟙 (𝟙_ C) :=
  (endScalar_smul_id_eq hU _).symm

/-- The rows are characters of the fusion rules: in a braided fusion category over an
algebraically closed field, with a ribbon structure `θ`, the scalars of the entries satisfy
`s_{X,Y} s_{X,Z} = d_X ∑_W N_{Y Z}^W s_{X,W}`, where `W` runs over the classes of simple
objects, `d_X` is the dimension of `X` and `N_{Y Z}^W` is the multiplicity of `W` in
`Y ⊗ Z`. -/
theorem endScalar_ribbonSMatrix_mul [IsAlgClosed k] [IsFusion k C] [Fintype (SimpleClass C)]
    (x y z : SimpleClass C) :
    endScalar k (ribbonSMatrix hθ ⟨x.out, inferInstance⟩ ⟨y.out, inferInstance⟩) *
        endScalar k (ribbonSMatrix hθ ⟨x.out, inferInstance⟩ ⟨z.out, inferInstance⟩) =
      endScalar k (ribbonDim θ x.out) *
        ∑ w : SimpleClass C, (fusionCoeff k y.out z.out w.out : k) *
          endScalar k (ribbonSMatrix hθ ⟨x.out, inferInstance⟩ ⟨w.out, inferInstance⟩) :=
  endScalar_sPairing_mul_endScalar_sPairing k θ hθ.1 x y z

end Linear

/-! ### Values -/

section Vec

variable (k : Type u) [Field k]

/-- For finite-dimensional vector spaces, with the identity as ribbon structure, the simple
objects are the lines and every entry of the S-matrix is the identity of the unit object. -/
theorem ribbonSMatrix_vec (X Y : {X : FGModuleCat.{u} k // Simple X}) :
    ribbonSMatrix (isRibbon_refl_of_symmetric (C := FGModuleCat.{u} k)) X Y =
      𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  have := X.2
  have := Y.2
  change sPairing (Iso.refl (𝟭 (FGModuleCat.{u} k))) X.1 Y.1 = _
  rw [fgModuleCat_sPairing_refl, fgModuleCat_finrank_eq_one_of_simple,
    fgModuleCat_finrank_eq_one_of_simple, Nat.cast_one, mul_one, one_smul]

end Vec

section Graded

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- For the vector spaces graded by an abelian group `G`, braided by an abelian 3-cocycle
`(ω, c)` and with the twist `θ_g = c(g, g)`, the entry at the one-dimensional objects of
degrees `g` and `h` is `c(g, h) c(h, g)`. -/
theorem ribbonSMatrix_vecG (g h : G) :
    ribbonSMatrix (VecG.isRibbon_twist ζ) ⟨VecG.single k (toCocycle ζ) g, inferInstance⟩
        ⟨VecG.single k (toCocycle ζ) h, inferInstance⟩ =
      ((ζ.1.2 g h * ζ.1.2 h g : kˣ) : k) • 𝟙 (𝟙_ (VecG k (toCocycle ζ))) :=
  VecG.sPairing_twist_single ζ g h

end Graded

section Semion

open VecG

/-- The semion category, a ribbon category, has two classes of simple objects, of the
one-dimensional objects of degrees `0` and `1` in `ℤ/2`; on these two objects the S-matrix is
`(1, 1; 1, -1)`. -/
theorem ribbonSMatrix_semion (g h : Multiplicative (ZMod 2)) :
    ribbonSMatrix (isRibbon_twist semion) ⟨single ℂ (toCocycle semion) g, inferInstance⟩
        ⟨single ℂ (toCocycle semion) h, inferInstance⟩ =
      (if g = genTwo ∧ h = genTwo then (-1 : ℂ) else 1) •
        𝟙 (𝟙_ (VecG ℂ (toCocycle semion))) := by
  rw [ribbonSMatrix_vecG, semion_braid, semion_braid]
  rcases eq_one_or_eq_genTwo g with rfl | rfl <;> rcases eq_one_or_eq_genTwo h with rfl | rfl <;>
    simp [one_ne_genTwo, imagUnit]

/-- The entry of the semion with itself is minus the identity, and its entry with the unit
object is the identity: the rows of the S-matrix are not constant. -/
theorem ribbonSMatrix_semion_genTwo_ne :
    ribbonSMatrix (isRibbon_twist semion) ⟨single ℂ (toCocycle semion) genTwo, inferInstance⟩
        ⟨single ℂ (toCocycle semion) genTwo, inferInstance⟩ ≠
      ribbonSMatrix (isRibbon_twist semion) ⟨single ℂ (toCocycle semion) genTwo, inferInstance⟩
        ⟨single ℂ (toCocycle semion) 1, inferInstance⟩ := by
  rw [ribbonSMatrix_semion, ribbonSMatrix_semion, if_pos ⟨rfl, rfl⟩,
    if_neg fun h => one_ne_genTwo h.2]
  intro h
  have h2 := congrArg (endScalar ℂ) h
  rw [endScalar_smul_id ℂ (id_unit_ne_zero _), endScalar_smul_id ℂ (id_unit_ne_zero _)] at h2
  norm_num at h2

/-- The S-matrix is not the array of the products of the dimensions: the semion has
dimension `1`, and its entry with itself is minus the identity. -/
theorem ribbonSMatrix_semion_ne_ribbonDim_comp :
    ribbonSMatrix (isRibbon_twist semion) ⟨single ℂ (toCocycle semion) genTwo, inferInstance⟩
        ⟨single ℂ (toCocycle semion) genTwo, inferInstance⟩ ≠
      ribbonDim (twist semion) (single ℂ (toCocycle semion) genTwo) ≫
        ribbonDim (twist semion) (single ℂ (toCocycle semion) genTwo) := by
  have hd : ribbonDim (twist semion) (single ℂ (toCocycle semion) genTwo) =
      𝟙 (𝟙_ (VecG ℂ (toCocycle semion))) := by
    rw [ribbonDim_twist, show Fintype.card (single ℂ (toCocycle semion) genTwo).ι = 1 from
      Fintype.card_unique, Nat.cast_one, one_smul]
  rw [ribbonSMatrix_semion, if_pos ⟨rfl, rfl⟩, hd, Category.comp_id]
  intro h
  have h2 := congrArg (endScalar ℂ) h
  rw [endScalar_smul_id ℂ (id_unit_ne_zero _),
    ← one_smul ℂ (𝟙 (𝟙_ (VecG ℂ (toCocycle semion)))),
    endScalar_smul_id ℂ (id_unit_ne_zero _)] at h2
  norm_num at h2

end Semion

section CyclicThree

open VecG

/-- For the vector spaces graded by `ℤ/3`, braided by `c(x, y) = ω ^ (x y)` with
`ω = exp (2 π i / 3)` and with the twist `θ_x = ω ^ (x ^ 2)`, the entry at the one-dimensional
objects of degrees `x` and `y` is `ω ^ (2 x y)`. -/
theorem ribbonSMatrix_cyclicThreeComplex (g h : Multiplicative (ZMod 3)) :
    ribbonSMatrix (isRibbon_twist cyclicThreeComplex)
        ⟨single ℂ (toCocycle cyclicThreeComplex) g, inferInstance⟩
        ⟨single ℂ (toCocycle cyclicThreeComplex) h, inferInstance⟩ =
      ((cubeRootUnit : ℂ) ^ (2 * (g.toAdd.val * h.toAdd.val))) •
        𝟙 (𝟙_ (VecG ℂ (toCocycle cyclicThreeComplex))) := by
  rw [ribbonSMatrix_vecG, cyclicThreeComplex_braid, cyclicThreeComplex_braid, ← pow_add,
    ← Units.val_pow_eq_pow_val]
  congr 2
  rw [cubeRootUnit_pow_eq_pow_iff]
  revert g h
  decide

/-- The trace of the double braiding of the dual of the object of degree `x` with the object
of degree `y` is `ω ^ (x y)`: the array with a dual label. -/
theorem sPairing_rightDual_cyclicThreeComplex (g h : Multiplicative (ZMod 3)) :
    sPairing (twist cyclicThreeComplex) (single ℂ (toCocycle cyclicThreeComplex) g)ᘁ
        (single ℂ (toCocycle cyclicThreeComplex) h) =
      ((cubeRootUnit : ℂ) ^ (g.toAdd.val * h.toAdd.val)) •
        𝟙 (𝟙_ (VecG ℂ (toCocycle cyclicThreeComplex))) := by
  obtain ⟨e⟩ := nonempty_rightDual_single_iso (k := ℂ) (ω := toCocycle cyclicThreeComplex) g
  rw [sPairing_congr (twist cyclicThreeComplex) e (Iso.refl _), sPairing_twist_single,
    cyclicThreeComplex_braid, cyclicThreeComplex_braid, ← pow_add, ← Units.val_pow_eq_pow_val]
  congr 2
  rw [cubeRootUnit_pow_eq_pow_iff]
  clear e
  revert g h
  decide

/-- The entry `s_{X,Y}` has no dual: at the generator of `ℤ/3` twice it is `ω ^ 2`, and the
trace of the double braiding of the dual of the generator with the generator is `ω`. -/
theorem ribbonSMatrix_cyclicThreeComplex_ne_sPairing_rightDual :
    ribbonSMatrix (isRibbon_twist cyclicThreeComplex)
        ⟨single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1), inferInstance⟩
        ⟨single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1), inferInstance⟩ ≠
      sPairing (twist cyclicThreeComplex)
        (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))ᘁ
        (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1)) := by
  rw [ribbonSMatrix_cyclicThreeComplex, sPairing_rightDual_cyclicThreeComplex]
  intro h
  have h2 := congrArg (endScalar ℂ) h
  rw [endScalar_smul_id ℂ (id_unit_ne_zero _), endScalar_smul_id ℂ (id_unit_ne_zero _),
    ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj,
    cubeRootUnit_pow_eq_pow_iff] at h2
  revert h2
  decide

/-- The entry is the trace of the double braiding `c_{Y,X} ∘ c_{X,Y}`, not of its inverse:
at the generator of `ℤ/3` twice the two traces are `ω ^ 2` and `ω`. -/
theorem ribbonSMatrix_cyclicThreeComplex_ne_ribbonTrace_inv :
    ribbonSMatrix (isRibbon_twist cyclicThreeComplex)
        ⟨single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1), inferInstance⟩
        ⟨single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1), inferInstance⟩ ≠
      ribbonTrace (twist cyclicThreeComplex)
        ((β_ (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))
            (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))).inv ≫
          (β_ (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))
            (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))).inv) := by
  intro h
  have hD := ribbonSMatrix_cyclicThreeComplex (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have hM := hD
  rw [h] at hM
  rw [ribbonSMatrix_apply] at hD
  rw [ribbonTrace_twist] at hD hM
  have h1 := congrArg (endScalar ℂ) hD
  have h2 := congrArg (endScalar ℂ) hM
  rw [endScalar_smul_id ℂ (id_unit_ne_zero _), endScalar_smul_id ℂ (id_unit_ne_zero _)] at h1 h2
  have : Unique (PUnit.{1} × PUnit.{1}) := ⟨⟨(PUnit.unit, PUnit.unit)⟩, fun _ => rfl⟩
  have hu : ∀ A : Matrix (PUnit.{1} × PUnit.{1}) (PUnit.{1} × PUnit.{1}) ℂ,
      A.trace = A (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) := fun A =>
    Fintype.sum_unique fun i => A i i
  have hmul : ∀ A B : Matrix (PUnit.{1} × PUnit.{1}) (PUnit.{1} × PUnit.{1}) ℂ, A * B = 1 →
      A.trace * B.trace = 1 := fun A B hAB => by
    have h3 := congrFun (congrFun hAB (PUnit.unit, PUnit.unit)) (PUnit.unit, PUnit.unit)
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at h3
    rw [hu, hu]
    exact h3
  have hc := congrArg mat
    (show ((β_ (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))
        (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))).inv ≫
          (β_ (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))
            (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))).inv) ≫
        ((β_ (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))
            (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))).hom ≫
          (β_ (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))
            (single ℂ (toCocycle cyclicThreeComplex) (Multiplicative.ofAdd 1))).hom) = 𝟙 _ by
      simp)
  rw [mat_comp, mat_id] at hc
  have h3 := (congrArg₂ (· * ·) h2.symm h1.symm).trans (hmul _ _ hc)
  rw [← pow_add, ← Units.val_pow_eq_pow_val, Units.val_eq_one, ← pow_zero cubeRootUnit,
    cubeRootUnit_pow_eq_pow_iff] at h3
  revert h3
  decide

end CyclicThree

end RibbonSMatrixSanity

end TensorCat
