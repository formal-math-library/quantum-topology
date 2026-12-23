import Canon.TensorCat.Modular
import Canon.TensorCat.GlobalDim
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.PointedClasses
import Canon.Lemmas.TensorCat.RibbonDualClass
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Lemmas.TensorCat.SquaredNormValues
import Canon.Lemmas.TensorCat.VecExtension
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecG.CenterSMatrix
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.Ribbon
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.TensorCat.VecRibbon
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Tests for pre-modular and modular categories

* Finite-dimensional vector spaces with the trivial twist form a modular category: one class
  of simple objects, `S = (1)`, `T = (1)`, dimension `1`.
* The representations of the group with two elements, with the trivial twist, are
  pre-modular and not modular: the S-matrix of a symmetric category has rank one.
* Graded vector spaces of a finite abelian group `G` with the associator and the braiding of
  an abelian 3-cocycle `(ω, c)` and the twist `c g g` are pre-modular, with twists `c g g`,
  S-matrix `(c g h * c h g)` and dimension the order of `G`; they are modular exactly when no
  `g ≠ 1` has `c g h * c h g = 1` for all `h`.  For the cyclic group of order `n` and
  `c(a, b) = ξ ^ (a b)` this says that `ξ ^ 2` has order `n`: the semion category (`n = 2`,
  `ξ = i` over `ℂ`) is modular with `S = (1, 1; 1, -1)` and twists `1, i`, while super
  vector spaces (`ξ = -1`) and the trivial 3-cocycle on a non-trivial group are not.
* The same categories with the twist `c g g * χ g`, for a character `χ` with values `1` and
  `-1`, are again pre-modular; the simple objects now have the dimensions `χ g`, and the
  dimension of the category is still the order of `G`, the sum of their squares.
* Multiplication by `2` on vector spaces is not a ribbon structure, graded vector spaces of
  an infinite group have infinitely many classes of simple objects, and the category of the
  simple objects alone of a pointed category is not fusion: none of them is pre-modular; nor
  are complex vector spaces over the real numbers, which are multifusion and ribbon but have
  `ℂ` as the endomorphisms of the unit object.
* The pointed category of the bicharacter `2 ^ (x y)` on `ℤ/3` over `ℤ/7` with the twist of
  its quadratic form: twists `1, 2, 2`, T-matrix `diag (1, 4, 4)`, dimensions `1`, S-matrix
  `(4 ^ (x y))`, which is non-degenerate; the squares of the dimensions add up to `3`, but the
  category is not pre-modular, so it is not modular and its dimension is the default `0`.
* General rules: the twist, the dimension and the entries of the S-matrix do not depend on
  the chosen representatives; the S-matrix is symmetric, its column of the unit class
  consists of the dimensions, and it does not change when both classes are replaced by their
  duals; the matrix of the sources that put a dual on the first index, with the entries
  `tr(c_{Y,X^*} ∘ c_{X^*,Y})`, is the S-matrix with its rows permuted by the duality of the
  classes, and it is non-degenerate exactly when the S-matrix is; dimensions are
  multiplicative and equal on an object and its dual; the T-matrix is
  inverse to the diagonal matrix of the twists; modularity is the non-vanishing of the
  determinant of the S-matrix; the dimension of a pre-modular category is the finite sum of
  the squares of the dimensions of the classes of simple objects, over an algebraically closed
  field it is the global dimension `TensorCat.globalDim`, and it is `0` when the category is
  not pre-modular.
* The source's notions back: on an object with `End X = k` the twist is its scalar times the
  identity, the scalar is not zero and is the only one; the diagonal entry of the T-matrix is
  its inverse; when `End 𝟙 = k` the dimension and the entry of the S-matrix times the identity
  of the unit object are the traces; the dimension of a pre-modular category is a finite sum
  over all classes.
* Formulas (8.48), (8.49) and (8.61) of Etingof–Gelaki–Nikshych–Ostrik, the value of the
  unknot with one kink, the non-vanishing of the dimensions and twists of simple objects, the
  twist on the unit and on duals, and the relations `(S T)^3 = τ⁻ S^2` and `S^4 = dim(C)^2` of
  Theorem 8.16.1 in a modular category.
* The T-matrix and the matrix `TensorCat.twistMatrix` of the sources that put the twists
  themselves on the diagonal are inverse to each other; the classes of simple objects of a
  modular category with the S-matrix and the inverse twists satisfy the four axioms of a modular
  datum, Proposition 8.17.2.
* The centre of the vector spaces graded by a finite group is modular.  Formula (8.47) for it when
  the group is abelian, on the lines given by an element and a character, and Remark 8.13.3 (ii):
  loops closed with the Drinfeld morphism alone divide `s_{XY}` by `θ_X θ_Y`.
* The representations of a finite group whose order is invertible in an algebraically closed
  field, with the trivial twist, are pre-modular of dimension the order of the group, with
  simple objects of dimension other than `1`.
* In a ribbon category with absolutely simple unit the dimension for its twist is the quantum
  dimension `CategoryTheory.RibbonCategory.qdim`.
-/

namespace TensorCat

namespace ModularSanity

universe w v u

open CategoryTheory MonoidalCategory Module Pointed

/-! ### General rules -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The twist scalar depends on the object only up to isomorphism, so the choice of a
representative of a class does not matter. -/
theorem twistScalar_eq_of_iso {X Y : C} (e : X ≅ Y) :
    twistScalar k θ X = twistScalar k θ Y :=
  endScalar_app_eq_of_iso k θ.hom e

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The twist scalar of an object whose identity is zero is the default `0`: there the twist
is every scalar multiple of the identity. -/
theorem twistScalar_eq_zero_of_id_eq_zero {X : C} (hX : 𝟙 X = 0) : twistScalar k θ X = 0 := by
  have h : θ.hom.app X = 0 := by
    have h1 : θ.hom.app X ≫ 𝟙 X = 0 := by rw [hX, Limits.comp_zero]
    exact (Category.comp_id (θ.hom.app X)).symm.trans h1
  rw [twistScalar, h, endScalar_zero]

/-- The dimension depends on the object only up to isomorphism. -/
theorem ribbonScalarDim_eq_of_iso {X Y : C} (e : X ≅ Y) :
    ribbonScalarDim k θ X = ribbonScalarDim k θ Y :=
  congrArg (endScalar k) (ribbonDim_eq_of_iso θ e)

/-- For a twist, dimensions are multiplicative when the endomorphisms of the unit object are
the scalars. -/
theorem ribbonScalarDim_tensor (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hθ : IsTwist θ) (X Y : C) :
    ribbonScalarDim k θ (X ⊗ Y) = ribbonScalarDim k θ X * ribbonScalarDim k θ Y := by
  rw [ribbonScalarDim, ribbonDim_tensor hθ, endScalar_comp hU]
  rfl

/-- The unit object has dimension `1` when its identity is not zero and the twist is the
identity on it. -/
theorem ribbonScalarDim_unit (h1 : 𝟙 (𝟙_ C) ≠ 0) (hθ : θ.hom.app (𝟙_ C) = 𝟙 (𝟙_ C)) :
    ribbonScalarDim k θ (𝟙_ C) = 1 := by
  rw [ribbonScalarDim, ribbonDim_unit θ hθ, endScalar_id k h1]

/-- Proposition 8.10.14: the dimension is the scalar of the loop formed by the coevaluation of
`X`, the twist on `X`, the braiding `c_{X,X^*}` and the evaluation of `X`. -/
theorem ribbonScalarDim_eq_endScalar_loop (X : C) :
    ribbonScalarDim k θ X =
      endScalar k (η_ X (Xᘁ : C) ≫ θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫
        ε_ X (Xᘁ : C)) := by
  rw [ribbonScalarDim, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]

/-- The entry of the S-matrix at the classes of two simple objects is the trace of their
double braiding: the choice of representatives does not matter. -/
theorem sMatrix_mk (X Y : C) [Simple X] [Simple Y] :
    sMatrix k θ (SimpleClass.mk X) (SimpleClass.mk Y) = endScalar k (sPairing θ X Y) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso Y
  exact congrArg (endScalar k) (sPairing_congr θ e e')

/-- The S-matrix is symmetric. -/
theorem sMatrix_symm_apply (a b : SimpleClass C) : sMatrix k θ a b = sMatrix k θ b a :=
  congrArg (endScalar k) (sPairing_symm θ a.out b.out)

/-- In a fusion category the column of the unit class of the S-matrix consists of the
dimensions: `s_{X,𝟙} = d(X)`. -/
theorem sMatrix_unit_right_eq [IsFusion k C] (a : SimpleClass C) :
    sMatrix k θ a (SimpleClass.unit k C) = ribbonScalarDim k θ a.out := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  change endScalar k (sPairing θ a.out (SimpleClass.unit k C).out) =
    endScalar k (ribbonDim θ a.out)
  rw [sPairing_congr θ (Iso.refl a.out) e, sPairing_unit_right]

/-- In a pre-modular category a simple object and its dual have the same dimension. -/
theorem ribbonScalarDim_dual [IsFusion k C] (h : IsPremodular k θ) (a : SimpleClass C) :
    ribbonScalarDim k θ (SimpleClass.dual k a).out = ribbonScalarDim k θ a.out :=
  congrArg (endScalar k) (h.2.ribbonDim_dual_out k a)

/-- In a pre-modular category the S-matrix does not change when both classes are replaced by
their duals: `s_{X^*,Y^*} = s_{X,Y}`. -/
theorem sMatrix_dual_dual [IsFusion k C] (h : IsPremodular k θ) (a b : SimpleClass C) :
    sMatrix k θ (SimpleClass.dual k a) (SimpleClass.dual k b) = sMatrix k θ a b :=
  congrArg (endScalar k) (h.2.sPairing_dual_out k a b)

/-- The matrix of the sources that put a dual on the first index, with the entries
`tr(c_{Y,X^*} ∘ c_{X^*,Y})`, is the S-matrix with its rows permuted by the duality of the
classes of simple objects. -/
theorem endScalar_sPairing_rightDual_out [IsMultifusion k C] (a b : SimpleClass C) :
    endScalar k (sPairing θ ((a.out)ᘁ : C) b.out) = sMatrix k θ (SimpleClass.dual k a) b := by
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k a ((a.out)ᘁ : C)
  exact congrArg (endScalar k) (sPairing_congr θ e.symm (Iso.refl b.out))

/-- Non-degeneracy does not depend on that convention: the matrix with a dual on the first
index is non-degenerate exactly when the S-matrix is. -/
theorem nondegenerate_sPairing_rightDual_iff [IsMultifusion k C] [Finite (SimpleClass C)] :
    (Matrix.of fun a b : SimpleClass C =>
        endScalar k (sPairing θ ((a.out)ᘁ : C) b.out)).Nondegenerate ↔
      (sMatrix k θ).Nondegenerate := by
  classical
  have := Fintype.ofFinite (SimpleClass C)
  let σ : Equiv.Perm (SimpleClass C) := (SimpleClass.dual_involutive k (C := C)).toPerm
  have h : (Matrix.of fun a b : SimpleClass C =>
      endScalar k (sPairing θ ((a.out)ᘁ : C) b.out)) = (sMatrix k θ).submatrix σ id := by
    ext a b
    exact endScalar_sPairing_rightDual_out k θ a b
  rw [h, Matrix.nondegenerate_iff_det_ne_zero, Matrix.nondegenerate_iff_det_ne_zero,
    Matrix.det_permute]
  have hs : ((Equiv.Perm.sign σ : ℤ) : k) ≠ 0 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  exact ⟨fun h0 hd => h0 (by rw [hd, mul_zero]), fun hd => mul_ne_zero hs hd⟩

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The T-matrix is the inverse of the diagonal matrix of the twists. -/
theorem tMatrix_mul_diagonal_twistScalar [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (h : ∀ a : SimpleClass C, twistScalar k θ a.out ≠ 0) :
    tMatrix k θ * Matrix.diagonal (fun a : SimpleClass C => twistScalar k θ a.out) = 1 := by
  rw [tMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext a
  exact inv_mul_cancel₀ (h a)

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] in
/-- The T-matrix is diagonal. -/
theorem tMatrix_apply_of_ne [DecidableEq (SimpleClass C)] {a b : SimpleClass C} (hab : a ≠ b) :
    tMatrix k θ a b = 0 :=
  Matrix.diagonal_apply_ne _ hab

/-- A pre-modular category with finitely many classes is modular exactly when the determinant
of its S-matrix is not zero. -/
theorem isModular_iff_det_ne_zero [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    IsModular k θ ↔ IsPremodular k θ ∧ (sMatrix k θ).det ≠ 0 := by
  rw [← Matrix.nondegenerate_iff_det_ne_zero]
  exact and_congr_right fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨inferInstance, h⟩⟩

/-- The dimension of a pre-modular category is the finite sum of the squares of the
dimensions of the classes of simple objects. -/
theorem premodularDim_eq_sum [Fintype (SimpleClass C)] (h : IsPremodular k θ) :
    premodularDim k θ = ∑ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2 :=
  (if_pos h).trans (finsum_eq_sum_of_fintype _)

/-- When `θ` does not make the category pre-modular the dimension is `0` by default. -/
theorem premodularDim_of_not_isPremodular (h : ¬ IsPremodular k θ) : premodularDim k θ = 0 :=
  if_neg h

/-- Over an algebraically closed field the dimension with respect to a ribbon structure is the
global dimension `TensorCat.globalDim`, the sum of the squared norms of the simple objects: in
a fusion category the squared norm of a simple object, which is defined without a twist, is
the square of its dimension, and when the category is not a fusion category both dimensions
are `0` by default. -/
theorem premodularDim_eq_globalDim [IsAlgClosed k] (h : IsRibbon θ) :
    premodularDim k θ = globalDim k C := by
  by_cases hF : IsFusion k C
  swap
  · rw [premodularDim, if_neg fun h' => hF h'.1, globalDim, dif_neg hF]
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  rw [globalDim_eq_finsum, premodularDim, if_pos ⟨hF, h⟩, premodularDimAux]
  refine finsum_congr fun a => ?_
  let _ : ExactPairing ((a.out)ᘁ : C) a.out := twistedPairing θ a.out
  have hL : Pivotal.leftTrace a.out ((a.out)ᘁ : C) (𝟙 a.out) =
      ribbonScalarDim k θ a.out • 𝟙 (𝟙_ C) :=
    (h.leftTrace_id a.out).trans (endScalar_smul_id_eq hu _).symm
  have hR : Pivotal.rightTrace a.out ((a.out)ᘁ : C) (𝟙 a.out) =
      ribbonScalarDim k θ a.out • 𝟙 (𝟙_ C) :=
    (ribbonTrace_eq_rightTrace θ (𝟙 a.out)).symm.trans (endScalar_smul_id_eq hu _).symm
  rw [squaredNorm_eq_mul_of_exactPairing k a.out ((a.out)ᘁ : C) hL hR, sq]

end General

/-! ### Vector spaces -/

section Vec

variable (k : Type u) [Field k]

/-- Finite-dimensional vector spaces with the trivial twist form a pre-modular category. -/
theorem isPremodular_vec : IsPremodular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) :=
  ⟨fgModuleCat_isFusion, isRibbon_refl_of_symmetric⟩

/-- The only entry of the S-matrix of vector spaces is `1`. -/
theorem sMatrix_vec (a b : SimpleClass (FGModuleCat.{u} k)) :
    sMatrix k (Iso.refl (𝟭 (FGModuleCat.{u} k))) a b = 1 := by
  rw [sMatrix, fgModuleCat_endScalar_sPairing_refl, fgModuleCat_finrank_simpleClass_out,
    fgModuleCat_finrank_simpleClass_out]
  simp

/-- Finite-dimensional vector spaces with the trivial twist form a modular category. -/
theorem isModular_vec : IsModular k (Iso.refl (𝟭 (FGModuleCat.{u} k))) := by
  classical
  let _ := fgModuleCatSimpleClassUnique k
  refine ⟨isPremodular_vec k, inferInstance, ?_⟩
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_unique, sMatrix_vec]
  exact one_ne_zero

/-- The twist scalar of a non-zero vector space for the trivial twist is `1`. -/
theorem twistScalar_vec (V : FGModuleCat.{u} k) (hV : 𝟙 V ≠ 0) :
    twistScalar k (Iso.refl (𝟭 (FGModuleCat.{u} k))) V = 1 :=
  endScalar_id k hV

/-- The dimension of a vector space for the trivial twist is its dimension. -/
theorem ribbonScalarDim_vec (V : FGModuleCat.{u} k) :
    ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) V = (finrank k V : k) :=
  fgModuleCat_endScalar_ribbonDim_refl k V

/-- The dimension of the category of vector spaces is `1`. -/
theorem premodularDim_vec : premodularDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  let _ := fgModuleCatSimpleClassUnique k
  rw [premodularDim, if_pos (isPremodular_vec k), premodularDimAux, finsum_unique,
    ribbonScalarDim_vec, fgModuleCat_finrank_simpleClass_out]
  simp

/-- The T-matrix of vector spaces is the identity matrix. -/
theorem tMatrix_vec [DecidableEq (SimpleClass (FGModuleCat.{u} k))] :
    tMatrix k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  rw [tMatrix, ← Matrix.diagonal_one]
  congr 1
  funext a
  rw [twistScalar_vec k a.out (id_nonzero a.out), inv_one]

/-- Multiplication by `2` on rational vector spaces is not a ribbon structure, so it does not
make vector spaces a pre-modular category. -/
theorem not_isPremodular_vec_smulAut :
    ¬ IsPremodular ℚ (smulAut ℚ (FGModuleCat.{0} ℚ) (Units.mk0 2 two_ne_zero)) := by
  rintro ⟨-, h, -⟩
  refine not_isTwist_smulAut (fgModuleCat_id_tensorUnit_ne_zero ℚ) (fun h2 => ?_) h
  have h3 := congrArg Units.val h2
  norm_num at h3

/-- Finite-dimensional complex vector spaces with the trivial twist, as a category over the real
numbers, are not pre-modular: the category is multifusion and the twist is a ribbon structure,
but the endomorphisms of the unit object are `ℂ`, so the category is not fusion over `ℝ`. -/
theorem not_isPremodular_real_complex :
    ¬ IsPremodular ℝ (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) :=
  fun h => not_surjective_algebraMap_real_complex
    ((fgModuleCat_unit_end_bijective_iff ℝ ℂ).1 h.1.unit_end).2

end Vec

/-! ### Representations of the group with two elements -/

section Rep

/-- The rational representations of the group with two elements, with the trivial twist, form
a pre-modular category. -/
theorem isPremodular_rep : IsPremodular ℚ (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) :=
  ⟨fdRep_intUnits_isFusion ℚ two_ne_zero, isRibbon_refl_of_symmetric⟩

/-- The rational representations of the group with two elements, with the trivial twist, do
not form a modular category: the category is symmetric, so its S-matrix has rank one. -/
theorem not_isModular_rep : ¬ IsModular ℚ (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) := by
  rintro ⟨-, _, h⟩
  exact fdRep_intUnits_not_nondegenerate_sPairing_refl ℚ two_ne_zero h

end Rep

/-! ### Graded vector spaces with the braiding of an abelian 3-cocycle -/

section VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- Graded vector spaces of a finite abelian group, with the associator and the braiding of an
abelian 3-cocycle `(ω, c)` and the twist `θ_g = c g g`, form a pre-modular category. -/
theorem isPremodular_vecG [Finite G] : IsPremodular k (VecG.twist ζ) :=
  ⟨inferInstance, VecG.isRibbon_twist ζ⟩

/-- The twist of the simple object `δ_g` is `c g g`. -/
theorem twistScalar_vecG (g : G) :
    twistScalar k (VecG.twist ζ) (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) =
      ζ.1.2 g g :=
  VecG.endScalar_twist_single ζ g

/-- The dimension of a graded vector space is the number of its basis vectors. -/
theorem ribbonScalarDim_vecG (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    ribbonScalarDim k (VecG.twist ζ) X = (Fintype.card X.ι : k) := by
  rw [ribbonScalarDim, VecG.ribbonDim_twist]
  exact endScalar_smul_id k (VecG.id_unit_ne_zero _) _

/-- The entry of the S-matrix at the classes of `δ_g` and `δ_h` is the double braiding scalar
`c g h * c h g`. -/
theorem sMatrix_vecG (g h : G) :
    sMatrix k (VecG.twist ζ) (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g)
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) h) = ζ.1.2 g h * ζ.1.2 h g :=
  VecG.endScalar_sPairing_twist_out ζ g h

/-- The entry of the T-matrix at the class of `δ_g` is `(c g g)⁻¹`. -/
theorem tMatrix_vecG [DecidableEq (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ)))]
    (g : G) :
    tMatrix k (VecG.twist ζ) (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g)
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g) =
      (((ζ.1.2 g g)⁻¹ : kˣ) : k) := by
  rw [tMatrix, Matrix.diagonal_apply_eq, Units.val_inv_eq_inv_val]
  exact congrArg (·⁻¹) (VecG.endScalar_twist_out ζ g)

/-- Graded vector spaces of an infinite abelian group are not pre-modular: there are
infinitely many classes of simple objects. -/
theorem not_isPremodular_vecG_of_infinite [Infinite G] : ¬ IsPremodular k (VecG.twist ζ) := by
  rintro ⟨h, -⟩
  have : Finite (SimpleClass (VecG k (mulAbelianCocycles₃.toCocycle ζ))) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  have : Finite G :=
    Finite.of_equiv _ (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ)).symm
  exact not_finite G

/-- The dimension of the category is the order of the group; for an infinite group, where the
category is not pre-modular, both sides are `0`. -/
theorem premodularDim_vecG : premodularDim k (VecG.twist ζ) = (Nat.card G : k) := by
  rcases finite_or_infinite G with hG | hG
  · rw [premodularDim, if_pos (isPremodular_vecG ζ), premodularDimAux,
      ← finsum_comp_equiv (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ))]
    have h : ∀ g : G, ribbonScalarDim k (VecG.twist ζ)
        (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g).out = 1 :=
      VecG.endScalar_ribbonDim_twist_out ζ
    simp only [h, one_pow]
    have := Fintype.ofFinite G
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
      nsmul_eq_mul, mul_one]
  · rw [premodularDim, if_neg (not_isPremodular_vecG_of_infinite ζ),
      Nat.card_eq_zero_of_infinite, Nat.cast_zero]

/-- Graded vector spaces of a finite abelian group with the braiding of an abelian 3-cocycle
form a modular category exactly when no element of the group other than `1` has trivial
double braiding scalar `c g h * c h g` with every element `h`. -/
theorem isModular_vecG_iff [Finite G] :
    IsModular k (VecG.twist ζ) ↔ ∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  rw [← VecG.nondegenerate_endScalar_sPairing_twist_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨isPremodular_vecG ζ, inferInstance, h⟩⟩

/-- With the trivial associator and braiding, graded vector spaces of a finite abelian group
with more than one element are not modular. -/
theorem not_isModular_vecG_one [Finite G] [Nontrivial G] :
    ¬ IsModular k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) := by
  rw [isModular_vecG_iff]
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h g fun _ => one_mul 1)

/-- Graded vector spaces of the cyclic group of order `n` with the cyclic abelian 3-cocycle
of `ξ`, whose braiding is `c(a, b) = ξ ^ (a b)`, are modular exactly when `ξ ^ 2` has
order `n`. -/
theorem isModular_vecG_cyclic_iff {n : ℕ} [NeZero n] (ξ : kˣ) (h₁ : ξ ^ (2 * n) = 1)
    (h₂ : ξ ^ (n * n) = 1) :
    IsModular k (VecG.twist (mulAbelianCocycles₃.cyclic ξ h₁ h₂)) ↔ orderOf (ξ ^ 2) = n :=
  (isModular_vecG_iff _).trans (cyclicBraid_radical_trivial_iff ξ h₁)

/-- The abelian 3-cocycle of super vector spaces over `k`: the cyclic abelian 3-cocycle of
`-1` on the group with two elements, with braiding `c(a, b) = (-1) ^ (a b)`. -/
def superCocycle (k : Type u) [Field k] : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ :=
  mulAbelianCocycles₃.cyclic (-1) (by rw [pow_mul, neg_one_sq, one_pow])
    (by rw [pow_mul, neg_one_sq, one_pow])

/-- Super vector spaces, the graded vector spaces of the group with two elements with the
braiding `c(1, 1) = -1`, are pre-modular and not modular. -/
theorem not_isModular_superVec : ¬ IsModular k (VecG.twist (superCocycle k)) := by
  rw [superCocycle, isModular_vecG_cyclic_iff, neg_one_sq, orderOf_one]
  exact Nat.succ_succ_ne_one 0 ∘ Eq.symm

/-- Another ribbon structure on graded vector spaces of a finite abelian group: the twist
`θ_g = c g g * χ g`, for a character `χ` of the group with values of square `1`.  With it they
again form a pre-modular category. -/
theorem isPremodular_vecG_charAut [Finite G] (χ : G →* kˣ) (hχ : ∀ g, χ g ^ 2 = 1) :
    IsPremodular k (VecG.twist ζ ≪≫ VecG.charAut _ χ) :=
  ⟨inferInstance, VecG.isRibbon_twist_trans_charAut ζ χ hχ⟩

/-- When a value of the character does not square to `1`, the same automorphism is a twist whose
dimensions differ on an object and its dual: it is no ribbon structure, and the category with it
is not pre-modular. -/
theorem not_isPremodular_vecG_charAut_of_sq_ne_one (χ : G →* kˣ) {g : G} (hg : χ g ^ 2 ≠ 1) :
    ¬ IsPremodular k (VecG.twist ζ ≪≫ VecG.charAut _ χ) := fun h => hg (by
  have h1 : ribbonScalarDim k (VecG.twist ζ ≪≫ VecG.charAut _ χ)
      (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g⁻¹) =
      ribbonScalarDim k (VecG.twist ζ ≪≫ VecG.charAut _ χ)
        (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) :=
    congrArg (endScalar k)
      (ribbonDim_rightDual h.2 (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g))
  simp only [ribbonScalarDim, VecG.endScalar_ribbonDim_twist_trans_charAut_single] at h1
  have h2 : χ g⁻¹ = χ g := Units.ext h1
  rwa [map_inv, inv_eq_iff_mul_eq_one, ← sq] at h2)

/-- The twist of the simple object `δ_g` for this ribbon structure is `c g g * χ g`. -/
theorem twistScalar_vecG_charAut (χ : G →* kˣ) (g : G) :
    twistScalar k (VecG.twist ζ ≪≫ VecG.charAut _ χ)
      (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) = ζ.1.2 g g * χ g :=
  VecG.endScalar_twist_trans_charAut_single ζ χ g

/-- For the ribbon structure `θ_g = c g g * χ g` the dimension of the simple object `δ_g` is
`χ g`: it is `-1` when `χ g = -1`. -/
theorem ribbonScalarDim_vecG_charAut (χ : G →* kˣ) (g : G) :
    ribbonScalarDim k (VecG.twist ζ ≪≫ VecG.charAut _ χ)
      (VecG.single k (mulAbelianCocycles₃.toCocycle ζ) g) = χ g :=
  VecG.endScalar_ribbonDim_twist_trans_charAut_single ζ χ g

/-- With the ribbon structure `θ_g = c g g * χ g` the dimension of the category is still the
order of the group: the dimensions `χ g` of the simple objects enter by their squares. -/
theorem premodularDim_vecG_charAut [Finite G] (χ : G →* kˣ) (hχ : ∀ g, χ g ^ 2 = 1) :
    premodularDim k (VecG.twist ζ ≪≫ VecG.charAut _ χ) = (Nat.card G : k) := by
  rw [premodularDim, if_pos (isPremodular_vecG_charAut ζ χ hχ), premodularDimAux,
    ← finsum_comp_equiv (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ))]
  have h : ∀ g : G, ribbonScalarDim k (VecG.twist ζ ≪≫ VecG.charAut _ χ)
      (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g).out ^ 2 = 1 := fun g => by
    rw [ribbonScalarDim, VecG.endScalar_ribbonDim_twist_trans_charAut_out,
      ← Units.val_pow_eq_pow_val, hχ, Units.val_one]
  have := Fintype.ofFinite G
  simp only [h]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one]

end VecG

/-! ### The semion category -/

section Semion

open groupCohomology

/-- The abelian 3-cocycle of the semion category: the cyclic abelian 3-cocycle of `i` on the
group with two elements, with braiding `c(a, b) = i ^ (a b)`. -/
noncomputable def semionCocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  mulAbelianCocycles₃.cyclic (Units.mk0 Complex.I Complex.I_ne_zero)
    (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_mul, Complex.I_sq,
      neg_one_sq, Units.val_one]))
    (Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_mul, Complex.I_sq,
      neg_one_sq, Units.val_one]))

/-- The associator of the semion category is not trivial: `ω(1, 1, 1) = -1`. -/
theorem semionCocycle_assoc :
    semionCocycle.1.1 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) =
      -1 := by
  refine Units.ext ?_
  change ((Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * (1 * ((1 + 1) / 2))) : ℂˣ) : ℂ) = _
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
  norm_num

/-- The semion category, the graded vector spaces of the group with two elements over `ℂ`
with the associator and the braiding of the cyclic abelian 3-cocycle of `i`, is modular. -/
theorem isModular_semion : IsModular ℂ (VecG.twist semionCocycle) := by
  rw [semionCocycle, isModular_vecG_cyclic_iff]
  have h : Units.mk0 Complex.I Complex.I_ne_zero ^ 2 = -1 := Units.ext (by simp)
  rw [h]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine orderOf_eq_prime neg_one_sq fun h1 => ?_
  have h2 := congrArg Units.val h1
  norm_num at h2

/-- The twist of the non-trivial simple object of the semion category is `i`. -/
theorem twistScalar_semion :
    twistScalar ℂ (VecG.twist semionCocycle)
      (VecG.single ℂ (mulAbelianCocycles₃.toCocycle semionCocycle) (Multiplicative.ofAdd 1)) =
      Complex.I := by
  rw [twistScalar_vecG]
  change ((Units.mk0 Complex.I Complex.I_ne_zero ^ (1 * 1) : ℂˣ) : ℂ) = _
  rw [mul_one, pow_one, Units.val_mk0]

/-- The S-matrix of the semion category has the entries `1, 1, 1, -1`. -/
theorem sMatrix_semion (a b : Multiplicative (ZMod 2)) :
    sMatrix ℂ (VecG.twist semionCocycle)
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle semionCocycle) a)
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle semionCocycle) b) =
      (-1) ^ (a.toAdd.val * b.toAdd.val) := by
  rw [sMatrix_vecG, ← Units.val_mul]
  change ((cyclicBraid (Units.mk0 Complex.I Complex.I_ne_zero) a b *
    cyclicBraid (Units.mk0 Complex.I Complex.I_ne_zero) b a : ℂˣ) : ℂ) = _
  rw [cyclicBraid_mul_cyclicBraid, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.val_mk0, Complex.I_sq]

/-- The entry of the T-matrix of the semion category at the non-trivial class is `-i`, the
inverse of the twist. -/
theorem tMatrix_semion
    [DecidableEq (SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle semionCocycle)))] :
    tMatrix ℂ (VecG.twist semionCocycle)
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle semionCocycle)
        (Multiplicative.ofAdd 1))
      (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle semionCocycle)
        (Multiplicative.ofAdd 1)) = -Complex.I := by
  rw [tMatrix_vecG, Units.val_inv_eq_inv_val]
  change ((Units.mk0 Complex.I Complex.I_ne_zero ^ (1 * 1) : ℂˣ) : ℂ)⁻¹ = _
  rw [mul_one, pow_one, Units.val_mk0, Complex.inv_I]

/-- The dimension of the semion category is `2`. -/
theorem premodularDim_semion : premodularDim ℂ (VecG.twist semionCocycle) = 2 := by
  rw [premodularDim_vecG, Nat.card_eq_fintype_card]
  rfl

end Semion

/-! ### The pointed category of `ℤ/3` over `ℤ/7` -/

section PointedThree

attribute [local instance] fact_prime_seven

/-- The twists of the three simple objects are `1`, `2`, `2`. -/
theorem twistScalar_twistThree (x : ZMod 3) :
    twistScalar (ZMod 7) twistThree (⟨x⟩ : Pointed bicharThree) = 2 ^ (x.val ^ 2) :=
  endScalar_twistThree_hom_app x

/-- With respect to the twist of the quadratic form every simple object has dimension `1`. -/
theorem ribbonScalarDim_twistThree (x : ZMod 3) :
    ribbonScalarDim (ZMod 7) twistThree (⟨x⟩ : Pointed bicharThree) = 1 :=
  endScalar_ribbonDim_twistThree x

/-- With respect to the twist multiplied by the character `2 ^ x` the simple objects have the
dimensions `1`, `2`, `4`. -/
theorem ribbonScalarDim_charTwistThree (x : ZMod 3) :
    ribbonScalarDim (ZMod 7) charTwistThree (⟨x⟩ : Pointed bicharThree) = 2 ^ x.val :=
  endScalar_ribbonDim_charTwistThree x

/-- The S-matrix is `(4 ^ (x y))`: the entry at `x`, `y` is the double braiding
`b(x, y) b(y, x)`. -/
theorem sMatrix_twistThree (x y : ZMod 3) :
    sMatrix (ZMod 7) twistThree (SimpleClass.mk (⟨x⟩ : Pointed bicharThree))
      (SimpleClass.mk (⟨y⟩ : Pointed bicharThree)) = 4 ^ (x.val * y.val) := by
  rw [sMatrix, out_mk, out_mk]
  exact endScalar_sPairing_twistThree x y

/-- The diagonal entries of the T-matrix are the inverses `1`, `4`, `4` of the twists. -/
theorem tMatrix_twistThree (x : ZMod 3) :
    tMatrix (ZMod 7) twistThree (SimpleClass.mk (⟨x⟩ : Pointed bicharThree))
      (SimpleClass.mk (⟨x⟩ : Pointed bicharThree)) = 4 ^ (x.val ^ 2) := by
  rw [tMatrix, Matrix.diagonal_apply_eq, out_mk, twistScalar_twistThree]
  refine inv_eq_of_mul_eq_one_left ?_
  revert x
  decide

/-- The S-matrix of the pointed category of `ℤ/3` is non-degenerate. -/
theorem nondegenerate_sMatrix_twistThree : (sMatrix (ZMod 7) twistThree).Nondegenerate := by
  have h : sMatrix (ZMod 7) twistThree =
      (Matrix.of fun x y : ZMod 3 => (4 : ZMod 7) ^ (x.val * y.val)).submatrix
        simpleClassEquiv simpleClassEquiv := by
    funext a c
    have ha : a = SimpleClass.mk (⟨simpleClassEquiv a⟩ : Pointed bicharThree) :=
      (simpleClassEquiv.symm_apply_apply a).symm
    have hc : c = SimpleClass.mk (⟨simpleClassEquiv c⟩ : Pointed bicharThree) :=
      (simpleClassEquiv.symm_apply_apply c).symm
    conv_lhs => rw [ha, hc]
    exact sMatrix_twistThree (simpleClassEquiv a) (simpleClassEquiv c)
  rw [h, Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_submatrix_equiv_self]
  decide

/-- The twist `twistThree` is a ribbon structure, but the category of the simple objects
alone, which has no direct sums, is not a fusion category: so it is not pre-modular. -/
theorem not_isPremodular_twistThree :
    IsRibbon twistThree ∧ ¬ IsFusion (ZMod 7) (Pointed bicharThree) ∧
      ¬ IsPremodular (ZMod 7) twistThree := by
  have hF : ¬ IsFusion (ZMod 7) (Pointed bicharThree) := fun h => by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := ZMod 7) (C := Pointed bicharThree)
    exact not_hasBinaryProduct (⟨0⟩ : Pointed bicharThree) inferInstance
  exact ⟨Pointed.isRibbon_quadraticTwist bicharThree, hF, fun h => hF h.1⟩

/-- Its S-matrix is non-degenerate, but the category is not modular, as it is not pre-modular. -/
theorem not_isModular_twistThree : ¬ IsModular (ZMod 7) twistThree :=
  fun h => not_isPremodular_twistThree.2.2 h.1

/-- The squares of the dimensions of the three simple objects of the pointed category of
`ℤ/3` add up to `3`, but the category is not pre-modular, so its dimension is the default
`0`. -/
theorem premodularDim_twistThree :
    ∑ x : ZMod 3, ribbonScalarDim (ZMod 7) twistThree (⟨x⟩ : Pointed bicharThree) ^ 2 = 3 ∧
      premodularDim (ZMod 7) twistThree = 0 := by
  refine ⟨?_, if_neg not_isPremodular_twistThree.2.2⟩
  simp only [ribbonScalarDim_twistThree]
  decide

/-- In the pointed category of `ℤ/2` with the twist by the sign the simple objects have the
dimensions `1` and `-1`. -/
theorem ribbonScalarDim_signTwistTwo (x : ZMod 2) :
    ribbonScalarDim (ZMod 7) signTwistTwo (⟨x⟩ : Pointed bicharTwo) = (-1) ^ x.val :=
  endScalar_ribbonDim_signTwistTwo x

end PointedThree

/-! ### The source's notions back -/

section SourceBack

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The source's scalar back: on an object `X` with `End X = k`, as a simple object of a fusion
category over an algebraically closed field, the twist is `twistScalar k θ X` times the
identity. -/
theorem twistScalar_smul_id_of_bijective {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) :
    twistScalar k θ X • 𝟙 X = θ.hom.app X :=
  twistScalar_smul_id k θ hX

/-- The source's `θ_X ∈ k^×`: on an object with `End X = k` the scalar of the twist is not
zero. -/
theorem twistScalar_ne_zero_of_bijective {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) : twistScalar k θ X ≠ 0 :=
  twistScalar_ne_zero k θ hX

/-- The scalar is determined by the twist: if `θ_X = a • 𝟙 X` on a non-zero object `X`, then
`twistScalar k θ X = a`. -/
theorem twistScalar_eq_of_smul_id_eq {X : C} (hX : 𝟙 X ≠ 0) {a : k}
    (h : a • 𝟙 X = θ.hom.app X) : twistScalar k θ X = a := by
  rw [twistScalar, ← h]
  exact endScalar_smul_id k hX a

/-- The source's scalar back, without a hypothesis on the whole endomorphism ring: if the twist
of a non-zero object `X` is a scalar multiple of the identity, it is `twistScalar k θ X` times
the identity. -/
theorem twistScalar_smul_id_of_exists {X : C} (hX : 𝟙 X ≠ 0)
    (h : ∃ a : k, a • 𝟙 X = θ.hom.app X) : twistScalar k θ X • 𝟙 X = θ.hom.app X := by
  obtain ⟨a, ha⟩ := h
  rw [twistScalar_eq_of_smul_id_eq k θ hX ha]
  exact ha

/-- The source's entry of the T-matrix back: on a class whose chosen simple object has
`End = k`, the diagonal entry is the inverse of the scalar of the twist, `T_{XX} θ_X = 1`. -/
theorem tMatrix_apply_self_mul_twistScalar [DecidableEq (SimpleClass C)] (a : SimpleClass C)
    (ha : Function.Bijective (algebraMap k (End a.out))) :
    tMatrix k θ a a * twistScalar k θ a.out = 1 := by
  rw [tMatrix, Matrix.diagonal_apply_eq]
  exact inv_mul_cancel₀ (twistScalar_ne_zero k θ ha)

variable [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The source's sum back: a pre-modular category has finitely many classes of simple
objects, and its dimension is the sum, over a finite set containing all of them, of the squares
of the dimensions of the simple objects, one for each class. -/
theorem premodularDim_eq_sum_of_isPremodular (h : IsPremodular k θ) :
    ∃ s : Finset (SimpleClass C), (∀ a, a ∈ s) ∧
      premodularDim k θ = ∑ a ∈ s, ribbonScalarDim k θ a.out ^ 2 := by
  have := h.1
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  exact ⟨Finset.univ, Finset.mem_univ, by
    rw [premodularDim, if_pos h, premodularDimAux, finsum_eq_sum_of_fintype]⟩

/-- The source's dimension back: when `End 𝟙 = k`, the trace of the identity of `X` is
`ribbonScalarDim k θ X` times the identity of the unit object. -/
theorem ribbonScalarDim_smul_id_unit (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (X : C) : ribbonScalarDim k θ X • 𝟙 (𝟙_ C) = ribbonDim θ X :=
  endScalar_smul_id_eq hU _

/-- The source's entry back: when `End 𝟙 = k`, the trace of the double braiding of the chosen
simple objects is the entry of the S-matrix times the identity of the unit object. -/
theorem sMatrix_smul_id_unit (hU : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (a b : SimpleClass C) : sMatrix k θ a b • 𝟙 (𝟙_ C) = sPairing θ a.out b.out :=
  endScalar_smul_id_eq hU _

end SourceBack

/-! ### Properties of the twist, the dimensions and the S-matrix -/

section Listed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- Formula (8.48) of Etingof–Gelaki–Nikshych–Ostrik, without inverses: for a twist on a braided
fusion category, `θ_X θ_Y s_{XY} = ∑_Z N_{XY}^Z θ_Z dim Z`. -/
theorem twistScalar_mul_twistScalar_mul_sMatrix_eq_sum [Fintype (SimpleClass C)]
    (h : IsTwist θ) (x y : SimpleClass C) :
    twistScalar k θ x.out * twistScalar k θ y.out * sMatrix k θ x y =
      ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
        (twistScalar k θ z.out * ribbonScalarDim k θ z.out) :=
  h.twistScalar_mul_twistScalar_mul_sMatrix k x y

/-- Remark 8.13.3 (ii): closing the loops with the Drinfeld morphism `u` in place of `ψ`, that is
with `u_X ⊗ u_Y = u_{X ⊗ Y} ∘ c_{Y,X} ∘ c_{X,Y}`, divides the entry `s_{XY}` by `θ_X θ_Y`. -/
theorem twistScalar_mul_twistScalar_mul_drinfeldTrace (h : IsTwist θ) (x y : SimpleClass C) :
    twistScalar k θ x.out * twistScalar k θ y.out *
        endScalar k (quantumTraceB ((β_ x.out y.out).hom ≫ (β_ y.out x.out).hom ≫
          (β_ x.out y.out).hom ≫ (β_ y.out x.out).hom ≫ drinfeldMorphism (x.out ⊗ y.out))) =
      sMatrix k θ x y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hs : θ.hom.app (x.out ⊗ y.out) = (twistScalar k θ x.out * twistScalar k θ y.out) •
      ((β_ x.out y.out).hom ≫ (β_ y.out x.out).hom) := by
    have hx : θ.hom.app x.out = twistScalar k θ x.out • 𝟙 x.out :=
      (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k x.out)).symm
    have hy : θ.hom.app y.out = twistScalar k θ y.out • 𝟙 y.out :=
      (twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k y.out)).symm
    have hxy : (θ.hom.app x.out ⊗ₘ θ.hom.app y.out : x.out ⊗ y.out ⟶ x.out ⊗ y.out) =
        (twistScalar k θ x.out * twistScalar k θ y.out) • 𝟙 (x.out ⊗ y.out) := by
      rw [hx, hy]
      simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm (twistScalar k θ y.out)]
    exact (h x.out y.out).trans (by rw [hxy]; simp)
  rw [sMatrix, sPairing, ribbonTrace, hs]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, quantumTrace_smul]
  rw [endScalar_smul hu]

/-- Formula (8.49): the rows of the S-matrix are characters of the fusion rules,
`s_{XY} s_{XZ} = dim(X) ∑_W N_{YZ}^W s_{XW}`. -/
theorem sMatrix_mul_sMatrix_eq_sum [Fintype (SimpleClass C)] (h : IsTwist θ)
    (x y z : SimpleClass C) :
    sMatrix k θ x y * sMatrix k θ x z =
      ribbonScalarDim k θ x.out *
        ∑ w : SimpleClass C, (fusionCoeff k y.out z.out w.out : k) * sMatrix k θ x w :=
  sMatrix_mul_sMatrix k θ h x y z

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The source's `θ_X` for `X ∈ O(C)`: in a fusion category over an algebraically closed field
the twist of the chosen simple object of every class is its scalar times the identity. -/
theorem twistScalar_smul_id_out (a : SimpleClass C) :
    twistScalar k θ a.out • 𝟙 a.out = θ.hom.app a.out :=
  twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out)

/-- The dimension of a simple object of a braided fusion category is not zero. -/
theorem ribbonScalarDim_ne_zero_of_simple (X : C) [Simple X] : ribbonScalarDim k θ X ≠ 0 :=
  ribbonScalarDim_ne_zero k θ X

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The twist of a simple object of a fusion category is not zero. -/
theorem twistScalar_out_ne_zero_of_isFusion (a : SimpleClass C) : twistScalar k θ a.out ≠ 0 :=
  twistScalar_out_ne_zero k θ a

omit [IsAlgClosed k] [RightRigidCategory C] in
/-- The twist is the identity on the unit object: `θ_𝟙 = 1`. -/
theorem twistScalar_unit_out_eq_one (h : IsTwist θ) :
    twistScalar k θ (SimpleClass.unit k C).out = 1 :=
  h.twistScalar_unit_out k

/-- A ribbon structure has the same twist on a simple object and on its dual. -/
theorem twistScalar_dual_out_eq (h : IsRibbon θ) (a : SimpleClass C) :
    twistScalar k θ (SimpleClass.dual k a).out = twistScalar k θ a.out :=
  h.twistScalar_dual_out k a

/-- The unknot with one kink: for a simple object `X` of a braided fusion category, the trace
of the twist `θ_X` is `θ_X dim(X)`. -/
theorem endScalar_ribbonTrace_twist (a : SimpleClass C) :
    endScalar k (ribbonTrace θ (θ.hom.app a.out)) =
      twistScalar k θ a.out * ribbonScalarDim k θ a.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hb := IsLocallyFinite.bijective_algebraMap_end k a.out
  conv_lhs => rw [← twistScalar_smul_id k θ hb]
  rw [ribbonTrace_smul, endScalar_smul hu]
  rfl

/-- Exercise 8.10.15, formula (8.42): for the chosen simple object `X` of a class of a
pre-modular category `θ_X⁻¹ dim(X) = Tr(c_{X,X}⁻¹)`. -/
theorem inv_twistScalar_mul_ribbonScalarDim_eq_trace_braiding_inv (h : IsRibbon θ)
    (a : SimpleClass C) :
    (twistScalar k θ a.out)⁻¹ * ribbonScalarDim k θ a.out =
      endScalar k (ribbonTrace θ (β_ a.out a.out).inv) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  have hb := IsLocallyFinite.bijective_algebraMap_end k a.out
  have hinv : θ.inv.app a.out = (twistScalar k θ a.out)⁻¹ • 𝟙 a.out := by
    have hid := θ.hom_inv_id_app a.out
    simp only [Functor.id_obj] at hid
    rw [← twistScalar_smul_id k θ hb, Linear.smul_comp, Category.id_comp] at hid
    rw [← hid, smul_smul, inv_mul_cancel₀ (twistScalar_ne_zero k θ hb), one_smul]
  rw [h.ribbonTrace_braiding_inv_self, hinv, ribbonTrace_smul, endScalar_smul hu]
  rfl

end Listed

/-! ### The relations of the modular group -/

section Relations

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)

/-- Theorem 8.16.1, first relation: in a modular category `(S T)^3 = τ⁻ S^2`, with `τ⁻` the sum
of `θ_X⁻¹ dim(X)^2`. -/
theorem sMatrix_mul_tMatrix_pow_three_of_isModular (h : IsModular k θ) :
    (sMatrix k θ * tMatrix k θ) ^ 3 =
      (∑ a : SimpleClass C, (twistScalar k θ a.out)⁻¹ * ribbonScalarDim k θ a.out ^ 2) •
        sMatrix k θ ^ 2 := by
  rw [h.sMatrix_mul_tMatrix_pow_three k, IsPremodular.gaussSum_eq_sum k h.1]
  simp

/-- Theorem 8.16.1, second relation: in a modular category `S^4 = dim(C)^2`. -/
theorem sMatrix_pow_four_of_isModular (h : IsModular k θ) :
    sMatrix k θ ^ 4 = premodularDim k θ ^ 2 •
      (1 : Matrix (SimpleClass C) (SimpleClass C) k) :=
  h.sMatrix_pow_four k

/-- Corollary 8.15.5, formula (8.61): in a modular category
`∑_X θ_X⁻¹ dim(X) s_{XY} = dim(Y) θ_Y τ⁻`, with `τ⁻` the sum of `θ_X⁻¹ dim(X)^2`. -/
theorem sum_inv_twistScalar_mul_ribbonScalarDim_mul_sMatrix (h : IsModular k θ)
    (y : SimpleClass C) :
    ∑ x : SimpleClass C, (twistScalar k θ x.out)⁻¹ * ribbonScalarDim k θ x.out * sMatrix k θ x y =
      ribbonScalarDim k θ y.out * twistScalar k θ y.out *
        ∑ x : SimpleClass C, (twistScalar k θ x.out)⁻¹ * ribbonScalarDim k θ x.out ^ 2 := by
  have := h.1.1
  have hr := h.1.2
  exact ModularData.sum_inv_theta_dim_S (N := fun x y z : SimpleClass C =>
      fusionCoeff k x.out y.out z.out) (dual := SimpleClass.dual k) (one := SimpleClass.unit k C)
    (d := fun x => ribbonScalarDim k θ x.out) (θ := fun x => twistScalar k θ x.out)
    (h.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_unit k)
    (SimpleClass.fusionCoeff_dual_frobenius k) (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k θ hr.1) (sMatrix_symm k θ) (sMatrix_unit_right k θ)
    (hr.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k θ x.out)
    (hr.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k θ hr.1)
    (hr.1.twistScalar_mul_twistScalar_mul_sMatrix k) (hr.twistScalar_dual_out k)
    (hr.1.twistScalar_unit_out k) (twistScalar_out_ne_zero k θ) y

end Relations

/-! ### The T-matrix with the twists themselves -/

section TwistMatrix

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)

/-- The T-matrix of EGNO and the T-matrix `TensorCat.twistMatrix` of the twists are the same
notion in two conventions: the entries of the one are the inverses of the entries of the
other. -/
theorem tMatrix_eq_map_inv_twistMatrix : tMatrix k θ = (twistMatrix k θ).map fun x => x⁻¹ := by
  rw [tMatrix, twistMatrix, Matrix.diagonal_map _root_.inv_zero]

/-- In a fusion category over an algebraically closed field the two T-matrices are inverse to
each other. -/
theorem tMatrix_mul_twistMatrix_eq_one [IsAlgClosed k] [MonoidalCategory C] [RightRigidCategory C]
    [IsFusion k C] [Fintype (SimpleClass C)] :
    tMatrix k θ * twistMatrix k θ = 1 ∧ twistMatrix k θ * tMatrix k θ = 1 :=
  ⟨ModularData.diagonal_inv_mul_diagonal (twistScalar_out_ne_zero k θ),
    ModularData.diagonal_mul_diagonal_inv (twistScalar_out_ne_zero k θ)⟩

end TwistMatrix

/-! ### The modular datum of a modular category -/

section Datum

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)

omit [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] in
/-- Proposition 8.17.2, first and third axiom: the S-matrix of a modular category is symmetric,
its row of the unit class has no zero and starts with `1`, and it is the same at a class and at
its dual. -/
theorem modularDatum_sMatrix (h : IsModular k θ) :
    (sMatrix k θ).IsSymm ∧ (∀ x, sMatrix k θ (SimpleClass.unit k C) x ≠ 0) ∧
      sMatrix k θ (SimpleClass.unit k C) (SimpleClass.unit k C) = 1 ∧
      ∀ x, sMatrix k θ (SimpleClass.unit k C) (SimpleClass.dual k x) =
        sMatrix k θ (SimpleClass.unit k C) x := by
  refine ⟨Matrix.IsSymm.ext fun a b => sMatrix_symm k θ b a, fun x => ?_, ?_, fun x => ?_⟩
  · rw [sMatrix_unit_left]
    exact ribbonScalarDim_ne_zero k θ x.out
  · rw [sMatrix_unit_left]
    exact ribbonScalarDim_unit_out k θ h.1.2.1
  · rw [sMatrix_unit_left, sMatrix_unit_left]
    exact h.1.2.ribbonScalarDim_dual_out k x

/-- Proposition 8.17.2, second axiom: the functions `X_i(j) = s_{ij} / s_{0j}` of a modular
category are linearly independent and multiply with the fusion coefficients as structure
constants, so they span a copy of the based ring of the category. -/
theorem modularDatum_characters (h : IsModular k θ) :
    LinearIndependent k (fun i j : SimpleClass C =>
        sMatrix k θ i j / sMatrix k θ (SimpleClass.unit k C) j) ∧
      ∀ x y j : SimpleClass C,
        sMatrix k θ x j / sMatrix k θ (SimpleClass.unit k C) j *
            (sMatrix k θ y j / sMatrix k θ (SimpleClass.unit k C) j) =
          ∑ z : SimpleClass C, (fusionCoeff k x.out y.out z.out : k) *
            (sMatrix k θ z j / sMatrix k θ (SimpleClass.unit k C) j) := by
  have hd : ∀ j : SimpleClass C, ribbonScalarDim k θ j.out ≠ 0 :=
    fun j => ribbonScalarDim_ne_zero k θ j.out
  refine ⟨Fintype.linearIndependent_iff.mpr fun g hg i => ?_, fun x y j => ?_⟩
  · have h0 : Matrix.vecMul g (sMatrix k θ) = 0 := by
      funext j
      have hj := congrFun hg j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sMatrix_unit_left]
        at hj
      calc Matrix.vecMul g (sMatrix k θ) j
          = (∑ i, g i * (sMatrix k θ i j / ribbonScalarDim k θ j.out)) *
              ribbonScalarDim k θ j.out := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, div_mul_cancel₀ _ (hd j)]
        _ = 0 := by rw [hj, zero_mul]
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero (h.isUnit_det_sMatrix k).ne_zero h0) i
  · rw [sMatrix_unit_left, sMatrix_symm k θ x j, sMatrix_symm k θ y j, div_mul_div_comm,
      sMatrix_mul_sMatrix k θ h.1.2.1 j x y, mul_div_mul_left _ _ (hd j), Finset.sum_div]
    exact Finset.sum_congr rfl fun z _ => by rw [mul_div_assoc, sMatrix_symm k θ z j]

/-- Proposition 8.17.2, fourth axiom: with `T` the matrix of the inverse twists, `(S T)³` is a
non-zero multiple of `S²`, it commutes with `T`, and `T` is `1` at the unit class.  The square
of the S-matrix is the dimension times the matrix of the duality. -/
theorem modularDatum_tMatrix (h : IsModular k θ) :
    (∃ τ : k, τ ≠ 0 ∧ (sMatrix k θ * tMatrix k θ) ^ 3 = τ • sMatrix k θ ^ 2) ∧
      sMatrix k θ ^ 2 = premodularDim k θ • ModularData.dualMatrix k (SimpleClass.dual k) ∧
      Commute ((sMatrix k θ * tMatrix k θ) ^ 3) (tMatrix k θ) ∧
      tMatrix k θ (SimpleClass.unit k C) (SimpleClass.unit k C) = 1 := by
  have hS : sMatrix k θ ^ 2 =
      premodularDim k θ • ModularData.dualMatrix k (SimpleClass.dual k) := by
    calc sMatrix k θ ^ 2 = sMatrix k θ * sMatrix k θ *
            (ModularData.dualMatrix k (SimpleClass.dual k) *
              ModularData.dualMatrix k (SimpleClass.dual k)) := by
          rw [ModularData.dualMatrix_mul_self (SimpleClass.dual_involutive k), mul_one, pow_two]
      _ = sMatrix k θ * dualSMatrix k θ * ModularData.dualMatrix k (SimpleClass.dual k) := by
          rw [h.1.2.dualSMatrix_eq_mul_dualMatrix k]
          simp only [mul_assoc]
      _ = _ := by rw [h.sMatrix_mul_dualSMatrix k, smul_mul_assoc, one_mul]
  have hc : Commute (ModularData.dualMatrix k (SimpleClass.dual k)) (tMatrix k θ) := by
    ext x y
    rw [ModularData.dualMatrix_mul_apply (SimpleClass.dual_involutive k),
      ModularData.mul_dualMatrix_apply]
    rcases eq_or_ne x (SimpleClass.dual k y) with hxy | hxy
    · rw [hxy, SimpleClass.dual_dual k y]
      simp only [tMatrix, Matrix.diagonal_apply_eq, h.1.2.twistScalar_dual_out k y]
    · rw [tMatrix_apply_of_ne k θ hxy, tMatrix_apply_of_ne k θ]
      exact fun e => hxy (by rw [← e, SimpleClass.dual_dual k x])
  refine ⟨⟨gaussSum k θ (-1), fun h0 => ?_, h.sMatrix_mul_tMatrix_pow_three k⟩, hS, ?_, ?_⟩
  · exact (h.isUnit_premodularDim k).ne_zero
      (by rw [← h.gaussSum_mul_gaussSum k, h0, mul_zero])
  · rw [h.sMatrix_mul_tMatrix_pow_three k, hS]
    exact (hc.smul_left _).smul_left _
  · rw [tMatrix, Matrix.diagonal_apply_eq, h.1.2.1.twistScalar_unit_out k, inv_one]

end Datum

/-! ### The centre of graded vector spaces -/

section Center

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open groupCohomology

/-- Example 8.13.6: the centre of the vector spaces graded by a finite group is pre-modular, and in
fact modular. -/
theorem isModular_center_vecG (G : Type v) [Group G] [Finite G] :
    IsPremodular ℂ (pivotalTwist (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))
        pivotalIso pivotalIso_naturality) ∧
      IsModular ℂ (pivotalTwist (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))
        pivotalIso pivotalIso_naturality) :=
  have h := VecG.isModular_pivotalTwist_drinfeldCenter ℂ (1 : mulCocycles₃ G ℂˣ)
    (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  ⟨h.1, h⟩

open Classical in
/-- Formula (8.47) for the centre of the vector spaces graded by a finite abelian group, whose
simple objects are given by an element `a` and a character `χ`: the entry at `(a, χ)`, `(a', χ')`
is `|G| / (|C_G(a)| |C_G(a')|) ∑_{g ∈ G(a, a')} χ(g a' g⁻¹) χ'(g⁻¹ a g)`. -/
theorem sMatrix_centerLine {G : Type v} [CommGroup G] [Fintype G] (p q : G × (G →* ℂˣ)) :
    sMatrix ℂ (pivotalTwist (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))
        pivotalIso pivotalIso_naturality)
      (@SimpleClass.mk _ _ _ (VecG.centerLine p) (VecG.simple_centerLine p))
      (@SimpleClass.mk _ _ _ (VecG.centerLine q) (VecG.simple_centerLine q)) =
    (Nat.card G : ℂ) / (Nat.card (Subgroup.centralizer ({p.1} : Set G)) *
        Nat.card (Subgroup.centralizer ({q.1} : Set G))) *
      ∑ g ∈ Finset.univ.filter (fun g => p.1 * g * q.1 * g⁻¹ = g * q.1 * g⁻¹ * p.1),
        (p.2 (g * q.1 * g⁻¹) : ℂ) * (q.2 (g⁻¹ * p.1 * g) : ℂ) := by
  have := VecG.simple_centerLine p
  have := VecG.simple_centerLine q
  rw [sMatrix_mk, VecG.sPairing_centerLine]
  have hc : ∀ a : G, Subgroup.centralizer ({a} : Set G) = ⊤ := fun a =>
    eq_top_iff.2 fun g _ => Subgroup.mem_centralizer_iff.2 fun h _ => mul_comm h g
  have hf : Finset.univ.filter (fun g => p.1 * g * q.1 * g⁻¹ = g * q.1 * g⁻¹ * p.1) =
      Finset.univ := Finset.filter_true_of_mem fun g _ => by
    rw [mul_comm g q.1, mul_assoc p.1, mul_assoc p.1]
    simp [mul_comm]
  rw [hc, hc, Subgroup.card_top, hf]
  have hg : ∀ g : G, g * q.1 * g⁻¹ = q.1 ∧ g⁻¹ * p.1 * g = p.1 := fun g => by
    simp [mul_comm]
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  have h1 : 𝟙 (𝟙_ (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ G ℂˣ)))) ≠ 0 := fun h =>
    VecG.id_unit_ne_zero (1 : mulCocycles₃ G ℂˣ)
      (congrArg (DrinfeldCenter.forget (VecG ℂ (1 : mulCocycles₃ G ℂˣ))).map h)
  rw [endScalar_smul_id ℂ h1]
  have : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

end Center

/-! ### The dimension in a category with the class of ribbon structures -/

section RibbonClass

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [IsAbsolutelySimple k (𝟙_ C)]

/-- For the twist of a ribbon category whose unit object is absolutely simple, the dimension of
an object is its quantum dimension `CategoryTheory.RibbonCategory.qdim`, the scalar of the
quantum trace of its identity. -/
theorem ribbonScalarDim_twist_eq_qdim (X : C) :
    ribbonScalarDim k
      (NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality) X =
        RibbonCategory.qdim k X := by
  have h := Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := 𝟙_ C)
    (RibbonCategory.dim X))
  rw [algebraMap_end_apply] at h
  have hd : RibbonCategory.dim X = ribbonDim
      (NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality) X := by
    simp [RibbonCategory.dim, RibbonCategory.canonicalPivotal, ribbonDim, ribbonTrace,
      quantumTraceB, drinfeldMorphism]
  rw [ribbonScalarDim, ← hd, ← h]
  exact endScalar_smul_id k (id_nonzero _) _

end RibbonClass

/-! ### Representations of a finite group -/

section RepFinite

variable (k : Type u) [Field k] [IsAlgClosed k] (G : Type u) [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

/-- The representations of a finite group whose order is invertible in an algebraically closed
field, with the trivial twist, form a pre-modular category, and the dimension of this category
is the order of the group: the dimensions of the simple representations are their dimensions as
vector spaces, which need not be `1`, and their squares add up to the order of the group. -/
theorem premodularDim_fdRep :
    IsPremodular k (Iso.refl (𝟭 (FDRep k G))) ∧
      premodularDim k (Iso.refl (𝟭 (FDRep k G))) = (Nat.card G : k) := by
  have h : IsPremodular k (Iso.refl (𝟭 (FDRep k G))) :=
    ⟨fdRep_isFusion k G, isRibbon_refl_of_symmetric⟩
  refine ⟨h, ?_⟩
  rw [premodularDim, if_pos h, premodularDimAux, ← fdRep_finsum_sq_finrank k G]
  exact finsum_congr fun a => by rw [fdRep_ribbonScalarDim_refl]

end RepFinite

end ModularSanity

end TensorCat
