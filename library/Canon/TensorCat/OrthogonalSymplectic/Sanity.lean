import Canon.TensorCat.OrthogonalSymplectic
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SignedPointed
import Canon.Lemmas.TensorCat.TensorInverseVec
import Canon.Lemmas.TensorCat.VecSpherical

/-!
# Tests for orthogonal and symplectic objects

* The transpose `φ̂` of a morphism `φ : a ⟶ aᘁ` is additive and linear in `φ`, transposing twice
  gives `φ` back, and transposition is compatible with isomorphisms of the object.
* On a simple self-dual object every morphism to the dual is a multiple of a given isomorphism,
  so the condition `φ̂ = φ`, or `φ̂ = -φ`, on one isomorphism `φ : a ≅ aᘁ` holds for all morphisms
  `a ⟶ aᘁ`: the definitions do not depend on the isomorphism.  Every simple self-dual object is
  orthogonal or symplectic, and not both unless the characteristic is two, where the two notions
  agree.  Both notions are invariant under isomorphism and pass to the dual object, and they
  exclude the objects that are not simple or not self-dual.
* The unit object is orthogonal.  Among finite-dimensional vector spaces the orthogonal objects
  are the lines, and no object is symplectic when `2 ≠ 0`.
* In the pointed category of an abelian group with the pivotal structure of a character `κ` with
  values `±1`, the object of degree `g` is orthogonal exactly when `2 g = 0` and `κ g = 1`, and
  symplectic exactly when `2 g = 0` and `κ g = -1`.  For `ℤ/2` over `ℚ` with the sign character
  the object of degree `1` is symplectic and not orthogonal; for `ℤ/2` with the trivial character
  it is orthogonal and not symplectic; for `ℤ/3` the object of degree `1` is simple and neither.
-/

namespace CategoryTheory

namespace OrthogonalSymplecticSanity

open MonoidalCategory PivotalCategoryB TensorCat

universe w v u

/-! ### The transpose -/

section Transpose

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Transposing twice gives the morphism back. -/
theorem dualTranspose_dualTranspose {a : C} (φ : a ⟶ (aᘁ : C)) :
    dualTranspose (dualTranspose φ) = φ := by
  unfold dualTranspose
  rw [comp_rightAdjointMate, ← Category.assoc, ← pivotalIso_naturality, Category.assoc,
    pivotalIso_rightDual_hom_comp, Category.comp_id]

/-- Transposition is compatible with morphisms of the object: the transpose of the form
`e ≫ φ ≫ eᘁ` induced on `a` by `e : a ⟶ b` from a form `φ` on `b` is induced by the transpose
of `φ`. -/
theorem dualTranspose_comp_comp {a b : C} (e : a ⟶ b) (φ : b ⟶ (bᘁ : C)) :
    dualTranspose (e ≫ φ ≫ eᘁ) = e ≫ dualTranspose φ ≫ eᘁ := by
  unfold dualTranspose
  rw [comp_rightAdjointMate, comp_rightAdjointMate]
  simp only [Category.assoc]
  rw [← Category.assoc (pivotalIso a).hom, ← pivotalIso_naturality, Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C]

/-- Transposition is additive. -/
theorem dualTranspose_add {a : C} (φ ψ : a ⟶ (aᘁ : C)) :
    dualTranspose (φ + ψ) = dualTranspose φ + dualTranspose ψ := by
  unfold dualTranspose
  rw [rightAdjointMate_add, Preadditive.comp_add]

variable (k : Type w) [Field k] [Linear k C] [MonoidalLinear k C]

/-- Transposition is linear. -/
theorem dualTranspose_smul {a : C} (c : k) (φ : a ⟶ (aᘁ : C)) :
    dualTranspose (c • φ) = c • dualTranspose φ := by
  unfold dualTranspose
  rw [rightAdjointMate_smul, Linear.comp_smul]

end Transpose

/-! ### Independence of the isomorphism, and the dichotomy -/

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- On a simple self-dual object, every morphism to the dual is a unique multiple of a given
isomorphism: the morphisms `a ⟶ aᘁ` form a line. -/
theorem existsUnique_eq_smul {a : C} (ha : IsSimpleObject k a) (φ : a ≅ (aᘁ : C))
    (ψ : a ⟶ (aᘁ : C)) : ∃! c : k, ψ = c • φ.hom := by
  obtain ⟨c, hc⟩ := ha.exists_smul_id_eq (ψ ≫ φ.inv)
  refine ⟨c, ?_, fun d hd => ?_⟩
  · show ψ = c • φ.hom
    have h : (c • 𝟙 a) ≫ φ.hom = ψ := by
      rw [hc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← h, Linear.smul_comp, Category.id_comp]
  · have hd' : ψ = d • φ.hom := hd
    apply ha.1
    rw [algebraMap_end_apply, algebraMap_end_apply, hc, hd', Linear.smul_comp, Iso.hom_inv_id]

variable [IsAdditiveSpherical k C]

/-- The definition of an orthogonal object does not depend on the isomorphism: an object is
orthogonal exactly when it is simple and self-dual and every morphism to its dual is equal to its
transpose. -/
theorem isOrthogonalObject_iff_forall (a : C) :
    IsOrthogonalObject k a ↔ IsSimpleObject k a ∧ Nonempty (a ≅ (aᘁ : C)) ∧
      ∀ ψ : a ⟶ (aᘁ : C), dualTranspose ψ = ψ := by
  constructor
  · rintro ⟨ha, φ, hφ⟩
    refine ⟨ha, ⟨φ⟩, fun ψ => ?_⟩
    obtain ⟨c, rfl, -⟩ := existsUnique_eq_smul k ha φ ψ
    rw [dualTranspose_smul, hφ]
  · rintro ⟨ha, ⟨φ⟩, h⟩
    exact ⟨ha, φ, h φ.hom⟩

/-- The definition of a symplectic object does not depend on the isomorphism: an object is
symplectic exactly when it is simple and self-dual and every morphism to its dual is the opposite
of its transpose. -/
theorem isSymplecticObject_iff_forall (a : C) :
    IsSymplecticObject k a ↔ IsSimpleObject k a ∧ Nonempty (a ≅ (aᘁ : C)) ∧
      ∀ ψ : a ⟶ (aᘁ : C), dualTranspose ψ = -ψ := by
  constructor
  · rintro ⟨ha, φ, hφ⟩
    refine ⟨ha, ⟨φ⟩, fun ψ => ?_⟩
    obtain ⟨c, rfl, -⟩ := existsUnique_eq_smul k ha φ ψ
    rw [dualTranspose_smul, hφ, smul_neg]
  · rintro ⟨ha, ⟨φ⟩, h⟩
    exact ⟨ha, φ, h φ.hom⟩

/-- The dichotomy of the source: a simple object isomorphic to its dual is orthogonal or
symplectic. -/
theorem isOrthogonalObject_or_isSymplecticObject {a : C} (ha : IsSimpleObject k a)
    (h : Nonempty (a ≅ (aᘁ : C))) : IsOrthogonalObject k a ∨ IsSymplecticObject k a := by
  obtain ⟨φ⟩ := h
  obtain ⟨c, hc, -⟩ := existsUnique_eq_smul k ha φ (dualTranspose φ.hom)
  have h2 : φ.hom = (c * c) • φ.hom := by
    conv_lhs => rw [← dualTranspose_dualTranspose φ.hom, hc, dualTranspose_smul, hc, smul_smul]
  have h3 : c * c = 1 := by
    obtain ⟨d, -, hd⟩ := existsUnique_eq_smul k ha φ φ.hom
    rw [hd (c * c) h2, hd 1 (one_smul k _).symm]
  rcases mul_self_eq_one_iff.mp h3 with rfl | rfl
  · exact Or.inl ⟨ha, φ, by rw [hc, one_smul]⟩
  · exact Or.inr ⟨ha, φ, by rw [hc, neg_smul, one_smul]⟩

/-- When `2 ≠ 0` in the ground field, no object is both orthogonal and symplectic. -/
theorem not_isOrthogonalObject_and_isSymplecticObject (h2 : (2 : k) ≠ 0) (a : C) :
    ¬ (IsOrthogonalObject k a ∧ IsSymplecticObject k a) := by
  rintro ⟨ho, ha, φ, hφ⟩
  have h := ((isOrthogonalObject_iff_forall k a).1 ho).2.2 φ.hom
  rw [hφ] at h
  have h3 : (2 : k) • φ.hom = (0 : k) • φ.hom := by
    rw [two_smul, zero_smul]
    nth_rewrite 1 [← h]
    exact neg_add_cancel _
  obtain ⟨d, -, hd⟩ := existsUnique_eq_smul k ha φ ((2 : k) • φ.hom)
  exact h2 ((hd 2 rfl).trans (hd 0 h3).symm)

/-- In characteristic two the orthogonal and the symplectic objects are the same. -/
theorem isOrthogonalObject_iff_isSymplecticObject_of_two_eq_zero (h2 : (2 : k) = 0) (a : C) :
    IsOrthogonalObject k a ↔ IsSymplecticObject k a := by
  have h : ∀ φ : a ⟶ (aᘁ : C), -φ = φ := fun φ => by
    rw [neg_eq_iff_add_eq_zero, ← two_smul k, h2, zero_smul]
  constructor
  · rintro ⟨ha, φ, hφ⟩
    exact ⟨ha, φ, by rw [hφ, h]⟩
  · rintro ⟨ha, φ, hφ⟩
    exact ⟨ha, φ, by rw [hφ, h]⟩

/-- An orthogonal object is simple and isomorphic to its dual. -/
theorem IsOrthogonalObject.isSimpleObject_and_nonempty_iso {a : C} (h : IsOrthogonalObject k a) :
    IsSimpleObject k a ∧ Nonempty (a ≅ (aᘁ : C)) :=
  ⟨h.1, ⟨h.2.choose⟩⟩

/-- A symplectic object is simple and isomorphic to its dual. -/
theorem IsSymplecticObject.isSimpleObject_and_nonempty_iso {a : C} (h : IsSymplecticObject k a) :
    IsSimpleObject k a ∧ Nonempty (a ≅ (aᘁ : C)) :=
  ⟨h.1, ⟨h.2.choose⟩⟩

/-- An object isomorphic to an orthogonal object is orthogonal. -/
theorem isOrthogonalObject_of_iso {a b : C} (e : a ≅ b) (h : IsOrthogonalObject k b) :
    IsOrthogonalObject k a := by
  obtain ⟨hb, φ, hφ⟩ := h
  refine ⟨hb.of_iso e.symm, ⟨e.hom ≫ φ.hom ≫ e.homᘁ, (e.invᘁ) ≫ φ.inv ≫ e.inv, ?_, ?_⟩, ?_⟩
  · simp only [Category.assoc]
    rw [← comp_rightAdjointMate_assoc, Iso.inv_hom_id, rightAdjointMate_id, Category.id_comp,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  · simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id]
  · show dualTranspose (e.hom ≫ φ.hom ≫ e.homᘁ) = e.hom ≫ φ.hom ≫ e.homᘁ
    rw [dualTranspose_comp_comp, hφ]

/-- An object isomorphic to a symplectic object is symplectic. -/
theorem isSymplecticObject_of_iso {a b : C} (e : a ≅ b) (h : IsSymplecticObject k b) :
    IsSymplecticObject k a := by
  obtain ⟨hb, φ, hφ⟩ := h
  refine ⟨hb.of_iso e.symm, ⟨e.hom ≫ φ.hom ≫ e.homᘁ, (e.invᘁ) ≫ φ.inv ≫ e.inv, ?_, ?_⟩, ?_⟩
  · simp only [Category.assoc]
    rw [← comp_rightAdjointMate_assoc, Iso.inv_hom_id, rightAdjointMate_id, Category.id_comp,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  · simp only [Category.assoc]
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, Iso.hom_inv_id,
      rightAdjointMate_id]
  · show dualTranspose (e.hom ≫ φ.hom ≫ e.homᘁ) = -(e.hom ≫ φ.hom ≫ e.homᘁ)
    rw [dualTranspose_comp_comp, hφ, Preadditive.neg_comp, Preadditive.comp_neg]

/-- The dual of an orthogonal object is orthogonal. -/
theorem isOrthogonalObject_rightDual {a : C} (h : IsOrthogonalObject k a) :
    IsOrthogonalObject k (aᘁ : C) :=
  isOrthogonalObject_of_iso k h.2.choose.symm h

/-- The dual of a symplectic object is symplectic. -/
theorem isSymplecticObject_rightDual {a : C} (h : IsSymplecticObject k a) :
    IsSymplecticObject k (aᘁ : C) :=
  isSymplecticObject_of_iso k h.2.choose.symm h

/-- The unit object is orthogonal: the comparison of the unit object with its dual is equal to
its transpose. -/
theorem isOrthogonalObject_unit : IsOrthogonalObject k (𝟙_ C) :=
  ⟨IsAdditiveSpherical.algebraMap_bijective, unitIsoRightDual,
    pivotalIso_unit_hom_comp_rightAdjointMate⟩

end General

/-! ### Finite-dimensional vector spaces -/

section Vec

attribute [local instance] fgModuleCat_isAdditiveSpherical

variable (K : Type) [Field K] [PivotalCategoryB (FGModuleCat.{0} K)]

/-- Among finite-dimensional vector spaces, with their pivotal structure, the orthogonal objects
are the lines: the zero space and the spaces of dimension at least two are not simple. -/
theorem isOrthogonalObject_fgModuleCat_iff (V : FGModuleCat.{0} K) :
    IsOrthogonalObject K V ↔ Module.finrank K V = 1 := by
  constructor
  · intro h
    exact (fgModuleCat_bijective_algebraMap_end_iff V).1 h.1
  · intro h
    obtain ⟨e⟩ := fgModuleCat_nonempty_iso_tensorUnit_of_finrank_eq_one h
    exact isOrthogonalObject_of_iso K e (isOrthogonalObject_unit K)

/-- Among finite-dimensional vector spaces there are symplectic objects only in characteristic
two, where they are the lines. -/
theorem isSymplecticObject_fgModuleCat_iff (V : FGModuleCat.{0} K) :
    IsSymplecticObject K V ↔ Module.finrank K V = 1 ∧ (2 : K) = 0 := by
  constructor
  · intro h
    have h1 : Module.finrank K V = 1 := (fgModuleCat_bijective_algebraMap_end_iff V).1 h.1
    refine ⟨h1, ?_⟩
    by_contra h2
    exact not_isOrthogonalObject_and_isSymplecticObject K h2 V
      ⟨(isOrthogonalObject_fgModuleCat_iff K V).2 h1, h⟩
  · rintro ⟨h1, h2⟩
    exact (isOrthogonalObject_iff_isSymplecticObject_of_two_eq_zero K h2 V).1
      ((isOrthogonalObject_fgModuleCat_iff K V).2 h1)

end Vec

/-! ### Pointed categories with a pivotal structure of signs -/

section Pointed

variable {G : Type u} {k : Type v} [AddCommGroup G] [Field k] {c : Bicharacter G k}
  {κ : G → kˣ} {hκ : ∀ u v, κ (u + v) = κ u * κ v} {h2 : ∀ g, κ g * κ g = 1}

/-- In the pointed category with the pivotal structure of the character `κ`, transposition
multiplies a morphism from the object of degree `g` to its dual by `κ g`. -/
theorem scalar_dualTranspose {x : SignedPointed c κ hκ h2}
    (φ : x ⟶ (xᘁ : SignedPointed c κ hκ h2)) :
    SignedPointed.scalar (dualTranspose φ) = κ (SignedPointed.deg x) * SignedPointed.scalar φ := by
  unfold dualTranspose
  rw [SignedPointed.scalar_comp, SignedPointed.scalar_pivotalIso_hom,
    SignedPointed.scalar_rightAdjointMate]

/-- Every object of the pointed category is simple. -/
theorem isSimpleObject_signedPointed (x : SignedPointed c κ hκ h2) : IsSimpleObject k x :=
  SignedPointed.bijective_algebraMap_end x

/-- In the pointed category with the pivotal structure of the character `κ`, the object of
degree `g` is orthogonal exactly when `g + g = 0` and `κ g = 1`. -/
theorem isOrthogonalObject_signedPointed_iff (x : SignedPointed c κ hκ h2) :
    IsOrthogonalObject k x ↔
      SignedPointed.deg x + SignedPointed.deg x = 0 ∧ κ (SignedPointed.deg x) = 1 := by
  constructor
  · rintro ⟨-, φ, hφ⟩
    have hd := SignedPointed.deg_eq_of_iso φ
    rw [SignedPointed.deg_rightDual] at hd
    have hs : SignedPointed.scalar φ.hom ≠ 0 := fun h0 => by
      have h1 := congrArg SignedPointed.scalar φ.hom_inv_id
      rw [SignedPointed.scalar_comp, SignedPointed.scalar_id, h0, zero_mul] at h1
      exact zero_ne_one h1
    have h3 := congrArg SignedPointed.scalar hφ
    rw [scalar_dualTranspose] at h3
    exact ⟨by rw [eq_neg_iff_add_eq_zero] at hd; exact hd,
      Units.ext (mul_right_cancel₀ hs (h3.trans (one_mul _).symm))⟩
  · rintro ⟨hd, hκ1⟩
    refine ⟨isSimpleObject_signedPointed x,
      SignedPointed.isoOfUnit 1 (eq_neg_iff_add_eq_zero.2 hd), SignedPointed.hom_ext ?_⟩
    rw [scalar_dualTranspose, hκ1, Units.val_one, one_mul]

/-- In the pointed category with the pivotal structure of the character `κ`, the object of
degree `g` is symplectic exactly when `g + g = 0` and `κ g = -1`. -/
theorem isSymplecticObject_signedPointed_iff (x : SignedPointed c κ hκ h2) :
    IsSymplecticObject k x ↔
      SignedPointed.deg x + SignedPointed.deg x = 0 ∧ κ (SignedPointed.deg x) = -1 := by
  constructor
  · rintro ⟨-, φ, hφ⟩
    have hd := SignedPointed.deg_eq_of_iso φ
    rw [SignedPointed.deg_rightDual] at hd
    have hs : SignedPointed.scalar φ.hom ≠ 0 := fun h0 => by
      have h1 := congrArg SignedPointed.scalar φ.hom_inv_id
      rw [SignedPointed.scalar_comp, SignedPointed.scalar_id, h0, zero_mul] at h1
      exact zero_ne_one h1
    have h3 := congrArg SignedPointed.scalar hφ
    rw [scalar_dualTranspose, SignedPointed.scalar_neg] at h3
    refine ⟨by rw [eq_neg_iff_add_eq_zero] at hd; exact hd,
      Units.ext (mul_right_cancel₀ hs (h3.trans ?_))⟩
    rw [Units.val_neg, Units.val_one, neg_one_mul]
  · rintro ⟨hd, hκ1⟩
    refine ⟨isSimpleObject_signedPointed x,
      SignedPointed.isoOfUnit 1 (eq_neg_iff_add_eq_zero.2 hd), SignedPointed.hom_ext ?_⟩
    rw [scalar_dualTranspose, hκ1, SignedPointed.scalar_neg, Units.val_neg, Units.val_one,
      neg_one_mul]

end Pointed

section Examples

/-- For `ℤ/2` over `ℚ` with the sign pivotal structure, the object of degree `1` is
symplectic. -/
theorem isSymplecticObject_signPoints_one :
    IsSymplecticObject ℚ (SignedPointed.obj 1 : SignPoints) :=
  (isSymplecticObject_signedPointed_iff _).2 ⟨by decide, Pointed.signCharacter_one⟩

/-- For `ℤ/2` over `ℚ` with the sign pivotal structure, the object of degree `1` is not
orthogonal. -/
theorem not_isOrthogonalObject_signPoints_one :
    ¬ IsOrthogonalObject ℚ (SignedPointed.obj 1 : SignPoints) := fun h =>
  not_isOrthogonalObject_and_isSymplecticObject ℚ two_ne_zero _
    ⟨h, isSymplecticObject_signPoints_one⟩

/-- For `ℤ/2` over `ℚ` with the trivial pivotal structure, the object of degree `1` is
orthogonal. -/
theorem isOrthogonalObject_plainPoints_one :
    IsOrthogonalObject ℚ (SignedPointed.obj 1 : PlainPoints (ZMod 2)) :=
  (isOrthogonalObject_signedPointed_iff _).2 ⟨by decide, rfl⟩

/-- For `ℤ/2` over `ℚ` with the trivial pivotal structure, the object of degree `1` is not
symplectic. -/
theorem not_isSymplecticObject_plainPoints_one :
    ¬ IsSymplecticObject ℚ (SignedPointed.obj 1 : PlainPoints (ZMod 2)) := fun h =>
  not_isOrthogonalObject_and_isSymplecticObject ℚ two_ne_zero _
    ⟨isOrthogonalObject_plainPoints_one, h⟩

/-- For `ℤ/3` over `ℚ` the object of degree `1` is simple and not isomorphic to its dual, the
object of degree `2`: it is neither orthogonal nor symplectic. -/
theorem not_isOrthogonalObject_plainPoints_zmod_three :
    IsSimpleObject ℚ (SignedPointed.obj 1 : PlainPoints (ZMod 3)) ∧
      ¬ IsOrthogonalObject ℚ (SignedPointed.obj 1 : PlainPoints (ZMod 3)) ∧
      ¬ IsSymplecticObject ℚ (SignedPointed.obj 1 : PlainPoints (ZMod 3)) :=
  ⟨isSimpleObject_signedPointed _,
    fun h => absurd ((isOrthogonalObject_signedPointed_iff _).1 h).1 (by decide),
    fun h => absurd ((isSymplecticObject_signedPointed_iff _).1 h).1 (by decide)⟩

end Examples

end OrthogonalSymplecticSanity

end CategoryTheory
