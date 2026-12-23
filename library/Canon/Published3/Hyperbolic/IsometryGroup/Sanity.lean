import Canon.Hyperbolic.UpperHalfSpace.Sanity
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.Hyperbolic.SphereMoebiusAction
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Published3.Hyperbolic.IsometryGroup
import Canon.Published3.Hyperbolic.OrientedPlane

/-!
# Tests for the isomorphism of the isometry group of hyperbolic 3-space with `PSL(2, ℂ)`

* The isometries of `PSL(2, ℂ)` are those that preserve the orientation: reflections in planes do
  not belong to them, products of two such reflections do.
* The isomorphism is determined by the action on the sphere at infinity.
* Examples: elliptic, parabolic and loxodromic elements.
-/

namespace Published3.Hyperbolic.IsometryGroupSanity

open _root_.Hyperbolic Complex Filter Matrix UpperHalfSpace
open scoped MatrixGroups

/-! ### The isometries that preserve the orientation -/

/-- An isometry comes from `PSL(2, ℂ)` exactly when its differential, in the coordinates of the
upper half-space, has positive determinant at one point or, what is the same, at every point. -/
theorem exists_isometryEquiv_eq_iff (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    (∃ a, (isometryEquiv a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = f) ↔
      0 < (fderiv ℝ (coordinateMap f) (coords p)).det := by
  rw [← mem_range_moebius_iff_det_fderiv_pos f p]
  refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨A, hA⟩ => ⟨(A : PSL(2, ℂ)), hA⟩⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨A, ha⟩

/-- The reflection in a plane reverses the orientation. -/
theorem orientationCharacter_reflection (u : OrientedPlane) :
    orientationCharacter u.reflection = -1 := by
  have h1 : orientationCharacter _root_.Hyperbolic.reflection ≠ 1 := fun h =>
    reflection_notMem_orientationPreserving (range_moebius.ge h)
  have h2 : orientationCharacter (moebius u.reflectionMatrix) = 1 := range_moebius.le ⟨_, rfl⟩
  rw [OrientedPlane.reflection, map_mul, h2, one_mul]
  exact (Int.units_eq_one_or _).resolve_left h1

/-- The reflection in a plane does not come from `PSL(2, ℂ)`. -/
theorem isometryEquiv_ne_reflection (a : PSL(2, ℂ)) (u : OrientedPlane) :
    (isometryEquiv a : UpperHalfSpace ≃ᵢ UpperHalfSpace) ≠ u.reflection := fun h => by
  have h1 := (isometryEquiv a).2
  rw [h, MonoidHom.mem_ker, orientationCharacter_reflection] at h1
  exact absurd h1 (by decide)

/-- The product of the reflections in two planes comes from `PSL(2, ℂ)`. -/
theorem exists_isometryEquiv_eq_mul (u v : OrientedPlane) :
    ∃ a, (isometryEquiv a : UpperHalfSpace ≃ᵢ UpperHalfSpace) = u.reflection * v.reflection := by
  have h : u.reflection * v.reflection ∈ orientationCharacter.ker := by
    rw [MonoidHom.mem_ker, map_mul, orientationCharacter_reflection,
      orientationCharacter_reflection, neg_mul_neg, one_mul]
  exact ⟨isometryEquiv.symm ⟨_, h⟩, congrArg Subtype.val (isometryEquiv.apply_symm_apply _)⟩

/-! ### The action on the sphere at infinity -/

/-- The class of a matrix acts on hyperbolic 3-space as the Poincaré extension of its Möbius
transformation. -/
theorem isometryEquiv_apply (A : SL(2, ℂ)) (p : UpperHalfSpace) :
    (isometryEquiv (A : PSL(2, ℂ))).1 p = poincareExtension A p :=
  rfl

/-- The action of an element of `PSL(2, ℂ)` on the sphere at infinity `ℂ ∪ {∞}` is its Möbius
transformation, and no other isometry that preserves the orientation acts there in the same way. -/
theorem isometryEquiv_eq_iff (a : PSL(2, ℂ)) (f : orientationCharacter.ker) :
    isometryEquiv a = f ↔
      ∀ w : OnePoint ℂ, Tendsto f.1 (idealNhds w) (idealNhds (sphereMoebius a w)) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
  refine ⟨fun h w => h ▸ tendsto_smul_idealNhds A w, fun h => ?_⟩
  obtain ⟨b, rfl⟩ := isometryEquiv.surjective f
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective b
  have h1 := Kleinian.Deformation.eq_or_eq_neg_of_moebiusAtInfinity_eq fun w =>
    eq_of_tendsto_idealNhds (tendsto_smul_idealNhds B w) (h w)
  exact congrArg isometryEquiv ((Pleated.coe_eq_coe_iff B A).2 (h1.imp Eq.symm fun e => by
    rw [e, neg_neg])).symm

/-! ### The homomorphism to `PSL(2, ℂ)` -/

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (hΓ : Γ ≤ orientationCharacter.ker)

/-- An isometry is sent to the class of a matrix exactly when it is the isometry of the matrix. -/
theorem toPSL_eq_iff (g : Γ) (A : SL(2, ℂ)) :
    toPSL hΓ g = (A : PSL(2, ℂ)) ↔ (g : _ ≃ᵢ _) = moebius A :=
  (isometryEquiv.symm_apply_eq (x := Subgroup.inclusion hΓ g)).trans Subtype.ext_iff

/-- **Parabolic elements.** The translation `(z, t) ↦ (z + b, t)` is sent to the class of the matrix
with the rows `1, b` and `0, 1`. -/
theorem toPSL_translation (b : ℂ) {g : Γ} (hg : ∀ p, (g.1 p).z = p.z + b ∧ (g.1 p).t = p.t) :
    toPSL hΓ g = (UpperHalfSpaceSanity.sl2 1 b 0 1 (by ring) : PSL(2, ℂ)) :=
  (toPSL_eq_iff hΓ _ _).2 (IsometryEquiv.ext fun p => by
    rw [UpperHalfSpaceSanity.moebius_translation]
    exact UpperHalfSpace.ext (hg p).1 (hg p).2)

/-- **Elliptic and loxodromic elements.** The map `(z, t) ↦ (a² z, |a|² t)` is sent to the class of
the diagonal matrix with the entries `a` and `a⁻¹`. For `a = exp (i θ)` it is the rotation by the
angle `2 θ` about the vertical line over `0`, for other absolute values of `a` it also translates
along this line. -/
theorem toPSL_diagonal {a : ℂ} (ha : a ≠ 0) {g : Γ}
    (hg : ∀ p, (g.1 p).z = a ^ 2 * p.z ∧ (g.1 p).t = normSq a * p.t) :
    toPSL hΓ g = (UpperHalfSpaceSanity.sl2 a 0 0 a⁻¹ (by field_simp; ring) : PSL(2, ℂ)) :=
  (toPSL_eq_iff hΓ _ _).2 (IsometryEquiv.ext fun p => by
    rw [UpperHalfSpaceSanity.moebius_diagonal ha]
    exact UpperHalfSpace.ext (hg p).1 (hg p).2)

/-- Different isometries have different classes. -/
theorem toPSL_injective : Function.Injective (toPSL hΓ) :=
  isometryEquiv.symm.injective.comp (Subgroup.inclusion_injective hΓ)

/-- Every element of `PSL(2, ℂ)` is the class of an orientation-preserving isometry. -/
theorem toPSL_surjective : Function.Surjective (toPSL (le_refl orientationCharacter.ker)) :=
  isometryEquiv.symm.surjective

end Published3.Hyperbolic.IsometryGroupSanity
