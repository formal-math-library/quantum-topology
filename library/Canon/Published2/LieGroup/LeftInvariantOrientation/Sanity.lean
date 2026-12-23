/-
Tests for the left-invariant orientations of a Lie group.
-/
import Canon.Published2.LieGroup.LeftInvariantOrientation
import Canon.Lemmas.Goldman.LieGroup.FlipGroup
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.UnitsTranslation

/-!
# Tests for `Published2.LieGroup.leftInvariantOrientation`

The value at the identity, invariance under left translations, uniqueness, the reversed
orientation and positive left-invariant frames.  Values: on `ℝˣ` the orientation is the one of
the line at the positive numbers and the opposite one at the negative numbers; on the isometry
group of the line the reflection carries the opposite of the orientation at the identity, which
would be the same one if right translations were used.
-/

namespace Published2.LieGroup.LeftInvariantOrientationSanity

open scoped Manifold ContDiff
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]

/-- The orientation has the given value at the identity. -/
theorem toFun_one (o : Orientation ℝ (GroupLieAlgebra I G) (Fin (finrank ℝ E))) :
    (leftInvariantOrientation o).toFun 1 = o := by
  have h : translationEquiv (I := I) (1 : G) = LinearEquiv.refl ℝ _ :=
    LinearEquiv.ext fun v => mfderiv_mul_left_of_eq_one rfl 1 v
  simp only [leftInvariantOrientation, h, Orientation.map_refl, Equiv.refl_apply]

/-- Every left translation preserves the orientation. -/
theorem preserves_mul_left (o : Orientation ℝ (GroupLieAlgebra I G) (Fin (finrank ℝ E))) (g : G) :
    (leftInvariantOrientation o).Preserves (leftInvariantOrientation o) (g * ·) := by
  refine (Manifold.Orientation.preserves_iff _ _ _).2 fun h =>
    ⟨(translationEquiv h).symm.trans (translationEquiv (g * h)), fun v => ?_, ?_⟩
  · obtain ⟨w, rfl⟩ := (translationEquiv h).surjective v
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact (mfderiv_mul_left_mul_left g h (mul_one h) w).symm
  · refine (Manifold.Orientation.map_trans_apply _ _ _).symm.trans ?_
    rw [← LinearEquiv.trans_assoc, LinearEquiv.self_trans_symm, LinearEquiv.refl_trans]
    rfl

/-- The left-invariant orientations are determined by their values at the identity: an
orientation that all left translations preserve is the left-invariant orientation with its value
at the identity. -/
theorem eq_of_preserves (o : Manifold.Orientation I G) (h : ∀ g : G, o.Preserves o (g * ·)) :
    o = leftInvariantOrientation (o.toFun 1) := by
  refine Manifold.Orientation.ext fun g => ?_
  obtain ⟨A, hA, h'⟩ := (Manifold.Orientation.preserves_iff _ _ _).1 (h g) 1
  have hφ : ∀ a b : G, a = b →
      (o.toFun a : Orientation ℝ E (Fin (finrank ℝ E))) = o.toFun b := by
    rintro a _ rfl
    rfl
  have hAg : (A : E ≃ₗ[ℝ] E) = translationEquiv (I := I) g := LinearEquiv.ext hA
  exact ((hφ _ _ (mul_one g)).symm.trans h'.symm).trans
    (congrArg (fun B : E ≃ₗ[ℝ] E => Orientation.map (Fin (finrank ℝ E)) B (o.toFun 1)) hAg)

/-- The opposite orientation of the Lie algebra gives the opposite orientation of the group. -/
theorem neg (o : Orientation ℝ (GroupLieAlgebra I G) (Fin (finrank ℝ E))) :
    leftInvariantOrientation (-o) = -leftInvariantOrientation o :=
  Manifold.Orientation.ext fun _ => Orientation.map_neg _ _

/-- The two orientations of the Lie algebra give different orientations of the group. -/
theorem ne_neg (o : Orientation ℝ (GroupLieAlgebra I G) (Fin (finrank ℝ E))) :
    leftInvariantOrientation (-o) ≠ leftInvariantOrientation o := by
  intro h
  have h1 := congrArg (fun p : Manifold.Orientation I G => p.toFun 1) h
  simp only [toFun_one] at h1
  exact (Module.Ray.ne_neg_self o) h1.symm

/-- The left-invariant vector fields of a positive basis of the Lie algebra form a positive basis
of every tangent space. -/
theorem orientation_eq_of_invariant (b : Basis (Fin (finrank ℝ E)) ℝ (GroupLieAlgebra I G)) (g : G)
    (b' : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I g))
    (h : ∀ i, b' i = mulInvariantVectorField (b i) g) :
    b'.orientation = (leftInvariantOrientation b.orientation).toFun g := by
  have hb : b' = b.map (translationEquiv g) := Basis.eq_of_apply_eq h
  rw [hb, Basis.orientation_map]
  rfl

/-- On the group of units of a finite-dimensional algebra, whose tangent spaces are the algebra,
the orientation at `g` is the one at the identity exactly when the multiplication by `g` from the
left has positive determinant. -/
theorem units_toFun_eq_iff {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    [FiniteDimensional ℝ R] (o : Orientation ℝ R (Fin (finrank ℝ R))) (g : Rˣ) :
    (leftInvariantOrientation (I := 𝓘(ℝ, R)) (G := Rˣ) o).toFun g = o ↔
      0 < LinearMap.det (LinearMap.mulLeft ℝ (g : R)) := by
  let A : R ≃ₗ[ℝ] R := translationEquiv (I := 𝓘(ℝ, R)) g
  have h : (A : R →ₗ[ℝ] R) = LinearMap.mulLeft ℝ (g : R) :=
    LinearMap.ext fun x => Units.mulInvariantVectorField_apply x g
  rw [← h]
  exact Orientation.map_eq_iff_det_pos o A (Fintype.card_fin _)

/-- On the group `ℝˣ` the orientation, seen in `ℝ`, is the one at the identity at the positive
numbers and no other. -/
theorem realUnits_toFun_eq_iff (o : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (g : ℝˣ) :
    (leftInvariantOrientation (I := 𝓘(ℝ, ℝ)) (G := ℝˣ) o).toFun g = o ↔ 0 < (g : ℝ) := by
  rw [units_toFun_eq_iff]
  have h : LinearMap.mulLeft ℝ (g : ℝ) = (g : ℝ) • LinearMap.id := LinearMap.ext fun x => rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_self, pow_one, mul_one]

open Goldman.FlipGroup in
/-- The left translation by the reflection of the line has differential `-1` at the identity. -/
private theorem translationEquiv_reflection (v : ℝ × E₀) :
    (translationEquiv (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) reflection v : ℝ × E₀) = -v := by
  let I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  have hf : (fun a : Flip => a.1) ∘ (reflection * ·) = -fun a : Flip => a.1 := funext fun a => by
    show (0 : ℝ) + (((-1 : ℤˣ) : ℤ) : ℝ) * a.1 = -a.1
    simp
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun a : Flip => a.1 := contMDiff_fst
  have h2 : ∀ p : Flip, mfderiv I 𝓘(ℝ, ℝ) (fun a : Flip => a.1) p =
      ContinuousLinearMap.fst ℝ ℝ E₀ := fun p => mfderiv_fst
  have h1 := mfderiv_comp_apply (I' := I) (I'' := 𝓘(ℝ, ℝ)) (1 : Flip) (g := fun a : Flip => a.1)
    (f := (reflection * ·)) (hg.mdifferentiable (by simp) _) (mdifferentiable_mul_left _ _) v
  rw [hf, mfderiv_neg] at h1
  simp only [h2] at h1
  exact Prod.ext h1.symm (Subsingleton.elim (α := E₀) _ _)

open Goldman.FlipGroup in
/-- On the group of isometries of the line, whose two components are lines, the orientation at
the reflection is the opposite of the one at the identity.  The translation by the reflection
from the right would give the same one. -/
theorem flip_toFun_reflection (o : Orientation ℝ (ℝ × E₀) (Fin (finrank ℝ (ℝ × E₀)))) :
    (leftInvariantOrientation (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) (G := Flip) o).toFun reflection =
      -o := by
  let A : (ℝ × E₀) ≃ₗ[ℝ] (ℝ × E₀) :=
    translationEquiv (I := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E₀)) reflection
  have h : (A : (ℝ × E₀) →ₗ[ℝ] (ℝ × E₀)) = (-1 : ℝ) • LinearMap.id :=
    LinearMap.ext fun v => (translationEquiv_reflection v).trans (neg_one_smul ℝ v).symm
  refine (Orientation.map_eq_neg_iff_det_neg o A (Fintype.card_fin _)).2 ?_
  rw [h, LinearMap.det_smul, LinearMap.det_id]
  norm_num

/-- The counterclockwise orientation of the circle, for which `t ↦ exp (i t)` preserves
orientation, is left-invariant. -/
theorem circle_eq (w : Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) (o : Manifold.Orientation (𝓡 1) Circle)
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w).Preserves o Circle.exp) :
    o = leftInvariantOrientation (o.toFun 1) := by
  refine eq_of_preserves o fun g z => ?_
  obtain ⟨s, rfl⟩ := Circle.exp_surjective g
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine Manifold.Orientation.preservesAt_circle_of_lift_pos (g := (s + ·)) (fun _ => rfl) h h
    (fun t => (Circle.exp_add s t).symm) ?_ (mdifferentiable_mul_left _ _)
  simp

end Published2.LieGroup.LeftInvariantOrientationSanity
