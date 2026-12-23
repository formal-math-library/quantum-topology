/-
Tests for the surgery dual of a knot.
-/
import Canon.DehnSurgery.Knot
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Published3.Knot.SurgeryDual

/-!
# Tests for `Published3.SurgeryDual`

The manifold of the dual knot is the result of the surgery.  The longitudes of the two knots agree,
and the meridian of the dual knot runs `n` times along the longitude.  Inverting a surgery twice
changes nothing.
-/

namespace Published3.SurgeryDualSanity

open scoped Manifold ContDiff

variable {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oY : Manifold.Orientation (𝓡 3) Y} {oY' : Manifold.Orientation (𝓡 3) Y'} {n : ℤ}
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {K' : Knot.Link (𝓡 3) Y' 1} {T' : Knot.Tube K'}

/-- Value. The longitudes of the two knots coincide. -/
theorem apply_longitude (D : SurgeryDual oY oY' n T T') (t : ℝ) :
    (D.toDiffeomorph ⟨T 0 (t, 1), T.mem_complement 0 t one_ne_zero⟩ : Y') = T' 0 (t, 1) := by
  simpa using D.apply_tube ⟨T 0 (t, 1), T.mem_complement 0 t one_ne_zero⟩ t 0 0 (by simp)

/-- Value. The meridian of the dual knot runs once along the meridian of the knot, and at the same
time `n` times along its longitude. -/
theorem apply_meridian (D : SurgeryDual oY oY' n T T') (θ : ℝ) :
    (D.toDiffeomorph ⟨T 0 (n * θ, Complex.exp (θ * Complex.I)),
      T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩ : Y') =
      T' 0 (0, Complex.exp (θ * Complex.I)) := by
  simpa using D.apply_tube ⟨T 0 (n * θ, Complex.exp (θ * Complex.I)),
      T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩ 0 0 θ (by simp)

/-- Property. The tube of the dual knot preserves orientation too. -/
theorem preservesOrientation (D : SurgeryDual oY oY' n T T') : T'.PreservesOrientation oY' :=
  D.symm.tube_preserves

/-- Property. The manifold of the dual knot is the result of the surgery with coefficient `1/n` on
the knot, when the longitude of the tube is the preferred one. -/
theorem isReciprocalSurgery (D : SurgeryDual oY oY' n T T') (h0 : T.IsZeroFramed) :
    DehnSurgery.IsReciprocalSurgery oY T n oY' := by
  refine ⟨h0, inferInstance, D.tube_preserves, fun x => D.toDiffeomorph x, T', fun _ => 0,
    fun _ => 1,
    K'.complement.isOpen.isOpenEmbedding_subtypeVal.comp
      D.toDiffeomorph.toHomeomorph.isOpenEmbedding,
    contMDiff_subtype_val.comp D.toDiffeomorph.contMDiff,
    ⟨oY.restrictOpens K.complement, Manifold.Orientation.restrictOpens_preserves oY _, fun x => ?_⟩,
    fun i => ?_,
    preservesOrientation D, ?_, fun _ => by simp, fun i x t u θ h => ?_⟩
  · exact (Manifold.Orientation.restrictOpens_preserves oY' _ _).comp (D.preserves x)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (D.toDiffeomorph.mdifferentiable (by simp) x)
  · rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact T'.contMDiff i
  · refine Set.eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ K'.complement
    · exact Or.inl ⟨D.toDiffeomorph.symm ⟨y, hy⟩,
        congrArg Subtype.val (D.toDiffeomorph.apply_symm_apply ⟨y, hy⟩)⟩
    · rw [Knot.Link.mem_complement] at hy
      push Not at hy
      obtain ⟨i, t, rfl⟩ := hy
      exact Or.inr (Set.mem_iUnion.2 ⟨i, (t, 0), T'.core i t⟩)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact D.apply_tube x t u θ (by rw [h]; simp [add_comm])

/-- Property. The inverse of the inverse surgery identifies the complements as before. -/
theorem symm_symm (D : SurgeryDual oY oY' n T T') :
    D.symm.symm.toDiffeomorph = D.toDiffeomorph := rfl

/-- Example. Every surgery with coefficient `1/n` on the great circle of the 3-sphere has the great
circle as its dual: a twist of the complement undoes the surgery. -/
noncomputable def greatCircleDual (n : ℤ) :
    SurgeryDual (Manifold.sphereOrientation 3) (Manifold.sphereOrientation 3) n
      (Knot.SphereTube.tube 0) (Knot.SphereTube.tube 0) where
  toDiffeomorph := Manifold3.UnknotSurgery.twistDiffeo n
  preserves x := Manifold.Orientation.PreservesAt.of_comp_left
    ((Manifold.sphereOrientation 3).restrictOpens_preserves _
      (Manifold3.UnknotSurgery.twistSelf n x))
    (Manifold3.UnknotSurgery.twistMap_preserves n _ x)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    ((Manifold3.UnknotSurgery.twistDiffeo n).mdifferentiable (by simp) x)
  tube_preserves := Knot.SphereTube.preserves_sphereOrientation 0
  apply_tube x t u θ h := Manifold3.UnknotSurgery.twistMap_eq_tubeMap n x t u θ (by
    rw [h, add_comm]
    rfl)

/-- Value. The inverse of the surgery with coefficient `1/n` on the great circle is the one with
coefficient `-1/n`. -/
theorem symm_greatCircleDual (n : ℤ) :
    (greatCircleDual n).symm.toDiffeomorph = (greatCircleDual (-n)).toDiffeomorph :=
  Diffeomorph.ext fun _ => rfl

/-- Non-example. An identification of the complements belongs to one coefficient only. -/
theorem eq_of_toDiffeomorph_eq {m : ℤ} (D : SurgeryDual oY oY' n T T')
    (D' : SurgeryDual oY oY' m T T') (h : D.toDiffeomorph = D'.toDiffeomorph) : n = m := by
  by_contra hn
  have hn' : (n - m : ℝ) ≠ 0 := sub_ne_zero.2 (Int.cast_injective.ne hn)
  have h1 := apply_meridian D (Real.pi / (n - m))
  rw [← apply_meridian D', h] at h1
  obtain ⟨-, -, k, hk⟩ := T.injective
    (congrArg Subtype.val (D'.toDiffeomorph.injective (Subtype.ext h1)))
  rw [← sub_mul, mul_div_cancel₀ _ hn'] at hk
  have h2 : (1 : ℝ) = k * 2 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have h3 : (1 : ℤ) = k * 2 := by exact_mod_cast h2
  omega

end Published3.SurgeryDualSanity
