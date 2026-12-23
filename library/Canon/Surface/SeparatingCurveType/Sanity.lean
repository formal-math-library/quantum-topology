import Canon.Lemmas.Surface.HandleCapped
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarType
import Canon.Surface.SeparatingCurveType
import Canon.Teichmuller.TwistCoordinate.Sanity

/-!
# Tests for the type of a separating curve

The symmetry in the two sides, the disconnection of the complement, the equator of the sphere, of
type `(0, 0)`, and the circle, in which no curve separates.  Two tori with one hole glued along
their boundaries have a curve of type `(1, 1)`; a torus with one hole capped by a disc has one of
type `(1, 0)`, whose only other type is `(0, 1)`.
-/

noncomputable section

namespace Surface

open Metric Set Topology

variable {X : Type*} [TopologicalSpace X] {c : Set X} {h h' : ℕ}

/-- The two sides play the same part. -/
theorem isSeparatingCurveOfType_comm :
    IsSeparatingCurveOfType c h h' ↔ IsSeparatingCurveOfType c h' h := by
  constructor <;> rintro ⟨hc, A, B, hA, hB, hu, hi, ha, hb⟩ <;>
    exact ⟨hc, B, A, hB, hA, union_comm A B ▸ hu, inter_comm A B ▸ hi, hb, ha⟩

/-- A circle is no surface with one boundary circle. -/
theorem not_isOfType_circle_one (g : ℕ) : ¬ IsOfType Circle g 1 0 := by
  intro hT
  have hP := hT.setOf_isPlanarAt
  obtain ⟨⟨x, hx⟩⟩ := hP.connectedSpace.toNonempty
  have hall : ∀ y : Circle, IsPlanarAt y := fun y => by
    have e := isPlanarAt_homeomorph_iff (Homeomorph.mulLeft (y * x⁻¹)) (x := x)
    simpa using e.2 hx
  exact Teichmuller.TwistCoordinateSanity.not_isOfType_circle g 1
    (hP.of_homeomorph ((Homeomorph.setCongr (eq_univ_of_forall hall)).trans
      (Homeomorph.Set.univ Circle)))

/-- A curve of some type separates. -/
theorem IsSeparatingCurveOfType.not_isPreconnected_compl (hc : IsSeparatingCurveOfType c h h') :
    ¬ IsPreconnected cᶜ := by
  obtain ⟨⟨γ, hγ, rfl⟩, A, B, hA, hB, hu, hi, ha, hb⟩ := hc
  have key : ∀ {A : Set X} {g : ℕ}, IsOfType A g 1 0 → range γ ⊆ A →
      ∃ x ∈ A, x ∈ (range γ)ᶜ := by
    intro A g ha hsub
    by_contra hne
    push Not at hne
    refine not_isOfType_circle_one g (ha.of_homeomorph
      ((Homeomorph.setCongr (subset_antisymm (fun x hx => ?_) hsub)).trans
        hγ.toHomeomorph.symm))
    simpa using hne x hx
  obtain ⟨a, haA, hac⟩ := key ha (hi ▸ inter_subset_left)
  obtain ⟨b, hbB, hbc⟩ := key hb (hi ▸ inter_subset_right)
  intro hpre
  obtain ⟨x, hxc, hxA, hxB⟩ := isPreconnected_closed_iff.1 hpre A B hA hB
    (by rw [hu]; exact subset_univ _) ⟨a, hac, haA⟩ ⟨b, hbc, hbB⟩
  exact hxc (hi ▸ ⟨hxA, hxB⟩)

/-- In the circle itself no curve has a type. -/
theorem not_isSeparatingCurveOfType_univ_circle (h h' : ℕ) :
    ¬ IsSeparatingCurveOfType (univ : Set Circle) h h' := fun hc =>
  hc.not_isPreconnected_compl (by rw [compl_univ]; exact isPreconnected_empty)

/-- The equator of the sphere has type `(0, 0)`. -/
theorem isSeparatingCurveOfType_equator :
    IsSeparatingCurveOfType {q : standard 0 | (q : EuclideanSpace ℝ (Fin 3)) 2 = 0} 0 0 := by
  have hcont : Continuous fun q : standard 0 => (q : EuclideanSpace ℝ (Fin 3)) 2 := by fun_prop
  let e : Circle → EuclideanSpace ℝ (Fin 2) := fun z => Complex.orthonormalBasisOneI.repr z
  have he : IsEmbedding e :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal
  have her : range e = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext v
    refine ⟨?_, fun hv => ⟨⟨Complex.orthonormalBasisOneI.repr.symm v,
      mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ v).trans
        (mem_sphere_zero_iff_norm.1 hv))⟩, LinearIsometryEquiv.apply_symm_apply _ v⟩⟩
    rintro ⟨z, rfl⟩
    exact mem_sphere_zero_iff_norm.2 ((LinearIsometryEquiv.norm_map _ _).trans z.norm_coe)
  refine ⟨⟨stereoPlane ∘ e, isOpenEmbedding_stereoPlane.isEmbedding.comp he, ?_⟩,
    {q | (q : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0}, {q | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2},
    isClosed_le hcont continuous_const, isClosed_le continuous_const hcont,
    eq_univ_of_forall fun q => le_total ((q : EuclideanSpace ℝ (Fin 3)) 2) 0, ?_, ?_, ?_⟩
  · rw [range_comp, her, ← closedBall_sdiff_ball,
      image_sdiff isOpenEmbedding_stereoPlane.injective, image_stereoPlane_closedBall,
      image_stereoPlane_ball]
    ext q
    simp [le_antisymm_iff]
  · ext q
    simp [le_antisymm_iff]
  · rw [← image_stereoPlane_closedBall]
    exact isOfType_closedBall_euclidean.of_homeomorph
      (isOpenEmbedding_stereoPlane.isEmbedding.homeomorphImage _)
  · exact isOfType_closedBall_complex.of_homeomorph closedBallHomeomorphUpperCap

/-- Two tori with one hole glued along their boundaries meet in a curve of type `(1, 1)`. -/
theorem isSeparatingCurveOfType_doubleEdge : IsSeparatingCurveOfType doubleEdge 1 1 := by
  have hc : Continuous fun p : doubledHandle => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact ⟨isSimpleClosedCurve_doubleEdge, {p | 0 ≤ p.1.2}, {p | p.1.2 ≤ 0},
    isClosed_le continuous_const hc, isClosed_le hc continuous_const,
    eq_univ_of_forall fun p => le_total 0 p.1.2,
    ext fun p => ⟨fun hp => le_antisymm hp.2 hp.1, fun hp => ⟨hp.ge, hp.le⟩⟩,
    Knot.isOfType_handleSurface.of_homeomorph doubleUpperHomeomorph.symm,
    Knot.isOfType_handleSurface.of_homeomorph doubleLowerHomeomorph.symm⟩

/-- The boundary of a disc that caps a torus with one hole has type `(1, 0)`, equally `(0, 1)`,
and no other type. -/
theorem isSeparatingCurveOfType_capEdge_iff :
    IsSeparatingCurveOfType capEdge h h' ↔ h = 1 ∧ h' = 0 ∨ h = 0 ∧ h' = 1 := by
  refine ⟨fun ⟨_, A, B, hA, hB, hu, hi, ha, hb⟩ => capped_types hA hB hu hi ha hb, fun hh => ?_⟩
  have hc : Continuous fun p : cappedHandle => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have key : IsSeparatingCurveOfType capEdge 1 0 :=
    ⟨isSimpleClosedCurve_capEdge, {p | 0 ≤ p.1.2}, {p | p.1.2 ≤ 0},
      isClosed_le continuous_const hc, isClosed_le hc continuous_const,
      eq_univ_of_forall fun p => le_total 0 p.1.2,
      ext fun p => ⟨fun hp => le_antisymm hp.2 hp.1, fun hp => ⟨hp.ge, hp.le⟩⟩,
      isOfType_capHandle, isOfType_capDisc⟩
  rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · exact isSeparatingCurveOfType_comm.1 key

end Surface

end
