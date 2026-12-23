/-
Tests for `Canon.Published3.Surface.CurveAction`.
-/
import Canon.Published3.Surface.CurveAction
import Canon.Lemmas.Surface.SmoothLoop
import Canon.Surface.CurveClass

/-!
# Tests for the action of homeomorphisms on simple closed curves

* The value: a curve goes to its image, so a composite acts by acting twice.
* The case of the source: diffeomorphisms that preserve the punctures send smooth curves to
  smooth curves.
* The other notion in the library: on isotopy classes of curves the action is
  `Surface.CurveClass.map`.
* Examples: in the plane with the punctures `1` and `-1`, the half-turn about `0` exchanges the
  small circles around the two punctures; a curve through a puncture is no curve of the punctured
  surface, and a translation that moves the puncture `0` can push a curve onto it.
* Only the identity of the plane preserves every simple closed curve.
-/

namespace Published3.CurveActionSanity

open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S]

/-- A homeomorphism that preserves the punctures sends a curve to its image. -/
theorem curveAction_apply_coe (P : Set S) (f : Homeomorph.preserving P) (C : PuncturedCurve P) :
    (curveAction P f C : Set S) = (f : S ≃ₜ S) '' C :=
  rfl

/-- A composite of homeomorphisms acts by first applying the right factor. -/
theorem curveAction_mul_apply (P : Set S) (f g : Homeomorph.preserving P) (C : PuncturedCurve P) :
    curveAction P (f * g) C = curveAction P f (curveAction P g C) := by
  rw [map_mul]
  rfl

/-- A diffeomorphism that preserves the punctures and fixes the boundary sends the smooth simple
closed curves of the punctured surface to smooth simple closed curves. -/
theorem isSmoothLoop_curveAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] (o : Manifold.Orientation I M) (P : Set M)
    (f : Surface.diffeoGroup o P) (C : PuncturedCurve P) :
    Surface.IsSmoothLoop I (curveAction P ⟨f, f.2.2⟩ C : Set M) ↔
      Surface.IsSmoothLoop I (C : Set M) :=
  Surface.isSmoothLoop_image_diffeomorph_iff
    { toEquiv := (f : M ≃ₜ M).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup f.2
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup f.2 }

/-- Without punctures, the isotopy class of the image of a curve is the image of its class. -/
theorem mk_curveAction (f : Homeomorph.preserving (∅ : Set S)) (C : PuncturedCurve (∅ : Set S)) :
    Surface.CurveClass.mk (curveAction ∅ f C : Set S) (curveAction ∅ f C).2.1 =
      Surface.CurveClass.map (f : S ≃ₜ S) (Surface.CurveClass.mk C C.2.1) :=
  rfl

/-- The half-turn of the plane about `0` preserves the set of the punctures `1` and `-1`. -/
theorem neg_mem_preserving :
    Homeomorph.neg ℂ ∈ Homeomorph.preserving ({1, -1} : Set ℂ) := by
  show (fun z : ℂ => -z) '' {1, -1} = {1, -1}
  rw [Set.image_pair, neg_neg, Set.pair_comm]

/-- The circle of radius `1 / 2` around the puncture `c`, where `c` is `1` or `-1`, misses both
punctures. -/
theorem disjoint_sphere_half {c : ℂ} (hc : c = 1 ∨ c = -1) :
    Disjoint (Metric.sphere c (1 / 2)) ({1, -1} : Set ℂ) := by
  rw [Set.disjoint_right]
  rintro z (rfl | rfl) hz <;> rcases hc with rfl | rfl <;>
    · rw [mem_sphere_iff_norm] at hz
      norm_num at hz

/-- In the plane with the punctures `1` and `-1`, the half-turn about `0` sends the small circle
around the puncture `1` to the small circle around the puncture `-1`. -/
theorem curveAction_neg_sphere :
    curveAction {1, -1} ⟨Homeomorph.neg ℂ, neg_mem_preserving⟩
        ⟨Metric.sphere 1 (1 / 2), Surface.isSimpleClosedCurve_sphere 1 (by norm_num),
          disjoint_sphere_half (Or.inl rfl)⟩ =
      ⟨Metric.sphere (-1) (1 / 2), Surface.isSimpleClosedCurve_sphere (-1) (by norm_num),
        disjoint_sphere_half (Or.inr rfl)⟩ := by
  refine Subtype.ext ?_
  show (fun z : ℂ => -z) '' Metric.sphere 1 (1 / 2) = Metric.sphere (-1) (1 / 2)
  ext z
  rw [Set.image_neg_eq_neg, Set.mem_neg, mem_sphere_iff_norm, mem_sphere_iff_norm, ← norm_neg]
  congr! 2
  ring

/-- The unit circle passes through the puncture `1`: it is no curve of the plane punctured
there. -/
theorem not_exists_puncturedCurve_unit_circle :
    ¬ ∃ C : PuncturedCurve ({1} : Set ℂ), (C : Set ℂ) = Metric.sphere 0 1 := by
  rintro ⟨C, hC⟩
  have h : (1 : ℂ) ∈ (C : Set ℂ) := by
    rw [hC]
    simp
  exact Set.disjoint_left.1 C.2.2 h rfl

/-- When every point of the plane but one is a puncture, no simple closed curve is left. -/
theorem isEmpty_puncturedCurve_compl : IsEmpty (PuncturedCurve ({0}ᶜ : Set ℂ)) :=
  ⟨fun C => C.2.1.infinite ((Set.finite_singleton 0).subset
    (Set.disjoint_compl_right_iff_subset.1 C.2.2))⟩

/-- The punctures have to be preserved: the translation by `1` sends the unit circle, a curve of
the plane punctured at `0`, to a circle through `0`. -/
theorem not_disjoint_image_add_one :
    Disjoint (Metric.sphere (0 : ℂ) 1) {0} ∧
      ¬ Disjoint (Homeomorph.addRight (1 : ℂ) '' Metric.sphere (0 : ℂ) 1) {0} := by
  refine ⟨by simp, fun h => Set.disjoint_left.1 h ⟨-1, by simp, by simp⟩ rfl⟩

/-- Only the identity of the plane preserves every simple closed curve: a point is the only common
point of two circles that touch there. -/
theorem curveAction_plane_injective : Function.Injective (curveAction (∅ : Set ℂ)) := by
  rw [injective_iff_map_eq_one]
  intro f hf
  have key : ∀ (c : ℂ) (z : ℂ), z ∈ Metric.sphere c 1 → (f : ℂ ≃ₜ ℂ) z ∈ Metric.sphere c 1 := by
    intro c z hz
    have h := congrArg Subtype.val (DFunLike.congr_fun hf
      ⟨Metric.sphere c 1, Surface.isSimpleClosedCurve_sphere c one_pos, Set.disjoint_empty _⟩)
    exact h.subset ⟨z, hz, rfl⟩
  refine Subtype.ext (Homeomorph.ext fun z => ?_)
  have h1 := key (z + 1) z (by simp)
  have h2 := key (z - 1) z (by simp)
  rw [mem_sphere_iff_norm] at h1 h2
  have h := parallelogram_law_with_norm ℝ ((f : ℂ ≃ₜ ℂ) z - z) 1
  rw [show (f : ℂ ≃ₜ ℂ) z - z + 1 = (f : ℂ ≃ₜ ℂ) z - (z - 1) by ring,
    show (f : ℂ ≃ₜ ℂ) z - z - 1 = (f : ℂ ≃ₜ ℂ) z - (z + 1) by ring, h1, h2, norm_one] at h
  have h0 : ‖(f : ℂ ≃ₜ ℂ) z - z‖ = 0 := mul_self_eq_zero.1 (by linarith)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end Published3.CurveActionSanity
