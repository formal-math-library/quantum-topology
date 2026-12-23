/-
Tests for the image of a link under an ambient isotopy.
-/
import Canon.Lemmas.Knot.TrefoilChiral
import Canon.Lemmas.Links3.Topology.AmbientIsotopy
import Canon.Published2.AmbientIsotopy.Basic.Sanity
import Canon.Published2.AmbientIsotopy.Operations.Sanity
import Canon.Published3.Knot.MovedLink

/-!
# Tests for `Published2.AmbientIsotopy.movedLink`

* The curves of the image and its set of points.
* Two links are ambient isotopic exactly when one is an image of the other.
* The image is isotopic to the link; the left-handed trefoil has no image that is right-handed.
* Images under the constant isotopy, under composites and under inverses.
* Example: the unit circle is carried to the unit circle in another plane.
-/

namespace Published2.MovedLinkSanity

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n : ℕ}

/-- The image of a link consists of the points at which the points of the link arrive. -/
theorem carrier_movedLink (ψ : AmbientIsotopy I M) (L : Knot.Link I M n) :
    (ψ.movedLink L).carrier = ψ.stage 1 '' L.carrier :=
  Knot.Link.carrier_mapDiffeo _ _

/-- Two links are ambient isotopic, component by component, exactly when the second is the image of
the first under an ambient isotopy. -/
theorem smoothAmbientIsotopic_iff_exists_movedLink [FiniteDimensional ℝ E] [I.Boundaryless]
    (L L' : Knot.Link I M n) :
    Knot.SmoothAmbientIsotopic I (fun p : Fin n × ℝ => L p.1 p.2) (fun p => L' p.1 p.2) ↔
      ∃ ψ : AmbientIsotopy I M, ψ.movedLink L = L' :=
  (AmbientIsotopySanity.smoothAmbientIsotopic_iff _ _).trans (exists_congr fun _ =>
    ⟨fun h => Knot.Link.ext fun i t => congrFun h (i, t), fun h => h ▸ rfl⟩)

/-- A link is isotopic to its images. -/
theorem isotopicB_movedLink (ψ : AmbientIsotopy I M) (L : Knot.Link I M n) :
    L.IsotopicB (ψ.movedLink L) := by
  refine ⟨fun u => L.mapDiffeo (ψ.stage u), fun i => ?_, ?_, rfl⟩
  · exact ψ.contMDiff_stage.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))
  · refine Knot.Link.ext fun i t => ?_
    change ψ.stage 0 (L i t) = L i t
    rw [ψ.stage_zero]
    rfl

/-- Non-example: no ambient isotopy carries the left-handed trefoil to the right-handed one. -/
theorem movedLink_leftTrefoil_ne
    (ψ : AmbientIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) :
    ψ.movedLink Knot.leftTrefoil ≠ Knot.rightTrefoil := fun h =>
  Knot.not_isotopic_leftTrefoil_rightTrefoil (h ▸ isotopicB_movedLink ψ _)

/-- The constant isotopy keeps every link, a composite of isotopies moves a link first by the first
one, and the inverse isotopy moves the link back. -/
theorem movedLink_refl_trans_symm (φ ψ : AmbientIsotopy I M) (L : Knot.Link I M n) :
    (AmbientIsotopy.refl I M).movedLink L = L ∧
      (φ.trans ψ).movedLink L = ψ.movedLink (φ.movedLink L) ∧
        ψ.symm.movedLink (ψ.movedLink L) = L :=
  ⟨rfl, Knot.Link.ext fun i t => AmbientIsotopyOperationsSanity.trans_stage φ ψ 1 (L i t),
    Knot.Link.mapDiffeo_mapDiffeo_symm _ _⟩

/-- Example: the translations with velocity `(0, 0, 2)` carry the unit circle of the plane `z = 0`
to the unit circle of the plane `z = 2`. -/
theorem movedLink_unknot (t : ℝ) :
    (AmbientIsotopy.translation id contDiff_id rfl !₂[(0 : ℝ), 0, 2]).movedLink Knot.unknot 0 t =
      !₂[Real.cos t, Real.sin t, 2] := by
  change Knot.unknotCurve t + id (1 : ℝ) • _ = _
  ext i
  fin_cases i <;> simp [Knot.unknotCurve]

end Published2.MovedLinkSanity
