import Canon.Published2.KontsevichIntegral.LinkDiagrams
import Canon.Kontsevich.Combinatorial.Integral.Sanity
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.RingDraws
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Manifold3.SlamDunk.MeridianHopf

/-!
# Tests for the diagrams of the unknot and of the Hopf link

* The planar diagram presents the unknot with framing zero, and its combinatorial Kontsevich
  integral is `1`.
* The diagram of the Hopf link presents an unknot with a meridian, with both framings zero: in the
  3-sphere it is a pair of great circles of the Hopf fibration.
* Every link that is presented by the second diagram has linking number `1` or `-1`, according to
  the type of its crossings.
-/

namespace Published2.KontsevichIntegral.LinkDiagramsSanity

open scoped Manifold
open Kontsevich (ParenthesizedDiagram roundUnknot)
open Kontsevich.ParenthesizedDiagramSanity (ring draws_circle)

/-! ### The unknot -/

/-- The round circle that the planar diagram draws is an unknot. -/
theorem circleLink3_ring_isotopicB : (Kontsevich.circleLink3 ring).IsotopicB Knot.unknot := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))
  have he : 0 < (e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
    have h1 : ((e : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (1 / 2 : ℝ) • LinearMap.id := rfl
    rw [ContinuousLinearMap.det, h1, LinearMap.det_smul, LinearMap.det_id]
    positivity
  have h : Kontsevich.circleLink3 ring = (roundUnknot.mapEquiv e).translate !₂[1, 0, 1] := by
    refine Knot.Link.ext fun i t => ?_
    have h2 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
    have h3 : ring.circle i (t / (2 * Real.pi)) =
        (1 + 1 / 2 * Real.cos t, 0, 1 + 1 / 2 * Real.sin t) := by
      change TangleB.Curve.circle 1 1 (1 / 2) (t / (2 * Real.pi)) = _
      rw [TangleB.Curve.circle, h2]
    rw [Kontsevich.circleLink3_apply, h3, Kontsevich.ofBoxSpace_apply]
    change _ = (1 / 2 : ℝ) • Kontsevich.roundCurve t + !₂[1, 0, 1]
    ext j
    fin_cases j <;> simp [Kontsevich.roundCurve, add_comm]
  rw [h]
  exact ((Knot.Link.translate_isotopic _ _).trans
    (Knot.Link.isotopic_mapEquiv_of_det_pos _ e he)).trans
      Kontsevich.Invariance.unknot_isotopic_roundUnknot.symm

/-- The planar diagram presents the unknot with framing zero. -/
theorem presents_unknotDiagram : unknotDiagram.Presents ⟨Knot.unknot, fun _ => 0⟩ :=
  ⟨fun c => by rw [Subsingleton.elim c 0]; rfl, ring, Kontsevich.circleLink3 ring, draws_circle,
    fun _ _ => Kontsevich.ofBoxSpace_apply _, circleLink3_ring_isotopicB.symm⟩

/-- The combinatorial Kontsevich integral of the planar diagram is `1`: it carries no chords. -/
theorem combinatorialIntegral_unknotDiagram {R : Type*} [CommRing R] [Algebra ℚ R]
    (Φ : StrandChord.CompletedChordAlgebra R (Fin 3)) : unknotDiagram.combinatorialIntegral Φ = 1 :=
  Kontsevich.CombinatorialIntegralSanity.integral_circle Φ

/-- The planar diagram has one maximum, one minimum and no crossing. -/
theorem rows_unknotDiagram : unknotDiagram.rows = [[.max], [.min]] := rfl

/-! ### The Hopf link -/

/-- The two components cross each other twice, with signs of sum `2` or `-2`, and not themselves. -/
theorem writhe_hopfDiagram (b : Bool) : (∀ c, (hopfDiagram b).selfWrithe c = 0) ∧
    (hopfDiagram b).mixedWrithe 0 1 = if b then 2 else -2 := by
  revert b
  decide

/-- The diagram of the Hopf link arises from the planar diagram of the unknot by putting a ring
round its left side. -/
theorem isRingInsertion_hopfDiagram :
    unknotDiagram.IsRingInsertion 1 (.of () * .of ()) 0 (hopfDiagram true) where
  site :=
    { lt_length := by decide
      above_eq := rfl
      lt_leaves := by decide
      down := by decide }
  levels_eq := rfl
  dirs_eq := rfl
  walk_eq := by decide

/-- The diagram of the Hopf link presents, with both framings zero, an unknot with a meridian; in
the 3-sphere this link is a pair of great circles of the Hopf fibration. -/
theorem exists_presents_hopfDiagram :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      (hopfDiagram true).Presents ⟨L, fun _ => 0⟩ ∧ L.toSphere.IsotopicB Kirby.complexHopf := by
  obtain ⟨T, M, M', hT, hM, hm, hM'⟩ := isRingInsertion_hopfDiagram.exists_draws
    (i := 0) (by decide) draws_circle
  exact ⟨M', ⟨fun c => ((writhe_hopfDiagram true).1 c).symm, T, Kontsevich.circleLink3 T, hT,
      fun _ _ => Kontsevich.ofBoxSpace_apply _, hM'⟩,
    hm.isotopicB_complexHopf (hM.symm.trans circleLink3_ring_isotopicB)⟩

/-- Every link presented by the diagram of the Hopf link has framings zero, and linking number `1`
if the crossings are positive, and `-1` if they are negative. -/
theorem linkingNumber_of_presents_hopfDiagram (b : Bool)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) (h : (hopfDiagram b).Presents L) :
    (∀ c, L.framing c = 0) ∧ L.toLink.linkingNumber 0 1 = if b then 1 else -1 := by
  refine ⟨fun c => (h.1 c).trans ((writhe_hopfDiagram b).1 c), ?_⟩
  have h1 := h.mixedWrithe_eq_two_mul_linkingNumber (c := 0) (c' := 1) (by decide)
  rw [(writhe_hopfDiagram b).2] at h1
  split_ifs at h1 ⊢ <;> linarith

end Published2.KontsevichIntegral.LinkDiagramsSanity
