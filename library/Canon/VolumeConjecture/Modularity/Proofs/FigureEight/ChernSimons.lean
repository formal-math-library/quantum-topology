/-
The Chern–Simons invariant and the volume of the complement of the figure-eight knot.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FigureEight.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Reversal
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant

/-!
# The Chern–Simons invariant and the volume of the figure-eight knot complement

The complement is the certified gluing of `VolumeConjecture.Expansion.FourOne`, whose signed sum
of Rogers values is `i` times the volume: so the Chern–Simons invariant is zero for both
orientations, and the volume is the imaginary part of that sum.

## Main results

* `VolumeConjecture.ModularityAux.FigureEight.isChernSimonsInvariant_zero`
* `VolumeConjecture.ModularityAux.FigureEight.volume_toReal_eq`
-/

noncomputable section

open scoped Manifold ContDiff Real
open Complex Metric Hyperbolic

namespace VolumeConjecture.ModularityAux.FigureEight

open Expansion

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The logarithmic parameters of the flattenings, in the half logarithms of the squared
determinants. -/
theorem logParam_flattening_halfLogDet (i : Fin 2) :
    let l := halfLogDet (orderedVertices (FourOne.gluingData.gluing (exp (π * I / 3)))
      (fun i => (GluingData.rankPerm FourOne.rank i).symm) i)
    (FourOne.flattening i).logParam 0 = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧
      (FourOne.flattening i).logParam 1 = l 0 2 + l 1 3 - l 0 1 - l 2 3 :=
  FourOne.logParam_flattening i

/-- The signed sum of the Rogers values, with the signs of the order. -/
theorem sum_rogersTerm_eq :
    ∑ i, (if ![true, false] i then -1 else 1 : ℂ) * rogersTerm (FourOne.flattening i) =
      (figureEightVolume 0 : ℝ) * I := by
  rw [← FourOne.sum_rogersTerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FourOne.cellSign_orderedVertices]
  fin_cases i <;> simp

/-- **The Chern–Simons invariant of the figure-eight knot complement is zero**, for each of its
orientations. -/
theorem isChernSimonsInvariant_zero (hK : K.IsotopicB Knot.figureEight.toSphere)
    (oU : Manifold.Orientation (𝓡 3) ↥K.complement) : IsChernSimonsInvariant oU 0 := by
  obtain ⟨e⟩ := FourOne.nonempty_homeomorph_gluing
  obtain ⟨o₀, ho₀⟩ := exists_preserves_subtype_val (K := Knot.figureEight.toSphere)
  have h₀ : IsChernSimonsInvariant o₀ 0 := by
    have h := SmallKnots.isChernSimonsInvariant_of_closure FourOne.gluingData_isValid
      FourOne.isRoot_exp FourOne.holonomyData_isValid FourOne.orderTest
      logParam_flattening_halfLogDet FourOne.isClosure_word e ho₀
    rw [sum_rogersTerm_eq] at h
    simpa using h
  obtain ⟨g, hgo, hg⟩ := exists_diffeomorph_of_isotopicB hK.symm
  obtain ⟨φ, hφ⟩ := exists_complement_diffeomorph g hg
  have key : ∀ o : Manifold.Orientation (𝓡 3) ↥K.complement,
      o.Preserves (Manifold.sphereOrientation 3) Subtype.val → IsChernSimonsInvariant o 0 :=
    fun o ho => isChernSimonsInvariant_of_preserves φ (preserves_complement hgo hφ ho₀ ho) h₀
  obtain ⟨o, ho⟩ := exists_preserves_subtype_val (K := K)
  obtain ⟨⟨S, -⟩, -⟩ := SmallKnots.isHyperbolic_and_volume_of_gluing FourOne.gluingData_isValid
    FourOne.isRoot_exp e
  have : PreconnectedSpace ↥K.complement :=
    (φ.toHomeomorph.surjective.comp S.homeomorph.symm.surjective).denseRange.preconnectedSpace
      (φ.toHomeomorph.continuous.comp S.homeomorph.symm.continuous)
  rcases oU.forall_preservesAt_or_forall_neg (Manifold.sphereOrientation 3)
    (f := (Subtype.val : ↥K.complement → _)) (n := ∞) (by simp) isPreconnected_univ
    (fun x _ => Manifold.isLocalDiffeomorph_subtype_val K.complement x) with h | h
  · exact key oU fun x => h x trivial
  · have h' : (-oU).Preserves (Manifold.sphereOrientation 3) Subtype.val := by
      rw [← Manifold.Orientation.preserves_neg_neg_iff, Manifold.Orientation.neg_neg]
      exact fun x => h x trivial
    simpa [Manifold.Orientation.neg_neg] using isChernSimonsInvariant_neg (key (-oU) h')

/-- The volume of the complement of the figure-eight knot. -/
theorem volume_toReal_eq (hK : K.IsotopicB Knot.figureEight.toSphere) :
    (Hyperbolic.volume ↥K.complement).toReal = figureEightVolume 0 := by
  obtain ⟨e⟩ := FourOne.nonempty_homeomorph_gluing
  obtain ⟨g, -, hg⟩ := exists_diffeomorph_of_isotopicB hK.symm
  obtain ⟨φ, -⟩ := exists_complement_diffeomorph g hg
  rw [← show Hyperbolic.volume ↥Knot.figureEight.toSphere.complement =
      Hyperbolic.volume ↥K.complement from
      (CompleteStructure.iInf_volume_congr φ.toHomeomorph),
    (SmallKnots.isHyperbolic_and_volume_of_gluing FourOne.gluingData_isValid FourOne.isRoot_exp
      e).2,
    ← GluingData.im_sum_rogersTerm FourOne.gluingData_isValid FourOne.isRoot_exp
      FourOne.orderTest logParam_flattening_halfLogDet, sum_rogersTerm_eq]
  simp

end VolumeConjecture.ModularityAux.FigureEight

end
