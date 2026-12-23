import Canon.Kontsevich.FramedLink.Sanity
import Canon.Lemmas.Checks.Jacobi.CompletedChordSpace
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.Links2.WheeledKontsevich.LeggedPart
import Canon.Lemmas.Links2.WheeledKontsevich.Unknot
import Canon.Lemmas.Links2.WheeledKontsevich.WheelsOperator
import Canon.Published2.WheeledKontsevich

/-!
# Tests for the wheeled Kontsevich integral

* The wheeling operator of the wheels element gives back the symmetrized Kontsevich integral, so
  that the wheeled integral carries as much information as the Kontsevich integral.
* Isotopic knots with the same framing have the same wheeled integral.
* The unknot with framing zero has the value `⟨Ω, Ω⟩⁻¹ Ω`, which is not `Ω`.
* The framing `f` is seen in the term of degree one: it is `f / 2` times the strut minus `θ / 24`.
* The integral in the rational surgery formula is the integral of the wheeled Kontsevich integral.
-/

noncomputable section

namespace Published2.WheeledKontsevich.Sanity

open Jacobi GradedCompletion
open scoped Manifold

variable {K K' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The wheeling operator takes the wheeled integral to the series of open diagrams whose
symmetrization is the Kontsevich integral. -/
theorem wheelingOperator_wheeledIntegral
    {x : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk)}
    (hx : completedSymmetrization ℂ x = ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral K)) :
    FullOpenSpace.completedDiffOp ℂ
        ⟨FullOpenSpace.wheels ℂ, FullOpenSpace.wheels_mem_strutlessSeries ℂ⟩ (wheeledIntegral K) =
      GradedCompletion.map (FullOpenSpace.ofOpenAlgHom ℂ)
        (FullOpenSpace.ofOpenAlgHom_mem_degreePart ℂ) x := by
  rw [wheeledIntegral, completedDiffOp_wheels_inverse, ← hx]
  exact congrArg _ ((LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)).symm_apply_apply x)

/-- The wheeled integral carries just as much information as the Kontsevich integral. -/
theorem wheeledIntegral_eq_iff : wheeledIntegral K = wheeledIntegral K' ↔
    Kontsevich.framedLinkIntegral K = Kontsevich.framedLinkIntegral K' := by
  refine ⟨fun h => ?_, fun h => by rw [wheeledIntegral, wheeledIntegral, h]⟩
  obtain ⟨x, hx⟩ := (completedSymmetrization_bijective ℂ).2
    (ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral K))
  obtain ⟨x', hx'⟩ := (completedSymmetrization_bijective ℂ).2
    (ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral K'))
  refine (Checks.ChordSeries.ofCompletedChordSpace_bijective ℂ).1 ?_
  rw [← hx, ← hx']
  refine congrArg _ (GradedCompletion.ext fun d => Links.KnotSeries.ofOpen_injective ℂ ?_)
  exact congrArg (component (FullOpenSpace.degreePart ℂ) d)
    ((wheelingOperator_wheeledIntegral hx).symm.trans
      ((congrArg _ h).trans (wheelingOperator_wheeledIntegral hx')))

/-- Isotopic knots with the same framing have the same wheeled integral. -/
theorem wheeledIntegral_eq_of_isotopic (h : K.toLink.IsotopicB K'.toLink)
    (hf : K.framing = K'.framing) : wheeledIntegral K = wheeledIntegral K' :=
  wheeledIntegral_eq_iff.2 (Kontsevich.FramedLinkSanity.framedLinkIntegral_eq_of_isotopic K K' h hf)

/-- The unknot with framing zero has the value `⟨Ω, Ω⟩⁻¹ Ω`. -/
theorem wheeledIntegral_unknot {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsUnknot) :
    wheeledIntegral ⟨K, fun _ => 0⟩ *
        closedSeries ℂ (Aarhus.seriesPairing (FullOpenSpace.wheels ℂ) (FullOpenSpace.wheels ℂ)) =
      FullOpenSpace.wheels ℂ := by
  have hΩ := completedDiffOp_wheels ⟨GradedCompletion.exp (-FullOpenSpace.wheelSeries ℂ),
    FullOpenSpace.exp_neg_wheelSeries_mem_strutlessSeries ℂ⟩
    (FullOpenSpace.component_exp_neg_wheelSeries_mem ℂ)
  rw [← knotOpenIntegral_unknot hK] at hΩ
  rw [show wheeledIntegral ⟨K, fun _ => 0⟩ = _ from hΩ, knotOpenIntegral_unknot hK, mul_assoc,
    ← map_mul, seriesPairing_wheels_inverse_mul, map_one, mul_one]

/-- The value of the unknot with framing zero is not `Ω`: the wheeling operator does not fix the
wheels element. -/
theorem wheeledIntegral_unknot_ne {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsUnknot) : wheeledIntegral ⟨K, fun _ => 0⟩ ≠ FullOpenSpace.wheels ℂ := fun h => by
  have hu : IsUnit (FullOpenSpace.wheels ℂ) :=
    isUnit_of_component_zero_eq_one _ (FullOpenSpace.component_zero_wheels ℂ)
  have h1 := wheeledIntegral_unknot hK
  rw [h] at h1
  exact seriesPairing_wheels_ne_one.1 (closedSeries_injective ℂ
    ((hu.mul_left_cancel (h1.trans (mul_one _).symm)).trans (map_one _).symm))

/-- The term of degree one for a knot with framing `f` is `f / 2` times the strut minus `θ / 24`. -/
theorem component_one_wheeledIntegral (K : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    component (FullOpenSpace.degreePart ℂ) 1 (wheeledIntegral K) =
      ((K.framing 0 : ℂ) / 2) • (FullOpenSpace.of ℂ 0 2 OpenGraph.strut -
        (1 / 24 : ℂ) • FullOpenSpace.of ℂ 2 0 OpenGraph.theta) := by
  have hbij := symmetrizationAt_bijective_of_circle (k := ℂ) (s := ())
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.circle) ⟨Or.inl rfl, rfl⟩
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  obtain ⟨x, hx⟩ := (completedSymmetrization_bijective ℂ).2
    (ofCompletedChordSpace ℂ (Kontsevich.framedLinkIntegral K))
  have h1 := congrArg (component _ 1) hx
  rw [completedSymmetrization, component_mapL, component_ofCompletedChordSpace,
    Kontsevich.FramedLinkSanity.framedLinkIntegral_apply_one, map_smul, ofChordSpace_of_theta,
    ← symmetrizationAt_of_strut, ← map_smul] at h1
  refine component_one_completedDiffOp_inverse ℂ ?_
  rw [← hx, show (LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)).symm (completedSymmetrization ℂ x) = x from
    (LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)).symm_apply_apply x, component_map, hbij.1 h1, map_smul]
  congr 1
  refine (FullOpenSpace.ofOpen_of SmallDiagram.strut).trans
    ((FullOpenSpace.cls_eq_of _ (Equiv.equivOfIsEmpty Empty (Fin 0)) (Equiv.refl _)).trans ?_)
  refine congrArg _ (Diagram.ext fun x => ?_)
  rcases x with ⟨v, -⟩ | l
  · exact v.elim0
  · fin_cases l <;> rfl

/-- The formal integral of the rational surgery formula is that of the wheeled Kontsevich
integral. -/
theorem surgeryPairing_eq (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (p : ℕ) (q : ℤ) :
    Aarhus.surgeryPairing (Aarhus.knotOpenIntegral K) p q =
      Aarhus.seriesPairing (wheeledIntegral ⟨K, fun _ => 0⟩ * Aarhus.scaledWheels q.natAbs)
        (Aarhus.strutExponential (-(q : ℂ) / (2 * p))) :=
  rfl

end Published2.WheeledKontsevich.Sanity

end
