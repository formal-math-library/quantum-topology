import Canon.Other.Proofs.Lemmas.Knot.Framing.BlowUpSliced
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SigmaInvariance
import Canon.Other.Proofs.Lemmas.LinearAlgebra.GaussSum.Parity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.KinkedCircle
import Canon.Other.Proofs.QuantumInvariant.Hennings.Integral

/-!
# The normalised Hennings evaluation under Kirby moves

Both a blow-up and the normalising factor change the Hennings evaluation by the value of a kinked
circle. So if band slides keep the evaluation, the normalised evaluation is kept by Kirby moves.

## Main result

* `Canon.SpatialFramedLink.IsKirbyEquivalent.henningsEvaluation_eq_of_slide`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open SlicedTangle

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H} {hv : IsRibbonElement R v} {χ : H →ₗ[k] k}

/-- Two diagrams of one framed link have one evaluation by an ad-invariant left integral. -/
theorem adInvariantEvaluation_eq_of_toUnorientedDiagram (hχ : IsLeftIntegral χ)
    (had : IsAdInvariant χ) {L : SpatialFramedLink}
    {d d' : SlicedTangle Unit (NoCoupon Unit) [] []}
    (hd : d.linkDiagram.toUnorientedDiagram.RepresentsFramed L)
    (hd' : d'.linkDiagram.toUnorientedDiagram.RepresentsFramed L) :
    adInvariantEvaluation hv χ had d = adInvariantEvaluation hv χ had d' := by
  obtain ⟨r, hr⟩ := exists_representsFramed_reverseComponents hd
  obtain ⟨r', hr'⟩ := exists_representsFramed_reverseComponents hd'
  exact adInvariantEvaluation_eq_of_representsFramed hv had (hv.apply_antipode hχ had) hr hr'

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- If the evaluation by an ad-invariant left integral `χ`, with `χ(v)` and `χ(v⁻¹)` invertible,
is kept by band slides, the normalised evaluation is kept by Kirby equivalence. -/
theorem IsKirbyEquivalent.henningsEvaluation_eq_of_slide (h : L.IsKirbyEquivalent L')
    (hχ : IsHenningsIntegral hv χ)
    (hslide : ∀ A B : SpatialFramedLink, A.IsBandSlide B →
      ∀ d d' : SlicedTangle Unit (NoCoupon Unit) [] [],
        d.linkDiagram.toUnorientedDiagram.RepresentsFramed A →
        d'.linkDiagram.toUnorientedDiagram.RepresentsFramed B →
        adInvariantEvaluation hv χ hχ.1 d = adInvariantEvaluation hv χ hχ.1 d')
    {d d' : SlicedTangle Unit (NoCoupon Unit) [] []}
    (hd : d.linkDiagram.toUnorientedDiagram.RepresentsFramed L)
    (hd' : d'.linkDiagram.toUnorientedDiagram.RepresentsFramed L') :
    adInvariantEvaluation hv χ hχ.1 d * henningsNormalisation hv χ L' =
      adInvariantEvaluation hv χ hχ.1 d' * henningsNormalisation hv χ L := by
  have eval : ∀ {C : SpatialFramedLink} {x y : SlicedTangle Unit (NoCoupon Unit) [] []},
      x.linkDiagram.toUnorientedDiagram.RepresentsFramed C →
      y.linkDiagram.toUnorientedDiagram.RepresentsFramed C →
      adInvariantEvaluation hv χ hχ.1 x = adInvariantEvaluation hv χ hχ.1 y :=
    adInvariantEvaluation_eq_of_toUnorientedDiagram hχ.2.1 hχ.1
  have blowUp : ∀ {P Q : SpatialFramedLink}, P.IsBlowUp Q →
      ∀ {x y : SlicedTangle Unit (NoCoupon Unit) [] []},
      x.linkDiagram.toUnorientedDiagram.RepresentsFramed P →
      y.linkDiagram.toUnorientedDiagram.RepresentsFramed Q →
      adInvariantEvaluation hv χ hχ.1 x * henningsNormalisation hv χ Q =
        adInvariantEvaluation hv χ hχ.1 y * henningsNormalisation hv χ P := by
    rintro P Q ⟨A, B, ha, hab, hb⟩ x y hx hy
    obtain ⟨pos, hB, hp, hn⟩ := hab.exists_sliced_diagram (hx.of_isIsotopicUnoriented ha)
    rw [← eval (hB.of_isIsotopicUnoriented hb) hy, adInvariantEvaluation_comp_kinkCircle,
      henningsNormalisation, henningsNormalisation, hb.sigma_eq.1, hb.sigma_eq.2, hp, hn,
      ha.sigma_eq.1, ha.sigma_eq.2]
    cases pos <;> simp [pow_succ] <;> ring
  induction h generalizing d d' with
  | rel P Q hPQ =>
    rcases hPQ with h | h | h | ⟨A, B, ha, hab, hb⟩
    · rw [eval (hd.of_isIsotopicUnoriented h) hd', henningsNormalisation, henningsNormalisation,
        h.sigma_eq.1, h.sigma_eq.2]
    · exact blowUp h hd hd'
    · exact (blowUp h hd' hd).symm
    · rw [hslide A B hab d d' (hd.of_isIsotopicUnoriented ha)
          (hd'.of_isIsotopicUnoriented hb.symm), henningsNormalisation, henningsNormalisation,
        hb.sigma_eq.1, hb.sigma_eq.2, hab.sigma_eq.1, hab.sigma_eq.2, ha.sigma_eq.1,
        ha.sigma_eq.2]
  | refl P => rw [eval hd hd']
  | symm P Q _ ih => exact (ih hd' hd).symm
  | trans P Q S _ _ ih₁ ih₂ =>
    obtain ⟨n, T, hT⟩ := Q.exists_bottomTangle
    have h₁ := ih₁ hd hT
    have h₂ := ih₂ hT hd'
    have hne : henningsNormalisation hv χ Q ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hχ.2.2.2.ne_zero) (pow_ne_zero _ hχ.2.2.1.ne_zero)
    refine mul_right_cancel₀ hne ?_
    calc _ = adInvariantEvaluation hv χ hχ.1 d * henningsNormalisation hv χ Q *
          henningsNormalisation hv χ S := by ring
      _ = adInvariantEvaluation hv χ hχ.1 (T.framedClosure 0) * henningsNormalisation hv χ S *
          henningsNormalisation hv χ P := by rw [h₁]; ring
      _ = _ := by rw [h₂]; ring

end SpatialFramedLink

end Canon

end
