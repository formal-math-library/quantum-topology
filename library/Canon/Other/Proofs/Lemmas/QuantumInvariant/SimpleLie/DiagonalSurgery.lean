import Canon.Other.Proofs.Lemmas.Knot.BottomTanglePresentation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyColourInvariance
import Canon.Other.Proofs.QuantumInvariant.WRT.SimpleLie

/-!
# The Kirby colour value of a bottom tangle with signs

A bottom tangle with zero linking matrix and a sign for each component presents a framed link
whose linking matrix is diagonal with these signs. So the number `τ(Ω)` of this link is the value
of the link with every component coloured by `Ω`, divided by one unknot value for each component,
that of the sign of the component. A handle slide colour does not see directions, so the value may
be read from any orientation that the diagram of the closure draws.

## Main results

* `Canon.BottomTangleDiagram.IsFramedPresentation.isKirbyColourValue`
* `Canon.BottomTangleDiagram.IsFramedPresentation.isLieWRTInvariant`
-/

noncomputable section

namespace Canon.BottomTangleDiagram

variable {n : ℕ} {T : BottomTangleDiagram n} {ε : Fin n → ℤˣ} {L F : SpatialFramedLink}

/-- The signs count the indices of inertia of the presented link. -/
theorem IsFramedPresentation.sigmaPos_eq_card
    (h : T.IsFramedPresentation (fun i => (ε i : ℤ)) L) :
    L.sigmaPos = (Finset.univ.filter fun i => ε i = 1).card ∧
      L.sigmaNeg = (Finset.univ.filter fun i => ε i = -1).card := by
  obtain ⟨-, ⟨L₀, h0, hL₀⟩, hL⟩ := h
  obtain ⟨hp, hm⟩ := sigmaPos_sigmaNeg_eq hL₀ h0 hL
  refine ⟨hp.trans (congrArg Finset.card (Finset.filter_congr fun i _ => ?_)),
    hm.trans (congrArg Finset.card (Finset.filter_congr fun i _ => ?_))⟩ <;>
    rcases Int.units_eq_one_or (ε i) with e | e <;> simp [e]

/-- A product over the components of numbers that depend on the signs only is the product of the
two numbers to the indices of inertia. -/
theorem IsFramedPresentation.prod_eq_pow {R : Type*} [CommMonoid R]
    (h : T.IsFramedPresentation (fun i => (ε i : ℤ)) L) (u : ℤˣ → R) :
    ∏ i, u (ε i) = u 1 ^ L.sigmaPos * u (-1) ^ L.sigmaNeg := by
  obtain ⟨hp, hm⟩ := h.sigmaPos_eq_card
  have hfilter : (Finset.univ.filter fun i => ¬ε i = 1) =
      Finset.univ.filter fun i => ε i = -1 :=
    Finset.filter_congr fun i _ => ⟨(Int.units_eq_one_or _).resolve_left, fun e => by simp [e]⟩
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => ε i = 1), hfilter,
    Finset.prod_eq_pow_card (b := u 1) (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
    Finset.prod_eq_pow_card (b := u (-1)) (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), hp, hm]

/-- A link drawn by the framed closure is, up to direction, every link that it presents. -/
theorem isIsotopicUnoriented_of_framedClosure {f : Fin n → ℤ}
    (hF : (T.framedClosure f).linkDiagram.RepresentsFramed F)
    (hL : (T.framedClosure f).linkDiagram.toUnorientedDiagram.RepresentsFramed L) :
    ∃ r, F.IsIsotopic (L.reverseComponents r) := by
  obtain ⟨r, hG⟩ := SlicedTangle.exists_representsFramed_reverseComponents hL
  obtain ⟨τ, hτ⟩ := T.exists_numbering_framedClosure hG
  obtain ⟨σ, ⟨e, ψ, c, hc, he⟩, hn⟩ := hτ f F hF
  refine ⟨r, e, SpatialFramedLink.isIsotopicVia_of_framingNumber_eq
    (G := L.reverseComponents r) e ψ c hc fun k => ?_⟩
  obtain ⟨i, rfl⟩ := σ.surjective k
  rw [he i]
  exact (sub_left_inj.1 (hn i)).symm

variable {I : Type*} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ} {Ω : CartanDatum.Colour I ℂ}

/-- If `x` times the unknot values of the signs is the value of the closure in the colour `Ω`,
then `x` is the number `τ(Ω)` of the presented link. -/
theorem IsFramedPresentation.isKirbyColourValue
    (h : T.IsFramedPresentation (fun i => (ε i : ℤ)) L) (hΩ : D.IsHandleSlideColour ζ Ω)
    {u : ℤˣ → ℂ} (hu : ∀ e : ℤˣ, u e ≠ 0 ∧ D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (e : ℤ))
      (fun _ => ()) (fun _ : Unit => Ω) (u e))
    (hF : (T.framedClosure fun i => (ε i : ℤ)).linkDiagram.RepresentsFramed F) {x : ℂ}
    (hx : D.IsLinkColourValue ζ F (fun _ => Ω) (x * ∏ i, u (ε i))) :
    L.IsKirbyColourValue D ζ Ω x := by
  obtain ⟨r, hr⟩ := isIsotopicUnoriented_of_framedClosure hF h.2.2
  obtain ⟨y, hy⟩ := CartanDatum.exists_isLinkColourValue hΩ.1.1 ζ L fun _ => Ω
  have e : y = x * ∏ i, u (ε i) := hΩ.2.1 L r y _ hy (hx.of_isIsotopic hr)
  have hne : (∏ i, u (ε i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hu _).1
  exact ⟨y, u, hy, hu, by rw [← h.prod_eq_pow u, e, mul_div_cancel_right₀ _ hne]⟩

/-- So, at a root of unity of `Z'_g`, `x` is the invariant of every manifold with this
presentation. -/
theorem IsFramedPresentation.isLieWRTInvariant
    (h : T.IsFramedPresentation (fun i => (ε i : ℤ)) L) {M : ClosedOrientedManifold 3}
    (hM : M.IsPresentedBy L) (hζ : D.IsWRTRoot ζ) {u : ℤˣ → ℂ}
    (hu : ∀ e : ℤˣ, u e ≠ 0 ∧ D.IsColourValue ζ (BraidGroup.σ (n := 2) 0 ^ (e : ℤ))
      (fun _ => ()) (fun _ : Unit => D.kirbyCandidate ζ) (u e))
    (hF : (T.framedClosure fun i => (ε i : ℤ)).linkDiagram.RepresentsFramed F) {x : ℂ}
    (hx : D.IsLinkColourValue ζ F (fun _ => D.kirbyCandidate ζ) (x * ∏ i, u (ε i))) :
    M.IsLieWRTInvariant D ζ x :=
  ⟨hζ, hζ.2.1.2, L, hM, h.isKirbyColourValue hζ.2.1.2.1 hu hF hx⟩

end Canon.BottomTangleDiagram

end
