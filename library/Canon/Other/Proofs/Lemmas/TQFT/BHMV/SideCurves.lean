import Canon.Other.Proofs.Lemmas.Manifold.Circle.Classification
import Canon.Other.Proofs.Lemmas.Skein.Curve.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CurveAnnihilation
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalSliceSide
import Mathlib.GroupTheory.OrderOfElement

/-!
# The curves right of the chord act from the punctured surface

A curve of the standard surface of genus `g + 1` right of the first chord is the image of a curve of
the surface of genus `g` without a point, so on a part of the state space kept by that surface the
polynomials in its operator are in the coloured side action, and its twist polynomial has there
finite order. The curves over the further chords and across the further holes are such curves.

## Main results

* `Canon.StandardSurface.exists_preimage_sideEmbedding`: curves right of the chord come from the
  punctured surface;
* `Canon.BHMVPlanar.restrict_aeval_mem_range_colouredSideAction`: so do their polynomials;
* `Canon.BHMVPlanar.isOfFinOrder_restrict_twistPolynomial`: their twists have finite order.
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace StandardSurface

open HandlebodyProfile RegularFunction QuantumRep

variable {g i k : ℕ}

/-- A curve right of the first chord is the image of a curve of the punctured surface. -/
theorem exists_preimage_sideEmbedding (hg : 0 < g)
    (κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1))) (hκ : ∀ p ∈ κ.range, 9 / 2 < incl p 0) :
    ∃ δ : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g))),
      ∀ t, sideEmbedding g (δ t) = κ t :=
  SimpleClosedCurve.exists_preimage
    (isLocalDiffeomorph_of_bijective_mfderiv (contMDiff_sideEmbedding hg) fun p =>
      bijective_differential_sideEmbedding hg p)
    (injective_sideEmbedding hg) κ (by rw [range_sideEmbedding hg]; exact hκ)

/-- The curves over the further chords are right of the first. -/
theorem lt_incl_chordCurve (hi : i < g) (h0 : 0 < i) :
    ∀ p ∈ (chordCurve g hi).range, 9 / 2 < incl p 0 := by
  intro p hp
  rw [range_chordCurve] at hp
  rw [show incl p 0 = chordAbscissa i from hp, chordAbscissa]
  have : (0 : ℝ) < i := by exact_mod_cast h0
  linarith

/-- The curves across the further holes are right of the first chord. -/
theorem lt_incl_arcCurve (s : Bool) (hk : k < g) (h0 : 0 < k) :
    ∀ p ∈ (arcCurve g s hk).range, 9 / 2 < incl p 0 := by
  rintro _ ⟨θ, rfl⟩
  rw [show incl (arcCurve g s hk θ) 0 = _ from (arcBand_coord hk s (θ, 0)).1]
  have : (1 : ℝ) ≤ k := by exact_mod_cast h0
  simp [arcAbscissa, holeAbscissa]
  linarith

end StandardSurface

namespace BHMVPlanar

open StandardSurface QuantumRep HandlebodyProfile RegularFunction

section Ring

variable {R : Type*} [CommRing R] {A : Rˣ} {g : ℕ} (hg : 0 < g)
  {c : ↥((({base g} : Finset (Surface g))) : Set (Surface g)) → suTwoColours (orderOf (A ^ 4))}
  {W : Submodule R (bhmvStateSpace R A [g + 1])}
  (hW : ∀ y, ∀ v ∈ W, sideRepresentation (G := StandardCollar.surface (g + 1)) R A
    (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
    (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg) y v ∈ W)
  (hc : ∀ (p : ↥((({base g} : Finset (Surface g))) : Set (Surface g)))
    (γ : SimpleClosedCurve (𝓡 2) (puncturedOpens ({base g} : Finset (Surface g)))),
    γ.IsPeripheralAt (p : Surface g) → ∀ v ∈ W,
      sideRepresentation (G := StandardCollar.surface (g + 1)) R A
        (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
        (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg)
        (SkeinAlgebra.mk _ R A γ.flatLift) v = meridianEigenvalue A (c p) • v)
  {κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1))} (hκ : ∀ p ∈ κ.range, 9 / 2 < incl p 0)
include hW hκ

omit hW in
/-- A curve right of the chord acts as a curve of the punctured surface, and so do polynomials in
it. -/
theorem exists_sideRepresentation_eq_aeval (P : R[X]) :
    ∃ y, sideRepresentation (G := StandardCollar.surface (g + 1)) R A
      (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
      (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg) y =
      aeval (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ R A κ.flatLift)) P := by
  obtain ⟨δ, hδ⟩ := exists_preimage_sideEmbedding hg κ hκ
  refine ⟨aeval (SkeinAlgebra.mk _ R A δ.flatLift) P, (aeval_algHom_apply _ _ _).symm.trans ?_⟩
  congr 2
  exact congrArg (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1)))
    (SkeinAlgebra.map_mk_flatLift R A (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
      (isOrientationPreserving_sideEmbedding hg) δ κ fun t => (hδ t).symm)

/-- A polynomial in the operator of a curve right of the chord keeps the part. -/
theorem aeval_flatLift_mem (P : R[X]) : ∀ v ∈ W,
    aeval (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ R A κ.flatLift)) P v ∈ W := by
  obtain ⟨y, hy⟩ := exists_sideRepresentation_eq_aeval hg hκ P
  intro v hv
  exact LinearMap.congr_fun hy v ▸ hW y v hv

/-- A polynomial in the operator of a curve right of the chord is on the part in the coloured side
action. -/
theorem restrict_aeval_mem_range_colouredSideAction (P : R[X]) :
    (aeval (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
        (SkeinAlgebra.mk _ R A κ.flatLift)) P).restrict (aeval_flatLift_mem hg hW hκ P) ∈
      Set.range (colouredSideAction hW hc) := by
  obtain ⟨y, hy⟩ := exists_sideRepresentation_eq_aeval hg hκ P
  exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ y),
    LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hy v)⟩

/-- What commutes with the coloured side action commutes with these polynomials. -/
theorem commute_restrict_aeval {Z : Module.End R W}
    (hZ : ∀ x, Commute Z (colouredSideAction hW hc x)) (P : R[X]) :
    Commute Z ((aeval (bhmvRepresentation R A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ R A κ.flatLift)) P).restrict (aeval_flatLift_mem hg hW hκ P)) := by
  obtain ⟨x, hx⟩ := restrict_aeval_mem_range_colouredSideAction hg hW hc hκ P
  exact hx ▸ hZ x

end Ring

variable {K : Type*} [Field K] {A : Kˣ} {g r : ℕ} {W : Submodule K (bhmvStateSpace K A [g + 1])}

/-- The twist polynomial of a curve has finite order on each part that it keeps. -/
theorem isOfFinOrder_restrict_twistPolynomial (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r)
    (hrr : (r : K) ≠ 0) (κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1)))
    (hm : ∀ v ∈ W, aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ K A κ.flatLift)) (Skein.twistPolynomial A r) v ∈ W) :
    IsOfFinOrder ((aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
      (SkeinAlgebra.mk _ K A κ.flatLift)) (Skein.twistPolynomial A r)).restrict hm) := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨4 * r, by omega, LinearMap.ext fun v => Subtype.ext ?_⟩
  rw [Module.End.pow_restrict]
  simp only [LinearMap.coe_restrict_apply]
  rw [Skein.aeval_twistPolynomial_pow hA (by omega)
    (aeval_flatLift_colour_eq_zero hA hr hrr κ)]
  rfl

end BHMVPlanar

end Canon

end
