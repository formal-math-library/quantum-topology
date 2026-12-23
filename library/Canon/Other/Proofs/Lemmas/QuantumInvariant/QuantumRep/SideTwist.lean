import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideTransport
import Canon.Other.Proofs.Lemmas.Skein.FlatLift
import Canon.Other.Proofs.Lemmas.Skein.Torus.HandleTwist
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTwist.Operator

/-!
# The twist operators follow the twists of the punctured surface

A diffeomorphism of a punctured surface that acts on its skeins as the twist along a band is
followed by every operator of the state space that carries the skeins of the closed surface as the
twist along a band of the same class as the image band. For the image of the core of a positive
band that bounds a meridian disc this is the twist polynomial in its operator, and the opposite
twist is followed by its inverse.

## Main results

* `Canon.QuantumRep.Intertwines.of_band`;
* `Canon.QuantumRep.Intertwines.of_disc`, `Canon.QuantumRep.Intertwines.of_disc_inv`.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff
namespace Canon.QuantumRep

open Skein.Torus (planeOrientation planeManifoldOrientation)

variable [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {o : ManifoldOrientation (𝓡 2) M} {P : Finset M}
  {G : ClosedOrientedManifold 2} {genera : List ℕ}
  {d : G.carrier × openUnitInterval → standardHandlebodyUnion genera}
  {e : puncturedOpens P → G.carrier}

section Ring

variable {R : Type*} [CommRing R] {A : Rˣ}
  {hd : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
    (standardHandlebodyOrientation genera) d}
  {he : ContMDiff (𝓡 2) (𝓡 2) ∞ e} {hei : Injective e}
  {heo : IsOrientationPreserving (o.restrict (puncturedOpens P)) G.orientation e}
  {W : Submodule R (bhmvStateSpace R A genera)}
  {f : markedDiffeomorphismGroup o (P : Set M)} {U : Module.End R (bhmvStateSpace R A genera)}

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- An operator that carries the skeins of the closed surface as the twist along a band of the
class of an image band follows a diffeomorphism that acts as the twist along the band. -/
theorem Intertwines.of_band {b : ℝ × ℝ → puncturedOpens P} (hb : IsAnnularBand (𝓡 2) b) {n : ℤ}
    (hfb : ∀ y, SkeinAlgebra.inducedMap R A (contMDiff_puncturedMap f) (injective_puncturedMap f)
        (isOrientationPreserving_puncturedMap f) y =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist hb n)
        (Band.twistHomeomorph hb n).injective
        (Band.isOrientationPreserving_twist (o.restrict (puncturedOpens P)) hb n) y)
    {b' : ℝ × ℝ → G.carrier} (hb' : IsAnnularBand (𝓡 2) b') (heb : IsAnnularBand (𝓡 2) (e ∘ b))
    (hclass : Band.twistClass G.orientation heb n = Band.twistClass G.orientation hb' n)
    (hU : ∀ z, U * bhmvRepresentation R A hd z =
      bhmvRepresentation R A hd (SkeinAlgebra.inducedMap R A (Band.contMDiff_twist hb' n)
        (Band.twistHomeomorph hb' n).injective
        (Band.isOrientationPreserving_twist G.orientation hb' n) z) * U)
    (hmaps : ∀ v ∈ W, U v ∈ W) : Intertwines hd he hei heo W f U where
  mapsTo := hmaps
  map_apply y v _ := by
    refine (LinearMap.congr_fun (hU (SkeinAlgebra.inducedMap R A he hei heo y)) v).trans ?_
    show bhmvRepresentation R A _ (skeinAction G.orientation R A
        (Band.twistClass G.orientation hb' n) (SkeinAlgebra.inducedMap R A he hei heo y)) _ =
      bhmvRepresentation R A _ (SkeinAlgebra.inducedMap R A he hei heo
        (SkeinAlgebra.inducedMap R A _ _ _ y)) _
    rw [hfb, ← hclass]
    have hti : Injective (Band.twist (e ∘ b) n) := (Band.twistHomeomorph heb n).injective
    have htb : Injective (Band.twist b n) := (Band.twistHomeomorph hb n).injective
    show bhmvRepresentation R A _ (SkeinAlgebra.inducedMap R A (Band.contMDiff_twist heb n)
        hti (Band.isOrientationPreserving_twist G.orientation heb n)
        (SkeinAlgebra.inducedMap R A he hei heo y)) _ =
      bhmvRepresentation R A _ (SkeinAlgebra.inducedMap R A he hei heo
        (SkeinAlgebra.inducedMap R A (Band.contMDiff_twist hb n) htb
          (Band.isOrientationPreserving_twist (o.restrict (puncturedOpens P)) hb n) y)) _
    rw [← SkeinAlgebra.map_map, ← SkeinAlgebra.map_map]
    simp only [show Band.twist (e ∘ b) n ∘ e = e ∘ Band.twist b n from
      funext fun x => (Band.comp_twist_of_injective hei hb heb n x).symm]

end Ring

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}
  {hd : IsBoundaryCollar (Skein.thickeningOrientation G.orientation)
    (standardHandlebodyOrientation genera) d}
  {he : ContMDiff (𝓡 2) (𝓡 2) ∞ e} {hei : Injective e}
  {heo : IsOrientationPreserving (o.restrict (puncturedOpens P)) G.orientation e}
  {W : Submodule K (bhmvStateSpace K A genera)}
  {f : markedDiffeomorphismGroup o (P : Set M)}
  {b : ℝ × ℝ → puncturedOpens P} (hb : IsAnnularBand (𝓡 2) b)
  (hbo : IsOrientationPreserving planeManifoldOrientation (o.restrict (puncturedOpens P)) b)
  {κ : SimpleClosedCurve (𝓡 2) G.carrier} (hκ : κ.range = range fun t => e (b (t, 0)))
  {D : openUnitDisc → standardHandlebodyUnion genera} (hD : IsMeridianDisc hd κ D)
  (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0)

include hb hbo hκ hD hA hr hrr he hei heo in
omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The image band is a positive band, and the powers of the twist polynomial in the curve with
the points of its core carry the skeins as its twists. -/
private theorem exists_band_operator :
    ∃ heb : IsAnnularBand (𝓡 2) (e ∘ b), ∀ z,
      aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
          (Skein.twistPolynomial A r) * bhmvRepresentation K A hd z =
        bhmvRepresentation K A hd (SkeinAlgebra.inducedMap K A (Band.contMDiff_twist heb 1)
          (Band.twistHomeomorph heb 1).injective
          (Band.isOrientationPreserving_twist G.orientation heb 1) z) *
        aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
          (Skein.twistPolynomial A r) ∧
      aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
          (Skein.twistPolynomial A r) ^ (4 * r - 1) * bhmvRepresentation K A hd z =
        bhmvRepresentation K A hd (SkeinAlgebra.inducedMap K A (Band.contMDiff_twist heb (-1))
          (Band.twistHomeomorph heb (-1)).injective
          (Band.isOrientationPreserving_twist G.orientation heb (-1)) z) *
        aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
          (Skein.twistPolynomial A r) ^ (4 * r - 1) := by
  have heb := hb.comp_of_injective he hei fun x => (heo x).bijective
  have hp : IsOrientationPreserving planeManifoldOrientation G.orientation (e ∘ b) :=
    heo.comp hbo (he.mdifferentiable (by simp)) (hb.contMDiff.mdifferentiable (by simp))
  obtain ⟨γ, hγ⟩ := heb.exists_coreCurve
  have hr' : κ.range = γ.range := hκ.trans (congrArg range (funext fun t => (hγ t).symm))
  have hD' : IsMeridianDisc hd γ D := by
    unfold IsMeridianDisc at hD ⊢
    rwa [← hr']
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ K A
    (SimpleClosedCurve.flatLift_isIsotopic_of_range_eq hr')]
  exact ⟨heb, fun z =>
    ⟨hD'.aeval_twistPolynomial_mul heb hp (fun t => (hγ t).symm) hA hr hrr z,
      hD'.aeval_twistPolynomial_pow_mul heb hp (fun t => (hγ t).symm) hA hr hrr z⟩⟩

include hb hbo hκ hD hA hr hrr in
omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- The twist polynomial in a disc curve with the points of the image of the core follows the
twist along the band. -/
theorem Intertwines.of_disc
    (hfb : ∀ y, SkeinAlgebra.inducedMap K A (contMDiff_puncturedMap f) (injective_puncturedMap f)
        (isOrientationPreserving_puncturedMap f) y =
      SkeinAlgebra.inducedMap K A (Band.contMDiff_twist hb 1)
        (Band.twistHomeomorph hb 1).injective
        (Band.isOrientationPreserving_twist (o.restrict (puncturedOpens P)) hb 1) y)
    (hmaps : ∀ v ∈ W, aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
      (Skein.twistPolynomial A r) v ∈ W) :
    Intertwines hd he hei heo W f
      (aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
        (Skein.twistPolynomial A r)) := by
  obtain ⟨heb, hU⟩ := exists_band_operator (he := he) (hei := hei) (heo := heo)
    hb hbo hκ hD hA hr hrr
  exact .of_band hb hfb heb heb rfl (fun z => (hU z).1) hmaps

include hb hbo hκ hD hA hr hrr in
omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Its inverse follows the opposite twist. -/
theorem Intertwines.of_disc_inv
    (hfb : ∀ y, SkeinAlgebra.inducedMap K A (contMDiff_puncturedMap f) (injective_puncturedMap f)
        (isOrientationPreserving_puncturedMap f) y =
      SkeinAlgebra.inducedMap K A (Band.contMDiff_twist hb (-1))
        (Band.twistHomeomorph hb (-1)).injective
        (Band.isOrientationPreserving_twist (o.restrict (puncturedOpens P)) hb (-1)) y)
    (hmaps : ∀ v ∈ W, aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
      (Skein.twistPolynomial A r) v ∈ W) :
    Intertwines hd he hei heo W f
      (aeval (bhmvRepresentation K A hd (SkeinAlgebra.mk _ K A κ.flatLift))
        (Skein.twistPolynomial A r) ^ (4 * r - 1)) := by
  obtain ⟨heb, hU⟩ := exists_band_operator (he := he) (hei := hei) (heo := heo)
    hb hbo hκ hD hA hr hrr
  exact .of_band hb hfb heb heb rfl (fun z => (hU z).2)
    (Module.End.pow_apply_mem_of_forall_mem (4 * r - 1) hmaps)

end Canon.QuantumRep

end
