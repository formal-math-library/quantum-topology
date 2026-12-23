import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Region
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.OpenBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.BandSign
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HandlePush
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HoleRing
import Canon.Other.Proofs.QuantumInvariant.QuantumRep.Coloured

/-!
# The twists of the surface marked at its base point as twists along bands

The twists along the curves across the holes and about the holes fix the base point. On the surface
without it the former are the twists along positive bands, turned by the sign of the side, and the
latter act on skeins as the twist along the ring.

## Main definitions

* `Canon.StandardSurface.arcTwistMarked`, `Canon.StandardSurface.holeTwistMarked`: the twists as
  diffeomorphisms of the marked surface;
* `Canon.StandardSurface.puncturedArcBand`, `Canon.StandardSurface.puncturedRing`: the bands.

## Main results

* `Canon.StandardSurface.puncturedMap_arcTwistMarked`;
* `Canon.StandardSurface.inducedMap_holeTwistMarked`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction QuantumRep
open Skein.Torus (planeOrientation planeManifoldOrientation)

variable {g k : ℕ}

variable (g) in
/-- The twist across a hole as a diffeomorphism of the marked surface. -/
def arcTwistMarked (s : Bool) (hk : k < g) (n : ℤ) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)) :=
  ⟨(arcTwist g s hk n).toHomeomorph,
    ⟨(arcTwist g s hk n).contMDiff, (arcTwist g s hk n).symm.contMDiff⟩,
    isOrientationPreserving_arcTwist _ hk n, by simp [arcTwist_base]⟩

variable (g) in
/-- The twist about a hole as a diffeomorphism of the marked surface. -/
def holeTwistMarked (hk : k < g) (n : ℤ) :
    markedDiffeomorphismGroup (StandardCollar.orientation g)
      (({base g} : Finset (Surface g)) : Set (Surface g)) :=
  ⟨(twist g k.lt_succ_self hk n).toHomeomorph,
    ⟨(twist g k.lt_succ_self hk n).contMDiff, (twist g k.lt_succ_self hk n).symm.contMDiff⟩,
    isOrientationPreserving_of_eventuallyEq_id _ _
      (twist_eventuallyEq_id k.lt_succ_self hk n), by simp [twist_base]⟩

/-- The inverse twist across a hole. -/
theorem arcTwistMarked_inv (s : Bool) (hk : k < g) (n : ℤ) :
    (arcTwistMarked g s hk n)⁻¹ = arcTwistMarked g s hk (-n) :=
  Subtype.ext (Homeomorph.ext fun _ => rfl)

/-- The inverse twist about a hole. -/
theorem holeTwistMarked_inv (hk : k < g) (n : ℤ) :
    (holeTwistMarked g hk n)⁻¹ = holeTwistMarked g hk (-n) :=
  Subtype.ext (Homeomorph.ext fun _ => rfl)

variable (g) in
/-- The band across a hole, its sides in the positive order. -/
def signedArcBand (s : Bool) (k : ℕ) (q : ℝ × ℝ) : Surface g :=
  arcBand g k s (q.1, cond s q.2 (-q.2))

/-- It is a positive band. -/
theorem signedArcBand_spec (s : Bool) (hk : k < g) :
    IsAnnularBand (𝓡 2) (signedArcBand g s k) ∧
      IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g)
        (signedArcBand g s k) ∧
      ∀ n : ℤ, Band.twist (signedArcBand g s k) n = Band.twist (arcBand g k s) (cond s n (-n)) := by
  have hb := isAnnularBand_arcBand hk s
  cases s
  · exact ⟨Band.isAnnularBand_exchange_sides hb,
      hb.isOrientationPreserving_exchange_sides (isOrientationPreserving_arcBand_false hk),
      Band.twist_exchange_sides hb⟩
  · exact ⟨hb, isOrientationPreserving_arcBand_true hk, fun _ => rfl⟩

/-- The band misses the base point. -/
theorem signedArcBand_mem (s : Bool) (hk : k < g) (q : ℝ × ℝ) :
    signedArcBand g s k q ∈ puncturedOpens ({base g} : Finset (Surface g)) := fun h => by
  have h1 := (arcBand_coord hk s (q.1, cond s q.2 (-q.2))).2
  rw [show arcBand g k s (q.1, cond s q.2 (-q.2)) = base g by simpa [signedArcBand] using h] at h1
  simp at h1

variable (g) in
/-- The band in the surface without the base point. -/
def puncturedArcBand (s : Bool) (hk : k < g) (q : ℝ × ℝ) :
    puncturedOpens ({base g} : Finset (Surface g)) :=
  ⟨signedArcBand g s k q, signedArcBand_mem s hk q⟩

/-- It is a band. -/
theorem isAnnularBand_puncturedArcBand (s : Bool) (hk : k < g) :
    IsAnnularBand (𝓡 2) (puncturedArcBand g s hk) :=
  (signedArcBand_spec s hk).1.codRestrict fun _ => rfl

/-- It is positive. -/
theorem isOrientationPreserving_puncturedArcBand (s : Bool) (hk : k < g) :
    IsOrientationPreserving planeManifoldOrientation
      ((StandardCollar.orientation g).restrict (puncturedOpens ({base g} : Finset (Surface g))))
      (puncturedArcBand g s hk) := fun q =>
  PreservesOrientationAt.of_comp_left (g := Subtype.val)
    ((StandardCollar.orientation g).isOrientationPreserving_restrict _ _)
    ((signedArcBand_spec s hk).2.1 q)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    ((isAnnularBand_puncturedArcBand s hk).contMDiff.mdifferentiableAt (by simp))

/-- The twist across a hole is on the punctured surface the twist along the band, turned by the
sign of the side. -/
theorem puncturedMap_arcTwistMarked (s : Bool) (hk : k < g) (n : ℤ) :
    puncturedMap (arcTwistMarked g s hk n) =
      Band.twist (puncturedArcBand g s hk) (cond s n (-n)) := funext fun x => Subtype.ext <| by
  have h := (signedArcBand_spec s hk).2.2 (cond s n (-n))
  rw [show cond s (cond s n (-n)) (-cond s n (-n)) = n by cases s <;> simp] at h
  rw [Band.comp_twist_of_injective Subtype.val_injective (isAnnularBand_puncturedArcBand s hk)
    (signedArcBand_spec s hk).1]
  exact (congrFun h x.1).symm

/-- The ring misses the base point. -/
theorem holeRing_mem (hk : k < g) (q : ℝ × ℝ) :
    holeRing g k q ∈ puncturedOpens ({base g} : Finset (Surface g)) := fun h => by
  have h2 : incl (holeRing g k q) 2 = 0 := by
    rw [show holeRing g k q = base g by simpa using h]; simp
  simp [incl_holeRing hk] at h2
  exact absurd h2 (Real.sqrt_pos.2 (profile_ringPlane_pos hk q)).ne'

variable (g) in
/-- The ring in the surface without the base point. -/
def puncturedRing (hk : k < g) (q : ℝ × ℝ) : puncturedOpens ({base g} : Finset (Surface g)) :=
  ⟨holeRing g k q, holeRing_mem hk q⟩

/-- It is a band. -/
theorem isAnnularBand_puncturedRing (hk : k < g) : IsAnnularBand (𝓡 2) (puncturedRing g hk) :=
  (isAnnularBand_holeRing hk).codRestrict fun _ => rfl

/-- The twist about a hole acts on the skeins of the punctured surface as the twist along the
ring. -/
theorem inducedMap_holeTwistMarked (hk : k < g) (n : ℤ) {R : Type*} [CommRing R] (A : Rˣ)
    (x : SkeinAlgebra ((StandardCollar.orientation g).restrict
      (puncturedOpens ({base g} : Finset (Surface g)))) R A) :
    SkeinAlgebra.inducedMap R A (contMDiff_puncturedMap (holeTwistMarked g hk n))
        (injective_puncturedMap _) (isOrientationPreserving_puncturedMap _) x =
      SkeinAlgebra.inducedMap R A (Band.contMDiff_twist (isAnnularBand_puncturedRing hk) n)
        (Band.twistHomeomorph (isAnnularBand_puncturedRing hk) n).injective
        (Band.isOrientationPreserving_twist _ (isAnnularBand_puncturedRing hk) n) x := by
  refine inducedMap_slide_comp A (isAnnularBand_puncturedRing hk) (ρ := ringDefect n)
    ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_ringRadius.pow 2).sub contDiff_const).div_const _))).sub
        (contDiff_const.mul Band.contDiff_step))
    (fun _ hs => ringDefect_eq_zero n hs) _ _ _ _ _
    (Band.twistHomeomorph (isAnnularBand_puncturedRing hk) n).surjective _ (fun z => ?_) x
  refine Subtype.ext ((twist_eq_slide_holeRing hk n z.1).trans ?_)
  have he := isAnnularBand_puncturedRing hk
  rw [show Band.twist (holeRing g k) n z.1 = (Band.twist (puncturedRing g hk) n z).1 from
    (Band.comp_twist_of_injective Subtype.val_injective he (isAnnularBand_holeRing hk) n z).symm]
  show _ = (Band.slide (puncturedRing g hk) (ringDefect n)
    (Band.twist (puncturedRing g hk) n z)).1
  generalize Band.twist (puncturedRing g hk) n z = y
  by_cases hy : y ∈ range (puncturedRing g hk)
  · obtain ⟨q, hq⟩ := hy
    rw [← hq, Band.slide_apply he]
    exact Band.slide_apply (isAnnularBand_holeRing hk) _ q
  · rw [Band.slide_of_notMem hy, Band.slide_of_notMem]
    rintro ⟨q, hq⟩
    exact hy ⟨q, Subtype.ext hq⟩

end Canon.StandardSurface

end
