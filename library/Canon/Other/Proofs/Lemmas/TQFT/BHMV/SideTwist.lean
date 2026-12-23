import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.SideTwist
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscTwist.ArcDisc
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.Operator
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SideCurves
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.MarkedTwists
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideArcBand
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.SideArcs

/-!
# The twist operators beside the chord follow the twists of the marked surface

On each part of the state space of genus `g + 1` kept by the surface of genus `g` without a point
the twist polynomial in a disc curve with the points of the image of a curve across a hole follows
the twist across the hole by the sign of its side, so that of the curves across the second hole
follow those across the first. On the upper side the twist polynomial in the curve across each
further hole follows the twist across the hole before it. The twist polynomial in an operator
adding the longitude of the second hole follows the inverse twist about the first.

## Main results

* `Canon.BHMVPlanar.intertwines_arcTwist`, `Canon.BHMVPlanar.intertwines_arcTwist_zero`;
* `Canon.BHMVPlanar.intertwines_arcTwist_true`;
* `Canon.BHMVPlanar.intertwines_holeTwist_zero`.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace StandardSurface

open HandlebodyProfile RegularFunction QuantumRep

variable {g : ℕ}

/-- The heights of a band squeezed to the lower part of the ring, whose radii are below those of
the twist. -/
def lowerHeight (t : ℝ) : ℝ := -1 + Real.arctan t / Real.pi

/-- They are smooth and increasing and less than minus one half. -/
theorem lowerHeight_spec :
    ContDiff ℝ ∞ lowerHeight ∧ (∀ t, 0 < deriv lowerHeight t) ∧ ∀ t, lowerHeight t < -(1 / 2) := by
  refine ⟨contDiff_const.add (Real.contDiff_arctan.div_const _), fun t => ?_, fun t => ?_⟩
  · have h : HasDerivAt lowerHeight (1 / (1 + t ^ 2) / Real.pi) t :=
      ((Real.hasDerivAt_arctan t).div_const Real.pi).const_add (-1)
    rw [h.deriv]
    positivity
  · have : Real.arctan t / Real.pi < 1 / 2 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.arctan_lt_pi_div_two t]
    simp only [lowerHeight]
    linarith

/-- The embedding carries the lower part of the ring round the first hole to that round the
second. -/
theorem sideEmbedding_puncturedRing (hg : 0 < g) (q : ℝ × ℝ) :
    sideEmbedding g (puncturedRing g hg (Prod.map id lowerHeight q)) =
      holeRing (g + 1) 1 (Prod.map id lowerHeight q) := by
  set u := Prod.map id lowerHeight q
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hlt : ringRadius u.2 < 5 / 4 :=
    ringRadius_half.2 ▸ strictMono_ringRadius (lowerHeight_spec.2.2 q.2)
  have h1 := (ringRadius_mem u.2).1
  have hsq := sq_ringPlane 0 u
  rw [show holeAbscissa 0 = 3 by simp [holeAbscissa]] at hsq
  have hi : incl (puncturedRing g hg u).1 = _ := incl_holeRing hg u
  have hx : 153 / 100 ≤ (ringPlane 0 u).1 := by
    nlinarith [sq_nonneg (ringPlane 0 u).2, abs_le_of_sq_le_sq'
      (show ((ringPlane 0 u).1 - 3) ^ 2 ≤ (5 / 4) ^ 2 by nlinarith [sq_nonneg (ringPlane 0 u).2])
      (by norm_num)]
  have he := incl_sideEmbedding_of_le hg (puncturedRing g hg u)
    (by simp [hi]; nlinarith) (by simpa [hi] using hx)
  have hp : plane (sideEmbedding g (puncturedRing g hg u)) = ringPlane 1 u := by
    simp [plane, he, hi, ringPlane, holeAbscissa]
    norm_num
    ring
  rw [holeRing, ← hp, lift_plane]
  simp [he, hi, sign]

end StandardSurface

namespace BHMVPlanar

open StandardSurface QuantumRep HandlebodyProfile RegularFunction

variable {K : Type*} [Field K] {A : Kˣ} {g k r : ℕ} (hg : 0 < g)
  {W : Submodule K (bhmvStateSpace K A [g + 1])}
  (hW : ∀ y, ∀ v ∈ W, sideRepresentation (G := StandardCollar.surface (g + 1)) K A
    (StandardCollar.isBoundaryCollar (g + 1)) (contMDiff_sideEmbedding hg)
    (injective_sideEmbedding hg) (isOrientationPreserving_sideEmbedding hg) y v ∈ W)
  (hA : IsPrimitiveRoot A (4 * r)) (hr : 2 ≤ r) (hrr : (r : K) ≠ 0)
include hW hA hr hrr

/-- The twist polynomial in a disc curve with the points of the image of a curve across a hole
follows the twist across the hole by the sign of the side, and its inverse the opposite twist. -/
theorem intertwines_arcTwist (s : Bool) (hk : k < g)
    {κ : SimpleClosedCurve (𝓡 2) (Surface (g + 1))}
    (hκ : κ.range = range fun t => sideEmbedding g (puncturedArcBand g s hk (t, 0)))
    {d : openUnitDisc → standardHandlebodyUnion [g + 1]}
    (hd : IsMeridianDisc (StandardCollar.isBoundaryCollar (g + 1)) κ d) :
    Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (arcTwistMarked g s hk (cond s 1 (-1)))
        (aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A κ.flatLift)) (Skein.twistPolynomial A r)) ∧
      Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (arcTwistMarked g s hk (cond s (-1) 1))
        (aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A κ.flatLift)) (Skein.twistPolynomial A r) ^ (4 * r - 1)) := by
  have hm := aeval_flatLift_mem hg hW (κ := κ) (by
    rw [hκ]
    rintro _ ⟨t, rfl⟩
    exact (range_sideEmbedding hg).le ⟨_, rfl⟩) (Skein.twistPolynomial A r)
  have h : ∀ (n m : ℤ), cond s n (-n) = m → ∀ y,
      SkeinAlgebra.inducedMap K A (contMDiff_puncturedMap (arcTwistMarked g s hk n))
          (injective_puncturedMap _) (isOrientationPreserving_puncturedMap _) y =
        SkeinAlgebra.inducedMap K A (Band.contMDiff_twist (isAnnularBand_puncturedArcBand s hk) m)
          (Band.twistHomeomorph (isAnnularBand_puncturedArcBand s hk) m).injective
          (Band.isOrientationPreserving_twist _ (isAnnularBand_puncturedArcBand s hk) m) y := by
    rintro n m rfl y
    congr 2
    exact puncturedMap_arcTwistMarked s hk n
  exact ⟨.of_disc (isAnnularBand_puncturedArcBand s hk)
      (isOrientationPreserving_puncturedArcBand s hk) hκ hd hA hr hrr
      (h _ 1 (by cases s <;> rfl)) hm,
    .of_disc_inv (isAnnularBand_puncturedArcBand s hk)
      (isOrientationPreserving_puncturedArcBand s hk) hκ hd hA hr hrr
      (h _ (-1) (by cases s <;> rfl)) hm⟩

/-- The twist polynomials in the curves across the second hole follow the twists across the first
by the signs of their sides. -/
theorem intertwines_arcTwist_zero (s : Bool) :
    Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (arcTwistMarked g s hg (cond s 1 (-1)))
        (aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A (arcCurve (g + 1) s (Nat.succ_lt_succ hg)).flatLift))
          (Skein.twistPolynomial A r)) ∧
      Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (arcTwistMarked g s hg (cond s (-1) 1))
        (aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A (arcCurve (g + 1) s (Nat.succ_lt_succ hg)).flatLift))
          (Skein.twistPolynomial A r) ^ (4 * r - 1)) := by
  obtain ⟨d, hd⟩ := exists_isMeridianDisc_arcCurve s (Nat.succ_lt_succ hg)
  refine intertwines_arcTwist hg hW hA hr hrr s hg ?_ hd
  have e : ∀ t, (puncturedArcBand g s hg (t, 0)).1 = arcCurve g s hg t := fun t => by
    show arcBand g 0 s _ = arcBand g 0 s (t, 0)
    cases s <;> simp
  rw [range_arcCurve_one hg s fun t => e t ▸ (puncturedArcBand g s hg (t, 0)).2]
  exact congrArg range (funext fun t => congrArg (sideEmbedding g) (Subtype.ext (e t).symm))

/-- The twist polynomial in the curve across a further hole on the upper side follows the twist
across the hole before it, and its inverse the opposite twist. -/
theorem intertwines_arcTwist_true (hk : k < g) :
    Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (arcTwistMarked g true hk 1)
        (aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A (arcCurve (g + 1) true (Nat.succ_lt_succ hk)).flatLift))
          (Skein.twistPolynomial A r)) ∧
      Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (arcTwistMarked g true hk (-1))
        (aeval (bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.mk _ K A (arcCurve (g + 1) true (Nat.succ_lt_succ hk)).flatLift))
          (Skein.twistPolynomial A r) ^ (4 * r - 1)) := by
  have hk1 : k + 1 < g + 1 := Nat.succ_lt_succ hk
  obtain ⟨d, hd⟩ := exists_isMeridianDisc_arcCurve true hk1
  have hb := isHoleBand_sideEmbedding_arcBand hg hk
  have hp := isOrientationPreserving_arcBand_true hk1
  have hm := aeval_flatLift_mem hg hW (lt_incl_arcCurve true hk1 k.succ_pos)
    (Skein.twistPolynomial A r)
  have key : ∀ (n : ℤ) (U : Module.End K (bhmvStateSpace K A [g + 1])),
      (∀ z, U * bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1)) z =
        bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (SkeinAlgebra.inducedMap K A (Band.contMDiff_twist (isAnnularBand_arcBand hk1 true) n)
            (Band.twistHomeomorph (isAnnularBand_arcBand hk1 true) n).injective
            (Band.isOrientationPreserving_twist _ (isAnnularBand_arcBand hk1 true) n) z) * U) →
      (∀ v ∈ W, U v ∈ W) →
      Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (arcTwistMarked g true hk n) U :=
    fun n U hU hUm => .of_band (isAnnularBand_puncturedArcBand true hk) (n := n)
      (fun y => by congr 2; exact puncturedMap_arcTwistMarked true hk n)
      (isAnnularBand_arcBand hk1 true) hb.isAnnularBand
      (hb.twistClass_eq (Nat.succ_le_succ hg) hk1 n) hU hUm
  exact ⟨key 1 _ (hd.aeval_twistPolynomial_mul (isAnnularBand_arcBand hk1 true) hp (fun _ => rfl)
      hA hr hrr) hm,
    key (-1) _ (hd.aeval_twistPolynomial_pow_mul (isAnnularBand_arcBand hk1 true) hp (fun _ => rfl)
      hA hr hrr) (Module.End.pow_apply_mem_of_forall_mem (4 * r - 1) hm)⟩

omit hW in
/-- The twist polynomial in an operator adding the longitude of the second hole follows the
inverse twist about the first, and its inverse the twist. -/
theorem intertwines_holeTwist_zero {T : Module.End K (bhmvStateSpace K A [g + 1])}
    (hT : (longitudeKind (genera := [g + 1]) 0
      (⟨1, Nat.succ_lt_succ hg⟩ : Fin [g + 1][((0 : Fin [g + 1].length) : ℕ)])).Adds T)
    (hm : ∀ v ∈ W, aeval T (Skein.twistPolynomial A r) v ∈ W) :
    Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (holeTwistMarked g hg (-1))
        (aeval T (Skein.twistPolynomial A r)) ∧
      Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (holeTwistMarked g hg 1)
        (aeval T (Skein.twistPolynomial A r) ^ (4 * r - 1)) := by
  obtain ⟨hs, hs', -⟩ := lowerHeight_spec
  have hb := Band.isAnnularBand_comp_prod (isAnnularBand_puncturedRing (g := g) hg) (u := id)
    contDiff_id (fun _ => rfl) (fun x => by simp) hs hs'
  have hk1 : 1 < g + 1 := Nat.succ_lt_succ hg
  have hb' := Band.isAnnularBand_comp_prod (isAnnularBand_holeRing hk1) (u := id)
    contDiff_id (fun _ => rfl) (fun x => by simp) hs hs'
  have he : sideEmbedding g ∘ (puncturedRing g hg ∘ Prod.map id lowerHeight) =
      holeRing (g + 1) 1 ∘ Prod.map id lowerHeight := funext (sideEmbedding_puncturedRing hg)
  have key : ∀ (n : ℤ) (U : Module.End K (bhmvStateSpace K A [g + 1])),
      (∀ z, U * bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1)) z =
        bhmvRepresentation K A (StandardCollar.isBoundaryCollar (g + 1))
          (twistSkein K A hk1 n z) * U) → (∀ v ∈ W, U v ∈ W) →
      Intertwines (G := StandardCollar.surface (g + 1)) (StandardCollar.isBoundaryCollar (g + 1))
        (contMDiff_sideEmbedding hg) (injective_sideEmbedding hg)
        (isOrientationPreserving_sideEmbedding hg) W (holeTwistMarked g hg n) U := by
    intro n U hU hUm
    have heb : IsAnnularBand (𝓡 2)
        (sideEmbedding g ∘ (puncturedRing g hg ∘ Prod.map id lowerHeight)) := he ▸ hb'
    refine .of_band hb (n := n) (fun y => (inducedMap_holeTwistMarked hg n A y).trans ?_)
      (isAnnularBand_holeRing hk1) heb ?_ (fun z => ?_) hUm
    · exact congrArg (fun φ => skeinAction _ K A φ y)
        (Band.twistClass_comp_prod (o := (StandardCollar.orientation g).restrict _)
          (isAnnularBand_puncturedRing hg) contDiff_id (fun _ => rfl) (fun x => by simp) hs hs'
          hb n)
    · refine (Band.twistClass_congr _ heb hb' (congrArg (Band.twist · n) he)).trans ?_
      exact (Band.twistClass_comp_prod (isAnnularBand_holeRing hk1) contDiff_id (fun _ => rfl)
        (fun x => by simp) hs hs' hb' n).symm
    · exact (hU z).trans (congrArg (fun y => bhmvRepresentation K A
        (StandardCollar.isBoundaryCollar (g + 1)) y * U) (inducedMap_twist_eq_holeRing hk1 n _ A z))
  exact ⟨key _ _ (aeval_twistPolynomial_mul hk1 hT hA hr hrr) hm,
    key _ _ (aeval_twistPolynomial_pow_mul hk1 hT hA hr hrr)
      (Module.End.pow_apply_mem_of_forall_mem (4 * r - 1) hm)⟩

end BHMVPlanar

end Canon

end
