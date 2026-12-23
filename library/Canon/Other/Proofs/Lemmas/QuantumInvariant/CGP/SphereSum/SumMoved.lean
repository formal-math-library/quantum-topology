import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumPosition
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator

/-!
# Graphs and links of a sum moved into the box

The motion of the box carries a graph that reads a sum onto one with a straight row below the
cube and nothing above it, and the two links, taken together, onto the two moved links.

## Main results

* `Canon.SpaceRibbonGraph.restrict_collar_of_moved`
* `Canon.SpatialFramedLink.band_stage_join`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

open Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

namespace SpaceRibbonGraph

/-- The parts of a moved picture. -/
lemma restrict_of_moved {G G' : SpaceRibbonGraph r} {f : E3 → E3}
    (h : RibbonPicture.ofGraph G'.1 = (RibbonPicture.ofGraph G.1).map f) (U : Set E3) :
    (RibbonPicture.ofGraph G'.1).restrict U =
      ((RibbonPicture.ofGraph G.1).restrict (f ⁻¹' U)).map f := by
  rw [h, RibbonPicture.restrict_map]

/-- A graph moved back by the motion of the box shows in the collar, seen through the box, what
the graph shows there. -/
lemma restrict_collar_of_moved {Φ : AmbientIsotopy} (hΦ : Φ.toFun 1 = ballBox)
    {G G' : SpaceRibbonGraph r}
    (h : RibbonPicture.ofGraph G'.1 = (RibbonPicture.ofGraph G.1).map (Φ.symm.toFun 1))
    {R : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hR : (RibbonPicture.ofGraph G.1).restrict collarShell = R) :
    ((RibbonPicture.ofGraph G'.1).restrict (ballBox ⁻¹' collarShell)).map ballBox = R := by
  have hbf : ∀ w, ballBox (Φ.symm.toFun 1 w) = w := fun w => hΦ ▸ Φ.right_inv 1 w
  have hbd : Differentiable ℝ ballBox := hΦ ▸ (Φ.smooth_at 1).differentiable (by simp)
  have hfd : Differentiable ℝ (Φ.symm.toFun 1) := (Φ.symm.smooth_at 1).differentiable (by simp)
  have hpre : Φ.symm.toFun 1 ⁻¹' (ballBox ⁻¹' collarShell) = collarShell := by
    ext w; simp [hbf]
  have hd : ∀ q ∈ ((RibbonPicture.ofGraph G.1).restrict collarShell).ribbons,
      q.direction.proj = q.framed.proj := fun q hq => RibbonPicture.direction_proj G.1 q hq.1
  rw [restrict_of_moved h, hpre, RibbonPicture.map_map_of_eventuallyEq (g := Φ.symm.toFun 1)
    (f := ballBox) (k := id) hd
    (fun z _ => Eventually.of_forall hbf) (fun z _ => (hfd z).mdifferentiableAt)
    (fun z _ => (hbd _).mdifferentiableAt), RibbonPicture.map_id_self, hR]

end SpaceRibbonGraph

namespace SpatialFramedLink

/-- The image of a staged link. -/
lemma image_stage_toFramedLink (L : SpatialFramedLink) (Φ : AmbientIsotopy) :
    (L.stage Φ 1).toFramedLink.image = Φ.toFun 1 '' L.toLink.image := by
  rw [toFramedLink_image_eq]
  simp only [Link.image, image_iUnion, ← range_comp]
  rfl

/-- Two links staged together have the bands of the staged links. -/
lemma band_stage_join {L₁ L₂ : SpatialFramedLink} (hap : L₁.IsApart L₂) (Φ : AmbientIsotopy)
    (i : Fin (L₁.join L₂ hap).numComponents) :
    ((L₁.join L₂ hap).stage Φ 1).toFramedLink.band i =
      Sum.elim (L₁.stage Φ 1).toFramedLink.band (L₂.stage Φ 1).toFramedLink.band
        (finSumFinEquiv.symm i) := by
  induction i using Fin.addCases with
  | left i =>
    erw [finSumFinEquiv_symm_apply_castAdd]
    funext s
    show (⟨Φ.toFun 1 ((L₁.join L₂ hap).curve _ s),
      fderiv ℝ (Φ.toFun 1) ((L₁.join L₂ hap).curve _ s) ((L₁.join L₂ hap).framing _ s)⟩ :
        TangentBundle (𝓡 3) E3) = _
    rw [join_curve_left, join_framing_left]
    rfl
  | right j =>
    erw [finSumFinEquiv_symm_apply_natAdd]
    funext s
    show (⟨Φ.toFun 1 ((L₁.join L₂ hap).curve _ s),
      fderiv ℝ (Φ.toFun 1) ((L₁.join L₂ hap).curve _ s) ((L₁.join L₂ hap).framing _ s)⟩ :
        TangentBundle (𝓡 3) E3) = _
    rw [join_curve_right, join_framing_right]
    rfl

end SpatialFramedLink

end Canon

end
