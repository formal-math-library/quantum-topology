import Canon.Other.Proofs.Lemmas.FiniteType.Box.Straightening
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.SplitUnion.FramedLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Carried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Ambient

/-!
# The standard position of a meridian

Where a positive copy of space meets a graph in the vertical axis and holds a loop off the
axis, an ambient isotopy makes the copy the identity on any compact set, and so moves the loop
to its coordinates.

## Main results

* `Canon.SpaceRibbonGraph.exists_standard_meridian`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- Where a positive copy of space meets a graph in the vertical axis and holds a loop at the
points `c` off the axis, an isotopy makes the copy the identity on a compact set holding `c`: the
graph meets the set only in the axis and the loop is `c` itself. -/
theorem exists_standard_meridian (R : SpaceRibbonGraph r)
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) (hinj : Injective φ)
    (ho : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) φ)
    (haxis : ∀ x, φ x ∈ R.1.image ↔ x 0 = 0 ∧ x 1 = 0) (K : SpatialFramedLink)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hcurve : ∀ i t, K.curve i t = φ (c t))
    (hd : Disjoint K.toFramedLink.image R.1.image) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : IsCompact B)
    (hc : ∀ t, c t ∈ B ∧ ¬(c t 0 = 0 ∧ c t 1 = 0)) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ h)
      (hi : Injective h)
      (hm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) h x)) (K' : SpatialFramedLink)
      (e : Fin K.numComponents ≃ Fin K'.numComponents)
      (hd' : Disjoint K'.toFramedLink.image (ClosedEmbeddedRibbonGraph.map R hs hi hm).1.image),
      (∀ i, K'.framingNumber (e i) = K.framingNumber i) ∧
      (∀ i t, K'.curve i t = c t) ∧
      (∀ x ∈ B, h (φ x) = x) ∧
      (∀ x ∈ B, x ∈ (ClosedEmbeddedRibbonGraph.map R hs hi hm).1.image ↔
        x 0 = 0 ∧ x 1 = 0) ∧
      ClosedEmbeddedRibbonGraph.IsIsotopic R (ClosedEmbeddedRibbonGraph.map R hs hi hm) ∧
      ∀ V : UnrolledWeightModule r, (R.withLoops K.toFramedLink (fun _ => V) hd).IsIsotopic
        (SpaceRibbonGraph.withLoops (ClosedEmbeddedRibbonGraph.map R hs hi hm)
          K'.toFramedLink (fun _ => V) hd') := by
  obtain ⟨ψ, hψ⟩ := exists_ambientIsotopy_eqOn_id
    (Skein.isPositiveEmbedding_of_isOrientationPreserving (fun x => (hφ x).contMDiffAt) hinj ho) hB
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ (ψ.toFun 1) := (ψ.smooth_at 1).contMDiff
  have hcirc : ∀ i t, (K.stage ψ 1).curve i t = c t := fun i t => by
    show ψ.toFun 1 (K.curve i t) = _
    exact (congrArg (ψ.toFun 1) (hcurve i t)).trans (hψ _ (hc t).1)
  have haxis' : ∀ x ∈ B, x ∈ (ClosedEmbeddedRibbonGraph.map R hs
      (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1)).1.image ↔
        x 0 = 0 ∧ x 1 = 0 := fun x hx => by
    rw [ClosedEmbeddedRibbonGraph.map, EmbeddedRibbonGraph.image_map, ← haxis x]
    conv_lhs => rw [← hψ x hx, (ψ.injective_at 1).mem_set_image]
  have hd' : Disjoint (K.stage ψ 1).toFramedLink.image
      (ClosedEmbeddedRibbonGraph.map R hs (ψ.injective_at 1)
        (ψ.injective_mfderiv_toFun 1)).1.image := by
    rw [disjoint_left]
    intro p hp hpR
    simp only [FramedLink.image, FramedLink.support, Set.image_iUnion, mem_iUnion] at hp
    obtain ⟨i, _, ⟨t, rfl⟩, rfl⟩ := hp
    exact (hc t).2 ((haxis' _ (hc t).1).1
      (hcirc i t ▸ (show (K.stage ψ 1).curve i t ∈ _ from hpR)))
  refine ⟨ψ.toFun 1, hs, ψ.injective_at 1, ψ.injective_mfderiv_toFun 1, K.stage ψ 1,
    Equiv.refl _, hd',
    SpatialFramedLink.framingNumber_eq_of_isotopy (F := K) (G := K.stage ψ 1) (Equiv.refl _) ψ
      (fun _ => .id) (fun _ _ => rfl) (fun k => ((K.stage ψ 1).isFraming k).homotopic_refl),
    hcirc, hψ, haxis', ?_,
    fun V => withLoops_isIsotopic_of_motion (G := R)
      (G' := ClosedEmbeddedRibbonGraph.map R hs (ψ.injective_at 1) (ψ.injective_mfderiv_toFun 1))
      K (K.stage ψ 1) (Equiv.refl _) ψ
      (fun k => ⟨CircleReparam.id, fun _ => rfl, ((K.stage ψ 1).isFraming k).homotopic_refl⟩)
      (EmbeddedRibbonGraph.IsCarriedBy.of_tangentMap_eq (Equiv.refl _) (Equiv.refl _)
        (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
        (fun _ _ _ => rfl) fun _ _ _ => rfl) (fun _ => V) hd hd'⟩
  exact ClosedEmbeddedRibbonGraph.isIsotopic_map R
    (contMDiff_iff_contDiff.2 ψ.smooth |>.comp (contMDiff_fst.prodMk_space contMDiff_snd))
    ψ.injective_at ψ.injective_mfderiv_toFun ψ.map_zero

end Canon.SpaceRibbonGraph

end
