import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Skein.RibbonExamples
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Fillings whose cores are traded for a surgery

A filling `V` of a decorated surface is a core filling of a filling `W` when it is a filling `x`
of which the manifold of `W` is the surgery along some tubes, its graph is that of `W` seen in
the complement of the tubes together with the coloured cores, framed by the tubes, and the two
classes are one on that complement. The surgery trade compares the vector of `W` with those of
its core fillings.

## Main definitions

* `Canon.Bordism.straightCore`: the core of a tube, framed by its longitude;
* `Canon.DecoratedCobordism.IsCoreFilling`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- The core of a tube in a bordism, each point with the vector towards the longitude. -/
def Bordism.straightCore {X Y : ClosedOrientedManifold 2} (x : Bordism X Y)
    (σ : Circle × ℂ → x.carrier) (t : ℝ) : TangentBundle (collarModel 2) x.carrier :=
  tangentMap 𝓘(ℝ, ℝ × ℂ) (collarModel 2) (σ ∘ Link.tubeCover) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}

/-- `φ` shows `V` as the filling `x` with the graph `G` and the link `K` coloured by `c`, where
`ψ`, defined off `K`, carries `G` to the graph of `W`; on the complement of both the class of `V`
is that of `W` pulled back by `ψ`. -/
structure IsCoreFilling (W : DecoratedCobordism (DecoratedSurface.empty r) S)
    {x : Bordism (DecoratedSurface.empty r).surface S.surface}
    (ψ : x.carrier → W.Carrier)
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) x.carrier)
    (K : FramedLink (collarModel 2) x.carrier) (c : Fin K.numComponents → UnrolledWeightModule r)
    (V : DecoratedCobordism (DecoratedSurface.empty r) S)
    (φ : V.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ x.carrier) : Prop where
  /-- The identification keeps the orientation. -/
  isOrientationPreserving :
    IsOrientationPreserving V.bordism.orientation x.orientation φ
  /-- The identification keeps the parametrised boundary. -/
  outFace : ∀ y, φ (V.bordism.outFace y) = x.outFace y
  /-- The link misses the graph, and the graph of `V` is carried onto their union. -/
  carried : ∃ h : Disjoint (K.toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r))
      c).1.image G.image,
    EmbeddedRibbonGraph.IsCarriedBy φ V.graph ((K.toRibbonGraph c).1.union G h)
  /-- The classes agree off the link and the graph. -/
  omega_eq : ∀ (f : C(↥(K.image ∪ G.image)ᶜ, V.Complement))
    (g : C(↥(K.image ∪ G.image)ᶜ, W.Complement))
    (hf : MapsTo f (Subtype.val ⁻¹' (x.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' V.basePoints))
    (hg : MapsTo g (Subtype.val ⁻¹' (x.outFace '' range S.basePoint))
      (Subtype.val ⁻¹' W.basePoints)),
    (∀ p, φ (f p).1 = p.1) → (∀ p, (g p).1 = ψ p.1) →
      RelativeCohomologyOne.map f hf V.omega = RelativeCohomologyOne.map g hg W.omega

end DecoratedCobordism

end Canon

end
