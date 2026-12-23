import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandStrict
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandTheories
import Canon.TangleGeneral.Values.Proofs.Hemispheres.SphereGlue

/-!
# Strict theories on the band as theories on the sphere one dimension down

The theories on the band of a boundary sphere which are constant on the empty tangles restrict,
along the products with the equator's labels, to such theories on the sphere of one dimension less
in the truncation of the target.  For injectively fibrant targets with adjoints this is a weak
equivalence when evaluation at the origin is one in both dimensions.

## Main definitions

* `TangleGeneral.Values.bandSphere`: the comparison.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_bandSphere`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open TangleGeneral.Slices TangleGeneral.Labels TangleGeneral.Local
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The empty tangles in the band have no two simplices with the same intervals. -/
instance mono_emptyBand : Mono (emptyBand c m) :=
  mono_of_mono_fac (Local.Sub.lift_ι (emptyLabelled (pathStart (spherePlane c m)))
    (labelSub (pathStart (spherePlane c m)) (bandLabels c m)) fun _ q => q.2.elim)

variable (X : Local.Diagram (c + 1 + (m + 1) + 2)) (x : NUpleSimplicialSpace.Obj X)

/-- **Theories on the band as theories on the sphere** in the truncation of the target. -/
def bandSphere : basedBand c (m + 1) X x ⟶
    basedSphere c m ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1) + 1) 1).obj X)
      (truncationBase X x) :=
  strictTranspose (emptyBand c (m + 1 + 1)) X x ≫
    strictMap (i' := emptySphereSlices c m) (timeIntervals (c + 1) (m + 1))
      (bandProduct c (m + 1)) (emptyLabelled_bandProduct c (m + 1))
      ((NUpleSimplicialSpace.truncation (c + 1 + (m + 1) + 1) 1).obj X) (truncationBase X x)

variable {X} (hX : Canon.IsInjectivelyFibrant X) (hT : IsTangleTarget (c + 1) X)
  (hsmall : EvOriginEquivalence (c + 1) (m + 1)) (hbig : EvOriginEquivalence (c + 1) (m + 2))

include hX hT hsmall hbig in
/-- **It is a weak equivalence.** -/
theorem isWeakEquivalence_bandSphere : HigherCat.IsWeakEquivalence (bandSphere c m X x) := by
  let X₁ := (NUpleSimplicialSpace.truncation (c + 1 + (m + 1) + 1) 1).obj X
  have hX₁ : Canon.IsInjectivelyFibrant X₁ :=
    hX.of_adjunction ((appendInitAdjunction (c + 1 + (m + 1) + 1)).whiskerLeft SSet.{0})
  have hT₁ : IsTangleTarget (c + 1) X₁ :=
    IsTangleTarget.truncation (k := c + 1) (m := c + 1 + (m + 1) + 1) hT
  have : Mono (emptySphereSlices c m) :=
    (NatTrans.mono_iff_mono_app _).2 fun K =>
      inferInstanceAs (Mono ((emptyLabelled (pathStart (spherePlane c (m + 1)))).app _))
  have hiso : IsIso (strictTranspose (emptyBand c (m + 1 + 1)) X x) := isIso_strictTranspose _ _ _
  have hband : HigherCat.IsWeakEquivalence (pointedMapSpace.map (timeIntervals (c + 1) (m + 1))
      (bandProduct c (m + 1)) (emptyLabelled_bandProduct c (m + 1)) X₁ (truncationBase X x)) :=
    IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_pointedTranspose (C := X₁) _ (fun d => hT₁.kanComplex d.unop) _)
      (isWeakEquivalence_bandTheories c (m + 1) (C := X₁) (truncationBase X x) hT₁ hsmall hbig)
  refine (@isWeakEquivalence_of_isIso _ _ _ hiso).comp ?_
  refine IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_strictPointed (i := emptySphereSlices c m) hX₁ _) ?_
  refine (congrArg HigherCat.IsWeakEquivalence (strictMap_strictPointed
    (i' := emptySphereSlices c m) (timeIntervals (c + 1) (m + 1)) (bandProduct c (m + 1))
    _ X₁ _)).mpr ?_
  exact (isWeakEquivalence_strictPointed hX₁ _).comp hband

end TangleGeneral.Values
