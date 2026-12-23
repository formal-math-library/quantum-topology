import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandCover
import Canon.TangleGeneral.Values.Proofs.Hemispheres.BandReading
import Canon.TangleGeneral.Values.Proofs.Hemispheres.GluePointed

/-!
# Theories on the band

Pointed theories on the tangles labelled in the band of the sphere of one dimension more restrict
along products with the equator's labels to pointed theories on the tangles labelled by the sphere,
in the truncation of the target.  As the band retracts onto the equator, and the sphere has a good
cover, this is a weak equivalence when evaluation at the origin is one in both dimensions, by
excision for open sets of labels.

## Main definitions

* `TangleGeneral.Values.bandTheories`: the restriction.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_bandTheories`: **the band reading**.
-/

open CategoryTheory Simplicial Opposite TopologicalSpace HigherCat HigherBord HigherTangle
open TangleGeneral.Slices TangleGeneral.Labels TangleGeneral.Local

noncomputable section

namespace TangleGeneral.Values

variable (c m : ℕ)

/-- The tangles labelled over the included planes, moved to the equator, in the band. -/
def includedToBand : Labelled (pathStart (productPlane (spherePlane c m))) ⟶
    (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).toDiagram :=
  Labelled.map (pathMap (π' := (spherePlane c (m + 1)).restrict (bandSet m)) (equatorBand m)
    (spherePlane_equatorPoint c m)) (fun _ => rfl) ≫ toBandSub c m

/-- It is a weak equivalence on every level. -/
theorem isWeakEquivalence_includedToBand (K : (Fin ((c + 1) + (m + 1)) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((includedToBand c m).app K) := by
  have key : ∀ π', π' = equatorPlane c m →
      ∀ hf : ∀ p, (spherePlane c (m + 1)).restrict (bandSet m) (equatorBand m p) = π' p,
      IsWeakEquivalence ((Labelled.map (a := pathStart π') (pathMap (equatorBand m) hf)
        (fun _ => rfl) ≫ toBandSub c m).app K) := by
    rintro _ rfl _
    exact isWeakEquivalence_equatorToBand c m K
  exact key _ (ContinuousMap.ext fun p => (spherePlane_equatorPoint c m p).symm) _

/-- It keeps the empty tangles. -/
theorem emptyIn_includedToBand :
    emptyIn (productPlane (spherePlane c m)) ⊤ ≫
        ((openSub (productPlane (spherePlane c m)) ⊤).ι ≫ includedToBand c m) =
      emptyBand c (m + 1) :=
  (cancel_mono (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).ι).1
    (emptyLabelled_map (pathMap (π := productPlane (spherePlane c m)) (π' := spherePlane c (m + 1))
      (equatorPoint m) (spherePlane_equatorPoint c m)) fun _ => rfl)

/-- Products in the band are those over the included planes, moved to the equator. -/
theorem bandProduct_eq :
    extendHom (openSub (spherePlane c m) ⊤).ι ≫ bandProduct c m =
      productPiece (spherePlane c m) ⊤ ≫
        ((openSub (productPlane (spherePlane c m)) ⊤).ι ≫ includedToBand c m) := by
  refine (cancel_mono (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).ι).1 ?_
  ext K L : 3
  refine ConcreteCategory.hom_ext _ _ fun σ => ?_
  exact LabelledSimplex.ext_label (a := pathStart (spherePlane c (m + 1))) rfl fun _ _ _ => rfl

/-- Products of empty tangles are empty in the band. -/
theorem emptyLabelled_bandProduct :
    Functor.whiskerLeft (forgetTime (c + 1) m) (emptyLabelled (pathStart (spherePlane c m))) ≫
        bandProduct c m = timeIntervals (c + 1) m ≫ emptyBand c (m + 1) :=
  (cancel_mono (labelSub (pathStart (spherePlane c (m + 1))) (bandLabels c (m + 1))).ι).1
    (emptyLabelled_productLabelled (equatorPathLabel c m) (pathStart_equatorPathLabel c m))

variable (C : NUpleSimplicialSpace.{0} ((c + 1) + m + 1)) (x : C.Obj)

/-- **Theories on the band, read one dimension down on the sphere.** -/
def bandTheories : pointedMapSpace (emptyBand c (m + 1)) C x ⟶
    pointedMapSpace (emptyLabelled (pathStart (spherePlane c m)))
      ((NUpleSimplicialSpace.truncation ((c + 1) + m) 1).obj C) (truncationBase C x) :=
  pointedMapSpace.map (timeIntervals (c + 1) m) (bandProduct c m) (emptyLabelled_bandProduct c m)
    C x ≫ pointedTranspose C (emptyLabelled (pathStart (spherePlane c m))) x

/-- Over the whole sphere it is the reading of products. -/
theorem bandTheories_restrictTop :
    bandTheories c m C x ≫ restrictTop (spherePlane c m) _ (truncationBase C x) =
      pointedPrecomp ((openSub (productPlane (spherePlane c m)) ⊤).ι ≫ includedToBand c m)
          (emptyIn_includedToBand c m) C x ≫
        (productReading (spherePlane c m) C x).app (op ⊤) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (pointedTranspose_map (C := C) (emptyLabelled (pathStart (spherePlane c m)))
      (i := emptyIn (spherePlane c m) ⊤) (𝟙 _) (openSub (spherePlane c m) ⊤).ι
      ((Sub.lift_ι (emptyLabelled (pathStart (spherePlane c m))) (openSub (spherePlane c m) ⊤)
        fun _ q => q.2.elim).trans (Category.id_comp _).symm) x).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ pointedTranspose C (emptyIn (spherePlane c m) ⊤) x) ?_
  refine (pointedMapSpace.map_comp ..).trans (Eq.trans ?_ (pointedMapSpace.map_comp ..).symm)
  exact pointedMapSpace_map_congr C x rfl (bandProduct_eq c m)

variable {C}
variable (hC : IsTangleTarget (c + 1) C) (hsmall : EvOriginEquivalence (c + 1) m)
  (hbig : EvOriginEquivalence (c + 1) (m + 1))

include hC hsmall hbig in
/-- **The band reading.** Pointed theories on the band are the pointed theories on the sphere in
the truncation. -/
theorem isWeakEquivalence_bandTheories : IsWeakEquivalence (bandTheories c m C x) := by
  have hK : ∀ d, SSet.KanComplex (C.obj d) := fun d => hC.kanComplex d.unop
  have hT := IsTangleTarget.truncation (k := c + 1) (m := (c + 1) + m) hC
  have : Nonempty (SignSet m) := ⟨⟨{(0, true)}, Finset.singleton_nonempty _⟩⟩
  have := isIso_openSub_top_ι (productPlane (spherePlane c m))
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_restrictTop (spherePlane c m)
    (truncationBase C x) fun d => hT.kanComplex d.unop) ?_
  rw [bandTheories_restrictTop]
  refine (isWeakEquivalence_pointedPrecomp_of_levelwise _ _ hK (fun K => ?_) x).comp
    (isWeakEquivalence_productReading_top (spherePlane c m) x hC hsmall hbig
      (signPiece m) (exists_signPiece m) (signPiece_inf m) (signPiece_cases c m))
  rw [NatTrans.comp_app]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_includedToBand c m K)

end TangleGeneral.Values
